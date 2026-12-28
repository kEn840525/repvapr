--[[
RepV4 통합 파일 v9.28 (online-best hardened + climb lock + errCap)
[P0] mapRaycast Include 보존 / climb re-solve 이중리드 제거 / lagBias 단일게이트
tracks·stateEst weak / RepV4_Ballistics local 전방선언
[P1] climb 점프 하강 처리 / warn 스팸 억제 / ConfirmShot disposed + elapsed 가드
[P0] predictShot analytic terminal cap / result.hypotheses = shotMeta
v9.25: residual-verified numeric roots, circular motion model, muzzle fixed-point solve,
bounded vector residual feedback, scheduler-compensated outcome timing, arc clearance reroute.
v9.26: arc/linear target-model profiles, full physical latency preservation, CV juke anchor,
bounded model deviation, per-target online candidate loss, conservative intent candidate.
v9.27: profile-scoped loss learning, online-best override with strict proof thresholds,
stop model, learned-only strafe model, disabled cross-target world-space residual bias.
v9.28: online-best climb lock + stricter counts/ratios; turn/intent learned-only;
climb fusion protect; errCap multi/air/range raised; stack prior boost.
]]

if shared and shared.RepV4_Ballistics
and type(shared.RepV4_Ballistics) == 'table'
and type(shared.RepV4_Ballistics.release) == 'function' then
pcall(shared.RepV4_Ballistics.release)
end

--═════════════════════════════════════════════════════
-- 0) Shared math
--═════════════════════════════════════════════════════
local EPSILON = 1e-6
local ZERO = Vector3.new(0, 0, 0)
local MAX_SAMPLES = 200
local DEFAULT_MAX_FLIGHT = 12

local function isFinite(v)
return type(v) == "number" and v == v and v ~= math.huge and v ~= -math.huge
end
local function isVec(v)
return typeof(v) == "Vector3" and isFinite(v.X) and isFinite(v.Y) and isFinite(v.Z)
end
local function isFiniteNumber(v) return isFinite(v) end
local function isFiniteVec(v) return isVec(v) end

local function evalPoly(c, x)
local r = 0
for i = 1, #c do r = r * x + c[i] end
return r
end

local function positiveRoots(c)
local first = 1
while first <= #c and math.abs(c[first]) < 1e-12 do first = first + 1 end
local n = #c - first
if n < 1 then return {} end
local p = table.move(c, first, #c, 1, {})
if n == 1 then
local r = -p[2] / p[1]
if r > 0 then return { r } end
return {}
end
local derivative, bound = {}, 0
for i = 1, n do derivative[i] = p[i] * (n - i + 1) end
for i = 2, n + 1 do bound = math.max(bound, math.abs(p[i] / p[1])) end
local points = positiveRoots(derivative)
table.insert(points, bound + 1)
local roots, a = {}, 0
for _, b in ipairs(points) do
if b > a then
local fa, fb = evalPoly(p, a), evalPoly(p, b)
local scale = 0
for i = 1, #p do scale = scale * b + math.abs(p[i]) end
if math.abs(fb) <= 1e-10 * scale then
table.insert(roots, b)
elseif fa * fb < 0 then
local lo, hi = a, b
for _ = 1, 100 do
local mid = (lo + hi) * 0.5
if (evalPoly(p, mid) < 0) == (fa < 0) then lo = mid else hi = mid end
end
table.insert(roots, (lo + hi) * 0.5)
end
a = b
end
end
return roots
end

local function intercept(origin, targetPos, targetVel, targetAccel, speed, gravity, highArc)
if not (isVec(origin) and isVec(targetPos) and isVec(targetVel) and isVec(targetAccel)) then
return nil
end
if not (isFinite(speed) and speed > 0 and isFinite(gravity)) then return nil end
local r = targetPos - origin
if r.Magnitude <= EPSILON then return nil end
local v = targetVel
local k = (targetAccel + Vector3.new(0, math.abs(gravity), 0)) * 0.5
local polynomial = {
k:Dot(k),
2 * v:Dot(k),
v:Dot(v) + 2 * r:Dot(k) - speed * speed,
2 * r:Dot(v),
r:Dot(r),
}
local roots = positiveRoots(polynomial)
table.sort(roots)
local t = highArc and roots[#roots] or roots[1]
if not t or t <= EPSILON then return nil end
-- Polish the polynomial root against the original intercept residual. This also
-- suppresses coefficient scaling noise on long, shallow shots.
for _ = 1, 4 do
local offset = r + v * t + k * (t * t)
local derivativeOffset = v + k * (2 * t)
local f = offset:Dot(offset) - speed * speed * t * t
local df = 2 * offset:Dot(derivativeOffset) - 2 * speed * speed * t
if math.abs(df) < 1e-9 then break end
local nextT = t - f / df
if nextT <= EPSILON or math.abs(nextT - t) > t * 0.25 + 1e-4 then break end
t = nextT
end
local launch = (r + v * t + k * (t * t)) / t
if not (t > EPSILON and isVec(launch)) then return nil end
return t, launch
end

local function scanRoots(f, tMax, wantLast)
if not (isFinite(tMax) and tMax > 0) then return nil end
local samples = math.clamp(math.ceil(tMax / 0.01), 40, 240)
local function refine(lo, hi, flo)
local bestT, bestV = lo, math.abs(flo)
for _ = 1, 48 do
local mid = (lo + hi) * 0.5
local fm = f(mid)
if not isFinite(fm) then return nil end
if math.abs(fm) < bestV then bestT, bestV = mid, math.abs(fm) end
if hi - lo <= 2e-11 * math.max(1, hi) then break end
if (fm <= 0) == (flo <= 0) then lo, flo = mid, fm else hi = mid end
end
local t = bestT
-- Newton/secant polish within the verified bracket; never accept a discontinuity jump.
for _ = 1, 4 do
local h = math.max(1e-7, t * 1e-5)
local a, b = math.max(0, t - h), math.min(tMax, t + h)
local fa, fb = f(a), f(b)
if not (isFinite(fa) and isFinite(fb)) then break end
local df = (fb - fa) / math.max(b - a, 1e-12)
if math.abs(df) < 1e-8 then break end
local candidate = t - f(t) / df
if candidate < lo or candidate > hi then break end
local fc = f(candidate)
if isFinite(fc) and math.abs(fc) < math.abs(f(t)) then t = candidate end
end
local value = f(t)
local intervalScale = math.max(1, t * t, 0.25 * tMax * tMax)
if isFinite(value) and math.abs(value) <= math.max(2e-4, intervalScale * 2e-9) then
return t
end
return nil
end

local prevT, prevV = 0, f(0)
if not isFinite(prevV) then return nil end
local found = nil
for i = 1, samples do
local nextT = tMax * i / samples
local value = f(nextT)
if not isFinite(value) then
prevT, prevV = nextT, 0
else
if (value <= 0) ~= (prevV <= 0) then
local candidate = refine(prevT, nextT, prevV)
if candidate and candidate > EPSILON then
found = candidate
if not wantLast then return found end
end
end
prevT, prevV = nextT, value
end
end
return found
end

local function solveNumeric(origin, posAt, speed, gravity, maxT, highArc)
local g = math.abs(gravity)
local s2 = speed * speed
local start = posAt(0)
if not isVec(start) then return nil end
local function f(t)
local p = posAt(t)
if not isVec(p) then return 0 / 0 end
local dx, dz = p.X - origin.X, p.Z - origin.Z
local dy = p.Y - origin.Y + 0.5 * g * t * t
return dx * dx + dy * dy + dz * dz - s2 * t * t
end
local t = scanRoots(f, maxT, highArc)
if not t or t <= EPSILON then return nil end
local p = posAt(t)
local d = p - origin
local residual = math.abs(f(t)) / math.max(1, s2 * t * t)
return t, Vector3.new(d.X / t, d.Y / t + 0.5 * g * t, d.Z / t), p, residual
end

local function anglesFrom(velocity)
local horizontal = math.sqrt(velocity.X * velocity.X + velocity.Z * velocity.Z)
local yaw = 0
if horizontal > EPSILON then
yaw = math.deg(math.atan2(-velocity.X, -velocity.Z))
end
return yaw, math.deg(math.atan2(velocity.Y, horizontal))
end

--═════════════════════════════════════════════════════
-- 1) Ballistics core
--═════════════════════════════════════════════════════
local Ballistics = {}

function Ballistics.predictPosWithInput(v0, vTarget, tau, dt)
if not (isVec(v0) and isVec(vTarget) and isFinite(tau) and isFinite(dt)) then return nil end
if tau <= 0 then return vTarget * dt end
local e = math.exp(-dt / tau)
return vTarget * dt + (v0 - vTarget) * tau * (1 - e)
end

function Ballistics.predictPosWithDampedAcceleration(v0, accel, decay, dt)
if not (isVec(v0) and isVec(accel) and isFinite(decay) and decay > 0
and isFinite(dt) and dt >= 0) then return nil end
local e = math.exp(-decay * dt)
local integral = dt / decay - (1 - e) / (decay * decay)
return v0 * dt + accel * integral
end

function Ballistics.newTauEstimator(opts)
opts = type(opts) == 'table' and opts or {}
local defaultTau = isFinite(opts.defaultTau) and opts.defaultTau or 0.12
local minTau = isFinite(opts.minTau) and opts.minTau or 0.03
local maxTau = isFinite(opts.maxTau) and opts.maxTau or 0.4
local alpha = isFinite(opts.alpha) and opts.alpha or 0.25
local minSamples = isFinite(opts.minSamples) and opts.minSamples or 3
local est = { tau = defaultTau, samples = 0, confidence = 0, history = {}, minSamples = minSamples }
function est.observe(vBefore, vAfter, vTarget, dt)
if not (isVec(vBefore) and isVec(vAfter) and isVec(vTarget)) then return end
if not (isFinite(dt) and dt > 0.005 and dt < 0.5) then return end
local flatBefore = Vector3.new(vBefore.X, 0, vBefore.Z)
local flatAfter = Vector3.new(vAfter.X, 0, vAfter.Z)
local flatTarget = Vector3.new(vTarget.X, 0, vTarget.Z)
if flatBefore.Magnitude < 2 or flatTarget.Magnitude < 2 then return end
if flatBefore.Unit:Dot(flatTarget.Unit) < 0.2 then return end
local u = flatTarget.Unit
local b0 = flatBefore:Dot(u)
local b1 = flatAfter:Dot(u)
local bT = flatTarget.Magnitude
local d0 = b0 - bT
local d1 = b1 - bT
if math.abs(d0) < 1.5 or math.abs(d1) < 0.3 then return end
if d0 * d1 <= 0 then return end
if math.abs(d1) >= math.abs(d0) then return end
local ratio = math.abs(d1) / math.abs(d0)
if ratio <= 0 or ratio >= 1 then return end
local tauEst = -dt / math.log(ratio)
if not isFinite(tauEst) then return end
tauEst = math.clamp(tauEst, minTau, maxTau)
est.history[#est.history + 1] = tauEst
while #est.history > 20 do table.remove(est.history, 1) end
est.samples = est.samples + 1
if est.samples <= 2 then
est.tau = tauEst
else
est.tau = est.tau + (tauEst - est.tau) * alpha
end
est.confidence = math.clamp(est.samples / minSamples, 0, 1)
end
function est.get() return est.tau, est.confidence end
function est.reset()
est.tau = defaultTau
est.samples = 0
est.confidence = 0
est.history = {}
end
return est
end

function Ballistics.newStateEstimator(opts)
opts = type(opts) == 'table' and opts or {}
local baseAlpha = isFinite(opts.alpha) and opts.alpha or 0.55
local baseBeta = isFinite(opts.beta) and opts.beta or 0.22
local baseGamma = isFinite(opts.gamma) and opts.gamma or 0.04
local est = { pos = nil, vel = nil, accel = ZERO, lastTime = nil, initialized = false, residual = 0 }
function est.update(obsPos, now)
if not (isVec(obsPos) and isFinite(now)) then return nil end
if not est.initialized then
est.pos = obsPos
est.vel = ZERO
est.accel = ZERO
est.lastTime = now
est.initialized = true
return est.pos, est.vel, est.accel
end
local dt = now - est.lastTime
if dt <= 0 or dt > 0.75 then
est.pos = obsPos
est.vel = ZERO
est.accel = ZERO
est.lastTime = now
return est.pos, est.vel, est.accel
end
local predPos = est.pos + est.vel * dt + est.accel * (0.5 * dt * dt)
local predVel = est.vel + est.accel * dt
local res = obsPos - predPos
est.residual = res.Magnitude
local scale = math.clamp(1 + est.residual / 8, 0.6, 1.8)
local alpha = math.clamp(baseAlpha * scale, 0.25, 0.9)
local beta = math.clamp(baseBeta / scale, 0.05, 0.45)
local gamma = math.clamp(baseGamma / (scale * scale), 0.01, 0.12)
est.pos = predPos + res * alpha
est.vel = predVel + res * (beta / math.max(dt, 1e-3))
est.accel = est.accel + res * (2 * gamma / (dt * dt))
if est.accel.Magnitude > 150 then
est.accel = est.accel.Unit * 150
end
est.lastTime = now
return est.pos, est.vel, est.accel
end
function est.reset()
est.pos = nil
est.vel = nil
est.accel = ZERO
est.lastTime = nil
est.initialized = false
est.residual = 0
end
return est
end

function Ballistics.solveNumeric(origin, posAt, speed, gravity, maxT, highArc)
return solveNumeric(origin, posAt, speed, gravity, maxT or DEFAULT_MAX_FLIGHT, highArc == true)
end

function Ballistics.leadTime(origin, targetPos, targetVel, speed, maxIter, gravity)
return intercept(origin, targetPos, targetVel or ZERO, ZERO, speed, gravity or 0, false)
end

function Ballistics.predictPosition(targetPos, targetVel, time, targetAccel)
targetVel = targetVel or ZERO
targetAccel = targetAccel or ZERO
if not (isVec(targetPos) and isVec(targetVel) and isVec(targetAccel) and isFinite(time)) then
return nil
end
return targetPos + targetVel * time + targetAccel * (0.5 * time * time)
end

function Ballistics.projectilePosition(origin, velocity, gravity, t)
if not (isVec(origin) and isVec(velocity) and isFinite(gravity) and isFinite(t)) then
return nil
end
return origin + velocity * t - Vector3.new(0, 0.5 * math.abs(gravity) * t * t, 0)
end

function Ballistics.solveTrajectory(origin, targetPos, speed, gravity, highArc)
local t, velocity = intercept(origin, targetPos, ZERO, ZERO, speed, gravity or 0, highArc == true)
if not t then return nil, nil end
return anglesFrom(velocity)
end

function Ballistics.solve(origin, targetPos, targetVel, speed, gravity, opts)
opts = type(opts) == "table" and opts or {}
targetVel = targetVel or ZERO
local accel = opts.targetAccel or ZERO
local latency = opts.latency or 0
local start = Ballistics.predictPosition(targetPos, targetVel, latency, accel)
if not start then return nil end
local startVel = targetVel + accel * latency
local t, velocity = intercept(origin, start, startVel, accel, speed, gravity or 0, opts.highArc == true)
if not t or (opts.maxTime and t > opts.maxTime) then return nil end
local yaw, pitch = anglesFrom(velocity)
return yaw, pitch, t, Ballistics.predictPosition(start, startVel, t, accel)
end

local function freeY(y0, vy, g, terminal, s)
if g > 0 and terminal then
local v = math.max(vy, -terminal)
local tc = (v + terminal) / g
if s > tc then
return y0 + v * tc - 0.5 * g * tc * tc - terminal * (s - tc)
end
return y0 + v * s - 0.5 * g * s * s
end
return y0 + vy * s - 0.5 * g * s * s
end

local function freeVy(vy, g, terminal, s)
if g > 0 and terminal then
local v = math.max(vy, -terminal)
local tc = (v + terminal) / g
if s > tc then return -terminal end
return v - g * s
end
return vy - g * s
end

local PROBE_OFFSETS = { { 1, 0 }, { -1, 0 }, { 0, 1 }, { 0, -1 } }

local function castDown(raycast, px, py, pz, depth)
local ok, hit = pcall(raycast, Vector3.new(px, py, pz), Vector3.new(0, -depth, 0))
if ok and hit then
local position = hit.Position
if isVec(position) then return position.Y end
end
return nil
end

local function groundAt(raycast, x, z, topY, depth, radius)
local centre = castDown(raycast, x, topY, z, depth)
if centre then return centre end
local hits = {}
for _, o in ipairs(PROBE_OFFSETS) do
local h = castDown(raycast, x + o[1] * radius, topY, z + o[2] * radius, depth)
if h then hits[#hits + 1] = h end
end
if #hits == 0 then return nil end
table.sort(hits)
return hits[math.ceil(#hits / 2)]
end

local function locateFloor(raycast, flatAt, posY, vy, g, terminal, aimLift, height, horizon, n, probeUp, depth, radius)
local rootY0 = posY - aimLift
local function levelAt(s, y)
local top = math.max(rootY0, y - aimLift) + probeUp
local x, z = flatAt(s)
local ground = groundAt(raycast, x, z, top, depth, radius)
if ground then return ground + height end
return nil
end
local prev = 0
for k = 1, n do
local s = horizon * k / n
local y = freeY(posY, vy, g, terminal, s)
local level = levelAt(s, y)
if level and y <= level + 1e-3 then
local lo, hi = prev, s
for _ = 1, 10 do
local mid = (lo + hi) * 0.5
local midY = freeY(posY, vy, g, terminal, mid)
local midLevel = levelAt(mid, midY) or level
if midY > midLevel then lo = mid else hi = mid end
end
local landing = hi
local refined = levelAt(landing, freeY(posY, vy, g, terminal, landing))
return refined or level
end
prev = s
end
return nil
end

-- v9.24 fixes: (a) climb descent handling, (b) analytic terminal cap
function Ballistics.predictShot(origin, speed, gravity, targetPos, targetVel, opts)
opts = type(opts) == "table" and opts or {}
local sx = opts.horizontalScale or 1
local sy = opts.verticalScale or 1
local targetGravity = opts.targetGravity or 0
local latency = opts.latency or 0
local terminal = opts.terminalFall
local highArc = opts.highArc == true
if not (isVec(origin) and isVec(targetPos) and isVec(targetVel)
and isFinite(speed) and speed > 0 and isFinite(gravity)
and isFinite(sx) and isFinite(sy) and isFinite(targetGravity)
and isFinite(latency)) then
return nil
end
if terminal ~= nil and not (isFinite(terminal) and terminal > 0) then return nil end
if opts.voidY ~= nil and not isFinite(opts.voidY) then return nil end

local hax, haz = 0, 0
local hAccel = opts.horizontalAccel
if hAccel ~= nil then
if not isVec(hAccel) then return nil end
local cap = opts.maxHorizontalAccel
if not (isFinite(cap) and cap > 0) then cap = 150 end
local flatAccel = Vector3.new(hAccel.X, 0, hAccel.Z)
if flatAccel.Magnitude > cap then flatAccel = flatAccel.Unit * cap end
hax, haz = flatAccel.X * sx, flatAccel.Z * sx
end

latency = math.max(latency, 0)
local maxFlight = DEFAULT_MAX_FLIGHT
if isFinite(opts.maxTime) and opts.maxTime > 0 then maxFlight = opts.maxTime end

local kb = opts.knockback
local kbBX, kbBZ, kbPX, kbPZ, kbDecay
local kbBaseY, kbPushY = 0, 0
local airborne = opts.airborne == true

if kb ~= nil then
if not (type(kb) == "table" and isVec(kb.base) and isVec(kb.push)
and isFinite(kb.decay) and kb.decay > 0) then
return nil
end
kbBX, kbBZ = kb.base.X * sx, kb.base.Z * sx
kbPX, kbPZ = kb.push.X * sx, kb.push.Z * sx
kbDecay = kb.decay
kbBaseY = (isFinite(kb.baseY) and kb.baseY or 0) * sy
kbPushY = (isFinite(kb.pushY) and kb.pushY or 0) * sy
if math.abs(kbPushY) > 0.5 then airborne = true end
end

local vy = 0
local climbRate = opts.climbRate
local climbing = isFinite(climbRate) and climbRate > 0
if airborne then
vy = targetVel.Y
elseif climbing then
-- v9.24 FIX: falling during climb -> switch to ballistic air (real gravity)
if targetVel.Y < -3 then
climbing = false
vy = targetVel.Y
airborne = true
else
vy = math.max(targetVel.Y, climbRate)
end
elseif math.abs(targetVel.Y) > 2.5 then
vy = targetVel.Y
end
local jumped = false
if not airborne and not climbing and isFinite(opts.jump) then
vy, airborne, jumped = opts.jump, true, true
end

local vx, vz = targetVel.X * sx, targetVel.Z * sx
vy = vy * sy
local Gw = targetGravity * sy
local g = 0
if airborne and not climbing then g = Gw end

local velModel
if opts.inputLead and type(opts.inputLead) == 'table' and not kbDecay then
local lead = opts.inputLead
if isVec(lead.vTarget) and isFinite(lead.tau) and lead.tau > 0 then
velModel = {
vTarget = Vector3.new(lead.vTarget.X * sx, 0, lead.vTarget.Z * sx),
tau = lead.tau,
}
hax, haz = 0, 0
end
end

local ekb = opts.expectedKnockback
local ekPX, ekPZ, ekLift, ekDelay, ekDecay
if ekb ~= nil then
if not (type(ekb) == "table" and isVec(ekb.push)
and isFinite(ekb.delay) and ekb.delay >= 0
and isFinite(ekb.decay) and ekb.decay > 0) then
return nil
end
ekPX, ekPZ = ekb.push.X * sx, ekb.push.Z * sx
ekLift = 0
if isFinite(ekb.lift) then ekLift = ekb.lift * sy end
ekDelay, ekDecay = ekb.delay, ekb.decay
end

local hop = opts.hop
if hop ~= nil then
if kbDecay or ekDecay or velModel
or not (type(hop) == "table" and isFinite(hop.velocity) and hop.velocity > 0
and isFinite(hop.period) and hop.period > 0 and isFinite(hop.since) and hop.since >= 0
and isFinite(hop.base)) or Gw <= 0 then
hop = nil
end
end
if hop then velModel = nil end

local turnOmega = 0
if isFinite(opts.turnRate) and math.abs(opts.turnRate) >= 0.15
and not kbDecay and not ekDecay and not hop and not velModel then
turnOmega = math.clamp(opts.turnRate, -5, 5)
end
local turnModel = turnOmega ~= 0
local turnSweep = isFinite(opts.turnSweepLimit) and math.clamp(opts.turnSweepLimit, 0.08, 1.2) or 0.36
local stopModel = isFinite(opts.stopTime) and opts.stopTime > 0.02 and not turnModel
local stopDuration = stopModel and math.clamp(opts.stopTime, 0.04, 1.2) or 0
local zigHalf = isFinite(opts.zigHalf) and opts.zigHalf or nil
local zigLeft = isFinite(opts.zigLeft) and opts.zigLeft or nil
local zigModel = zigHalf ~= nil and zigHalf > 0.08 and zigLeft ~= nil and zigLeft >= 0 and zigLeft <= zigHalf
and not turnModel and not stopModel
local zigVX, zigVZ = vx, vz
if zigModel and isVec(opts.zigVelocity) then zigVX, zigVZ = opts.zigVelocity.X * sx, opts.zigVelocity.Z * sx end

local pos = targetPos
if isVec(opts.modelOffset) then pos = pos + opts.modelOffset end
local accelDecay = opts.horizontalAccelDecay
if not (isFinite(accelDecay) and accelDecay > 0) then accelDecay = 2.4 end
local dampedAccel = (opts.constantAccel ~= true and not kbDecay and not ekDecay and not hop and not velModel and not turnModel and not stopModel and not zigModel)
and (math.abs(hax) + math.abs(haz) > 1e-4)
local special = kbDecay ~= nil or ekDecay ~= nil or hop ~= nil or velModel ~= nil or turnModel or stopModel or zigModel or dampedAccel
if special and not dampedAccel then hax, haz = 0, 0 end
local accel = Vector3.new(hax, -g, haz)
local vel0 = Vector3.new(vx, vy, vz)
local pos1 = pos + vel0 * latency + accel * (0.5 * latency * latency)
local vel1 = vel0 + accel * latency

-- v9.24 FIX: analytic terminal-velocity cap. If terminal reach time is before
-- latency+t, reject analytic and fall through to numeric (freeY handles terminal).
local capTime = nil
if terminal and g > 0 then
capTime = (math.max(vy, -terminal) + terminal) / g
end

local function turnOffset(vx, vz, total)
local limited = math.min(total, turnSweep)
local theta = turnOmega * limited
local sn, cs = math.sin(theta), math.cos(theta)
local dx = (vx * sn + vz * (cs - 1)) / turnOmega
local dz = (vx * (1 - cs) + vz * sn) / turnOmega
if total > turnSweep then
local headingX = vx * cs - vz * sn
local headingZ = vx * sn + vz * cs
local tail = total - turnSweep
dx = dx + headingX * tail
dz = dz + headingZ * tail
end
return dx, dz
end

local function flatAt(s)
if zigModel then
local phase = zigHalf - zigLeft
local future = (phase + s) % (zigHalf * 2)
local triangle = future <= zigHalf and future or (zigHalf * 2 - future)
local scalar = triangle - phase
return pos.X + zigVX * scalar, pos.Z + zigVZ * scalar
end
if stopModel then
local u = math.min(s, stopDuration or 0)
local factor = u - 0.5 * u * u / stopDuration
return pos.X + vx * factor, pos.Z + vz * factor
end
if turnModel then
local dx, dz = turnOffset(vx, vz, s)
return pos.X + dx, pos.Z + dz
end
if velModel then
local e = math.exp(-s / velModel.tau)
local vTx, vTz = velModel.vTarget.X, velModel.vTarget.Z
local dx = vTx * s + (vx - vTx) * velModel.tau * (1 - e)
local dz = vTz * s + (vz - vTz) * velModel.tau * (1 - e)
return pos.X + dx, pos.Z + dz
end
local x, z
if kbDecay then
local e = (1 - math.exp(-kbDecay * s)) / kbDecay
x = pos.X + kbBX * s + kbPX * e
z = pos.Z + kbBZ * s + kbPZ * e
elseif dampedAccel then
local displacement = Ballistics.predictPosWithDampedAcceleration(
Vector3.new(vx, 0, vz), Vector3.new(hax, 0, haz), accelDecay, s)
x = pos.X + displacement.X
z = pos.Z + displacement.Z
else
x = pos.X + vx * s
z = pos.Z + vz * s
end
if ekDecay and s > ekDelay then
local e = (1 - math.exp(-ekDecay * (s - ekDelay))) / ekDecay
x = x + ekPX * e
z = z + ekPZ * e
end
return x, z
end

local function modelAt(s, floorY)
local y
if hop then
local ph = (hop.since + s) % hop.period
local arc = 0
if ph < 2 * hop.velocity / Gw then
arc = math.max(hop.velocity * ph - 0.5 * Gw * ph * ph, 0)
end
y = hop.base + arc
elseif kbDecay then
local e = (1 - math.exp(-kbDecay * s)) / kbDecay
y = pos.Y + kbBaseY * s + kbPushY * e - 0.5 * g * s * s
if floorY and y < floorY then y = floorY end
else
y = freeY(pos.Y, vy, g, terminal, s)
if floorY and y < floorY then y = floorY end
if ekDecay and ekLift ~= 0 and s > ekDelay then
local d = ekDelay
local yu = freeY(pos.Y, vy, g, terminal, d)
local vyd = freeVy(vy, g, terminal, d)
local yd = yu
if floorY and yu <= floorY then yd, vyd = floorY, 0 end
y = freeY(yd, vyd + ekLift, Gw, terminal, s - d)
if floorY and y < floorY then y = floorY end
end
end
local x, z = flatAt(s)
return Vector3.new(x, y, z)
end

local usedNumeric = false
local lastNumericResidual = 0
local function solveWith(floorY)
if floorY == nil and not special then
local t, launch = intercept(origin, pos1, vel1, accel, speed, gravity, highArc)
if t and not (capTime and latency + t > capTime) then
return t, launch, pos1 + vel1 * t + accel * (0.5 * t * t)
end
end
usedNumeric = true
local t, launch, impact, residual = solveNumeric(origin, function(dt) return modelAt(latency + dt, floorY) end,
speed, gravity, maxFlight, highArc)
lastNumericResidual = residual or 0
return t, launch, impact
end

local floorY
local raycast = opts.raycast
local rayReady = type(raycast) == "function" and isFinite(opts.hipHeight)
if not hop then
local skipFloor = kbDecay and math.abs(kbPushY) > 0.5
if airborne and not skipFloor then
if rayReady then
local rootY = pos.Y
if isVec(opts.rootPosition) then rootY = opts.rootPosition.Y end
local aimLift = pos.Y - rootY
local height = opts.hipHeight + aimLift
local samples = 10
if isFinite(opts.groundSamples) then
samples = math.clamp(math.floor(opts.groundSamples), 2, 16)
end
local probeUp = isFinite(opts.probeUp) and opts.probeUp or 0.5
local depth = isFinite(opts.probeDepth) and opts.probeDepth or 400
local radius = isFinite(opts.probeRadius) and opts.probeRadius or 1
local free = solveWith(nil)
local horizon
if free then
horizon = latency + free
else
horizon = latency + math.min((pos - origin).Magnitude / speed * 2 + 0.5, maxFlight)
end
floorY = locateFloor(raycast, flatAt, pos.Y, vy, g, terminal, aimLift, height,
horizon, samples, probeUp, depth, radius)
if floorY then
local t2 = solveWith(floorY)
if t2 and latency + t2 > horizon * 1.1 then
local again = locateFloor(raycast, flatAt, pos.Y, vy, g, terminal, aimLift, height,
latency + t2, samples, probeUp, depth, radius)
if again then floorY = again end
end
end
end
if not floorY and jumped then floorY = pos.Y end
elseif ekDecay and ekLift ~= 0 then
floorY = pos.Y
end
end

usedNumeric = false
local t, launch, impact = solveWith(floorY)
if not t or (opts.maxTime and t > opts.maxTime) then return nil end
if not (isVec(launch) and isVec(impact)) then return nil end
if math.abs(launch.Magnitude - speed) > math.max(0.05, speed * 0.002) then return nil end
if opts.voidY ~= nil and impact.Y <= opts.voidY then return nil end
return origin + launch, t, impact, {
numeric = usedNumeric,
floorY = floorY,
hop = hop ~= nil,
knockback = kb ~= nil,
expectedKnockback = ekb ~= nil,
airborne = airborne,
horizontalAccel = hax ~= 0 or haz ~= 0,
accelDecay = dampedAccel and accelDecay or nil,
inputLead = velModel ~= nil,
turnRate = turnModel and turnOmega or nil,
stopTime = stopModel and stopDuration or nil,
zigHalf = zigModel and zigHalf or nil,
modelOffset = isVec(opts.modelOffset) and opts.modelOffset or nil,
numericResidual = usedNumeric and lastNumericResidual or 0,
}
end

function Ballistics.shotError(origin, aim, speed, gravity, flightTime, impact)
if not (isVec(origin) and isVec(aim) and isVec(impact)
and isFinite(speed) and speed > 0 and isFinite(gravity)
and isFinite(flightTime) and flightTime > 0) then
return nil
end
local d = aim - origin
if d.Magnitude <= EPSILON then return nil end
local p = Ballistics.projectilePosition(origin, d.Unit * speed, gravity, flightTime)
if not p then return nil end
return (p - impact).Magnitude
end

function Ballistics.isTrajectoryClear(origin, yawDeg, pitchDeg, speed, gravity, raycast, ignore, travel, steps)
if not (isVec(origin) and isFinite(yawDeg) and isFinite(pitchDeg)
and isFinite(speed) and speed > 0 and isFinite(gravity)
and isFinite(travel) and travel > 0 and type(raycast) == 'function') then
return nil
end
steps = isFinite(steps) and math.clamp(math.floor(steps), 4, 64) or 10
local yr, pr = math.rad(yawDeg), math.rad(pitchDeg)
local cp = math.cos(pr)
local dir = Vector3.new(-math.sin(yr) * cp, math.sin(pr), -math.cos(yr) * cp)
local vel = dir * speed
local prev = origin
for i = 1, steps do
local t = travel * i / steps
local cur = Ballistics.projectilePosition(origin, vel, gravity, t)
if not cur then return nil end
local ok, hit = pcall(raycast, prev, cur - prev, ignore)
if not ok then return nil end
if hit then return false end
prev = cur
end
return true
end

--═════════════════════════════════════════════════════
-- 2) Movement classifier + multi-model
--═════════════════════════════════════════════════════
local CLASS_WINDOW = 0.28
local JUKE_DOT = 0.25
local STILL_SPEED = 1.5
local MAX_HORIZONTAL_ACCEL = 120

local function classifyFromSamples(samples, now)
local n = #samples
if n < 2 then
return { scenario = "still", jukeScore = 0, accel = ZERO, confidence = 0, age = 0 }
end
local speeds = {}
local flips = 0
local lastFlipT = nil
for i = 1, n do
local v = samples[i].v
local sp = math.sqrt(v.X * v.X + v.Z * v.Z)
speeds[#speeds + 1] = sp
if i > 1 then
local v0, v1 = samples[i - 1].v, v
local d0 = math.sqrt(v0.X * v0.X + v0.Z * v0.Z)
local d1 = sp
if d0 > 2 and d1 > 2 then
local dot = (v0.X * v1.X + v0.Z * v1.Z) / (d0 * d1)
if dot < JUKE_DOT then
flips = flips + 1
lastFlipT = samples[i].t
end
end
end
end
local meanS = 0
for i = 1, #speeds do meanS = meanS + speeds[i] end
meanS = meanS / #speeds

local t0 = samples[1].t
local s0, s1, s2, sx0, sx1, sz0, sz1 = 0, 0, 0, 0, 0, 0, 0
for i = 1, n do
local t = samples[i].t - t0
local vx, vz = samples[i].v.X, samples[i].v.Z
s0 = s0 + 1
s1 = s1 + t
s2 = s2 + t * t
sx0 = sx0 + vx
sx1 = sx1 + vx * t
sz0 = sz0 + vz
sz1 = sz1 + vz * t
end
local det = s0 * s2 - s1 * s1
local ax, az = 0, 0
if math.abs(det) > 1e-9 then
ax = (s0 * sx1 - s1 * sx0) / det
az = (s0 * sz1 - s1 * sz0) / det
end
local amag = math.sqrt(ax * ax + az * az)
if amag > MAX_HORIZONTAL_ACCEL then
ax = ax * MAX_HORIZONTAL_ACCEL / amag
az = az * MAX_HORIZONTAL_ACCEL / amag
end
local accel = Vector3.new(ax, 0, az)

local jukeScore = 0
local jukeAge = nil
if flips >= 1 then
jukeScore = math.clamp(0.4 + flips * 0.25, 0, 1)
if lastFlipT then jukeAge = now - lastFlipT end
end
local jukePeriod = nil
local flipTs = {}
for i = 2, n do
local v0, v1 = samples[i - 1].v, samples[i].v
local d0 = math.sqrt(v0.X * v0.X + v0.Z * v0.Z)
local d1 = math.sqrt(v1.X * v1.X + v1.Z * v1.Z)
if d0 > 2 and d1 > 2 then
local dot = (v0.X * v1.X + v0.Z * v1.Z) / (d0 * d1)
if dot < JUKE_DOT then
flipTs[#flipTs + 1] = samples[i].t
end
end
end
if #flipTs >= 2 then
local sumP, cnt = 0, 0
for i = 2, #flipTs do
local p = flipTs[i] - flipTs[i - 1]
if p > 0.12 and p < 1.2 then
sumP = sumP + p
cnt = cnt + 1
end
end
if cnt >= 1 then jukePeriod = sumP / cnt end
elseif #flipTs == 1 and jukeAge and jukeAge > 0.12 and jukeAge < 1.2 then
jukePeriod = jukeAge
end

local lastVy = samples[n].v.Y
local dtWin = math.max(samples[n].t - samples[1].t, 1e-3)
local dY = samples[n].p.Y - samples[1].p.Y
local climbRate = dY / dtWin
local meanVy = 0
for i = 1, n do meanVy = meanVy + samples[i].v.Y end
meanVy = meanVy / n
local rising = (dY > 1.2 and climbRate > 3) or (meanVy > 4 and dY > 0.6)
or (dY > 0.9 and meanVy > 2.5 and meanS < 6)
if rising then
climbRate = math.clamp(math.max(climbRate, meanVy * 0.85, dY / math.max(dtWin, 0.05)), 3, 28)
if meanS < 6 and meanVy > 3 then
climbRate = math.max(climbRate, math.min(meanVy, 22))
end
else
climbRate = 0
end

local scenario = "straight"
if climbRate >= 3 and jukeScore < 0.55 then
scenario = "climb"
elseif meanS < STILL_SPEED and math.abs(lastVy) < 2 and climbRate < 3 then
scenario = "still"
elseif jukeScore >= 0.6 then
scenario = "juke"
elseif math.abs(lastVy) > 3 then
scenario = "air"
elseif amag > 25 and meanS > 3 then
local v = samples[n].v
local flat = Vector3.new(v.X, 0, v.Z)
if flat.Magnitude > 1 then
local align = flat.Unit:Dot(accel.Unit)
if align < -0.3 then scenario = "decel"
elseif align > 0.3 then scenario = "accel"
else scenario = "straight" end
end
end

local conf = math.clamp(n / 8, 0.2, 1)
if jukeScore >= 0.55 then conf = conf * 0.7 end
if scenario == "climb" then conf = math.clamp(conf + 0.1, 0, 1) end
return {
scenario = scenario,
jukeScore = jukeScore,
jukeAge = jukeAge,
jukePeriod = jukePeriod,
accel = accel,
confidence = conf,
meanSpeed = meanS,
climbRate = climbRate,
meanVy = meanVy,
}
end

-- (predictClimbStack / refineClimbAim / climbGridCandidates — verbatim from v9.21)

function Ballistics.predictClimbStack(origin, speed, gravity, targetPos, targetVel, opts, classInfo)
local out = {}
if not (isVec(origin) and isVec(targetPos)) then return out end
opts = type(opts) == "table" and opts or {}
classInfo = type(classInfo) == "table" and classInfo or {}
local block = 3.0
local rate = classInfo.climbRate
if not (isFinite(rate) and rate >= 3) then rate = 10 end
rate = math.clamp(rate, 3, 28)
local lagH = isFinite(opts.latency) and math.max(opts.latency, 0) or 0.1
local rawLag = isFinite(opts._rawLag) and opts._rawLag or lagH
if rawLag < lagH then rawLag = lagH end
rawLag = math.clamp(rawLag, 0, 0.55)

local hx = targetVel and targetVel.X or 0
local hz = targetVel and targetVel.Z or 0
local hsp = math.sqrt(hx * hx + hz * hz)
if hsp < 8 then hx, hz = hx * 0.1, hz * 0.1 end

local dist = (targetPos - origin).Magnitude
local estFlight = math.clamp(dist / math.max(speed, 1), 0.05, 1.3)
local hip = isFinite(opts.hipHeight) and opts.hipHeight or 2.0

local curY = targetPos.Y + rate * rawLag
local feetY = curY - hip
if feetY < curY - 3 then feetY = curY - hip end
local curFloor = math.floor(feetY / block + 1e-3) * block
local frac = math.clamp((feetY - curFloor) / block, 0, 0.999)

local tPerBlock = block / rate
local placeDelay = 0
if isFinite(classInfo.jumpPeriod) and (classInfo.climbSeen or 0) >= 2 then
local jp = classInfo.jumpPeriod
if jp > tPerBlock then placeDelay = math.clamp(jp - tPerBlock, 0, 0.35) end
end
local tPer = tPerBlock + placeDelay

local function staticTo(fy, tag, prior)
local aimY = fy + hip
local pt = Vector3.new(targetPos.X + hx * lagH, aimY, targetPos.Z + hz * lagH)
local shotOpts = {}
for k, v in pairs(opts) do shotOpts[k] = v end
shotOpts.latency = 0
shotOpts.climbRate = nil
shotOpts.airborne = false
shotOpts.jump = nil
shotOpts.horizontalAccel = nil
shotOpts.inputLead = nil
local aim, t, impact = Ballistics.predictShot(
origin, speed, gravity, pt, Vector3.new(hx, 0, hz), shotOpts)
if aim and t and impact and isFinite(t) then
out[#out + 1] = {
name = tag,
prior = prior,
aim = aim,
t = t,
impact = Vector3.new(impact.X, aimY, impact.Z),
}
return t
end
return nil
end

local flight = estFlight
for iter = 1, 3 do
local blocksAhead = flight / math.max(tPer, 0.08)
local remain = (1 - frac)
local expectedBlocks = remain + math.max(0, blocksAhead - remain)
local expectedFloorIdx = math.floor(expectedBlocks + frac + 0.5)
if iter == 1 then
for d = -1, 3 do
local idx = math.max(0, expectedFloorIdx + d)
local fy = curFloor + idx * block
if fy >= curFloor - 0.1 then
local err = math.abs((idx + frac) - (frac + expectedBlocks))
local prior = 2.15 * math.exp(-0.5 * (err / 0.7) ^ 2)
if d == 0 then prior = prior * 1.2 end
local tHit = staticTo(fy, string.format("stack_f%d", d), math.max(prior, 0.15))
if tHit and d == 0 then flight = tHit end
end
end
for i = 0, 4 do
local tReach = remain * tPer + i * tPer
if tReach < rawLag + flight + 0.55 then
local fy = curFloor + (i + 1) * block
local errT = (tReach - flight) / math.max(flight * 0.5, 0.1)
staticTo(fy, string.format("stack_t%d", i), math.max(1.6 * math.exp(-0.5 * errT * errT), 0.2))
end
end
else
local expectedFloorIdx2 = math.floor(expectedBlocks + frac + 0.5)
local fy = curFloor + expectedFloorIdx2 * block
local tHit = staticTo(fy, string.format("stack_fR%d", iter), 2.0)
if tHit then flight = 0.7 * flight + 0.3 * tHit end
end
end

do
local blocksAhead = flight / math.max(tPer, 0.08)
local expectedBlocks = (1 - frac) + math.max(0, blocksAhead - (1 - frac))
local expectedFloorIdx = math.floor(expectedBlocks + frac + 0.5)
local yMid = curFloor + (expectedFloorIdx + 0.5) * block + hip
local pt = Vector3.new(targetPos.X + hx * lagH, yMid, targetPos.Z + hz * lagH)
local shotOpts = {}
for k, v in pairs(opts) do shotOpts[k] = v end
shotOpts.latency = 0
shotOpts.climbRate = nil
shotOpts.airborne = false
local aim, t, impact = Ballistics.predictShot(
origin, speed, gravity, pt, Vector3.new(hx, 0, hz), shotOpts)
if aim and t and impact then
out[#out + 1] = {
name = "stack_mid",
prior = 1.4,
aim = aim,
t = t,
impact = Vector3.new(impact.X, yMid, impact.Z),
}
end
end
do
local yCont = targetPos.Y + rate * (rawLag + flight)
local fy = math.floor(yCont / block + 0.5) * block
staticTo(fy, "stack_cont", 1.85)
staticTo(fy + block, "stack_cont1", 1.25)
end
return out
end

function Ballistics.refineClimbAim(origin, speed, gravity, targetPos, targetVel, opts, classInfo)
opts = type(opts) == "table" and opts or {}
classInfo = type(classInfo) == "table" and classInfo or {}
if not (isVec(origin) and isVec(targetPos) and isVec(targetVel)) then return nil end
local climbR = classInfo.climbRate
local isClimb = (classInfo.scenario == "climb") or (isFinite(climbR) and climbR >= 3)
if not isClimb then return nil end

local lag = isFinite(opts.latency) and math.max(opts.latency, 0) or 0.1
if isFinite(opts._rawLag) and opts._rawLag > lag then lag = opts._rawLag end
local block = 3.0
local rate = isFinite(climbR) and math.clamp(climbR, 3, 28) or 10
local hx, hz = targetVel.X, targetVel.Z
local hsp = math.sqrt(hx * hx + hz * hz)
if hsp < 6 then hx, hz = hx * 0.2, hz * 0.2 end

local plrG = isFinite(opts.targetGravity) and opts.targetGravity or 196
if not isFinite(plrG) or plrG <= 0 then plrG = 196 end
local jPeriod = classInfo.jumpPeriod
local jVel = classInfo.jumpVelocity or 42.6
local jBase = classInfo.jumpBase or targetPos.Y
local jStart = classInfo.jumpStart
local cStep = classInfo.climbStep
local jSeen = classInfo.jumpSeen or 0
local cSeen = classInfo.climbSeen or 0
local clock = opts._now
if not (isFinite(jPeriod) and jPeriod > 0.15) then jPeriod = 0.52 end
if not (isFinite(cStep) and cStep > 1) then cStep = block end

local pureStack = (math.sqrt(targetVel.X * targetVel.X + targetVel.Z * targetVel.Z) < 8)
or (isFinite(classInfo.meanSpeed) and classInfo.meanSpeed < 6)
local function yAt(span)
if (not pureStack) and jSeen >= 2 and isFinite(jBase) then
local since = span
if isFinite(clock) and isFinite(jStart) then
since = math.max(0, (clock - jStart) + span)
end
local cycles = math.floor(since / math.max(jPeriod, 0.15))
local phase = since - cycles * jPeriod
local arc = math.max(jVel * phase - 0.5 * plrG * phase * phase, 0)
return jBase + cycles * cStep + arc
end
local y = targetPos.Y + rate * span
local hipR = isFinite(opts.hipHeight) and opts.hipHeight or 2.0
return math.floor(y / block + 0.5) * block + hipR
end

local function staticTo(point)
local shotOpts = {}
for k, v in pairs(opts) do shotOpts[k] = v end
shotOpts.latency = 0
shotOpts.climbRate = nil
shotOpts.airborne = false
shotOpts.jump = nil
shotOpts.horizontalAccel = nil
shotOpts.inputLead = nil
local leadVel = Vector3.new(hx, 0, hz)
return Ballistics.predictShot(origin, speed, gravity, point, leadVel, shotOpts)
end

local seedOpts = {}
for k, v in pairs(opts) do seedOpts[k] = v end
seedOpts.climbRate = rate
seedOpts.airborne = false
local aim0, t0, impact0 = Ballistics.predictShot(
origin, speed, gravity, targetPos,
Vector3.new(hx, rate, hz), seedOpts)
local t = t0 or math.clamp((targetPos - origin).Magnitude / math.max(speed, 1), 0.05, 1.4)
local best = nil

for iter = 1, 4 do
local span = lag + t
local y = yAt(span)
local floors = {
y,
math.floor(y / block) * block + 0.4,
math.floor(y / block) * block + block + 0.4,
math.floor((targetPos.Y + rate * span) / block) * block + 0.4,
}
for _, fy in ipairs(floors) do
local pt = Vector3.new(
targetPos.X + hx * lag,
fy,
targetPos.Z + hz * lag
)
local aim, tt, impact = staticTo(pt)
if aim and tt and impact then
local cand = { aim = aim, t = tt, impact = Vector3.new(impact.X, fy, impact.Z), name = "climb_refine" }
local err = math.abs(fy - yAt(lag + tt))
cand.score = err + math.abs(tt - t) * 2
if not best or cand.score < best.score then
best = cand
t = tt
end
end
end
end

do
local span = lag + t
local towerY = targetPos.Y + rate * span
local pt = Vector3.new(targetPos.X + hx * lag, towerY, targetPos.Z + hz * lag)
local aim, tt, impact = staticTo(pt)
if aim and tt and impact then
local cand = { aim = aim, t = tt, impact = Vector3.new(impact.X, towerY, impact.Z), name = "climb_tower", score = 0.5 }
if not best or cand.score < best.score then best = cand end
end
end

if not best then return nil end
return best.aim, best.t, best.impact, { numeric = true, climbRefine = true, selectedModel = best.name }
end

function Ballistics.climbGridCandidates(origin, speed, gravity, targetPos, targetVel, opts, classInfo)
local out = {}
if not (isVec(origin) and isVec(targetPos) and isVec(targetVel)) then return out end
opts = type(opts) == "table" and opts or {}
classInfo = type(classInfo) == "table" and classInfo or {}
local climbR = classInfo.climbRate
if not (isFinite(climbR) and climbR >= 3) and classInfo.scenario ~= "climb" then
return out
end
local rate = isFinite(climbR) and math.clamp(climbR, 3, 28) or 10
local block = 3.0
local hip = isFinite(opts.hipHeight) and opts.hipHeight or 2.0
local lagH = isFinite(opts.latency) and math.max(opts.latency, 0) or 0.1
local rawLag = isFinite(opts._rawLag) and opts._rawLag or lagH
if rawLag < lagH then rawLag = lagH end
local lag = lagH
local dist = (targetPos - origin).Magnitude
local estFlight = math.clamp(dist / math.max(speed, 1), 0.05, 1.4)
local horizon = rawLag + estFlight
local curY = targetPos.Y + rate * rawLag
local hx, hz = targetVel.X, targetVel.Z
local stackH = math.clamp(math.sqrt(hx * hx + hz * hz), 0, 16)
if stackH < 6 then hx, hz = hx * 0.25, hz * 0.25 end

local yLo = curY - block * 0.5
local yHi = curY + rate * (estFlight + 0.4) + block * 2
local floors = {}
local f0 = math.floor(yLo / block) * block
for fy = f0, yHi + 1e-6, block do
if fy >= curY - 1.0 then
floors[#floors + 1] = fy
end
end
local baseFloor = math.floor(curY / block) * block
for i = 1, 5 do
local fy = baseFloor + i * block
floors[#floors + 1] = fy
end
table.sort(floors)
local uniq = {}
local last = nil
for _, fy in ipairs(floors) do
if last == nil or math.abs(fy - last) > 0.05 then
uniq[#uniq + 1] = fy
last = fy
end
end
floors = uniq

local function tryFloor(fy, prior, tag)
local aimY = fy + hip
local leadPos = Vector3.new(
targetPos.X + hx * lag,
aimY,
targetPos.Z + hz * lag
)
local leadVel = Vector3.new(hx, 0, hz)
local shotOpts = {}
for k, v in pairs(opts) do shotOpts[k] = v end
shotOpts.latency = 0
shotOpts.climbRate = nil
shotOpts.airborne = false
shotOpts.jump = nil
shotOpts.horizontalAccel = nil
shotOpts.inputLead = nil
local aim, t, impact, meta = Ballistics.predictShot(
origin, speed, gravity, leadPos, leadVel, shotOpts)
if aim and t and impact and isFinite(t) then
local snapped = Vector3.new(impact.X, aimY, impact.Z)
out[#out + 1] = {
name = tag,
prior = prior,
aim = aim,
t = t,
impact = snapped,
meta = meta,
}
end
end

local expectedY = curY + rate * estFlight
for _, fy in ipairs(floors) do
local dy = math.abs(fy - expectedY)
local prior = math.exp(-0.5 * (dy / math.max(block * 1.2, 1)) ^ 2) * 1.35
if fy < curY - 0.2 then prior = prior * 0.35 end
if prior < 0.12 then prior = 0.12 end
tryFloor(fy, prior, string.format("climb_grid%.0f", fy))
end
local placeHold = 0.12
local tPerBlock = block / math.max(rate, 3) + placeHold
local phase = (curY / block) % 1.0
for i = 0, 4 do
local tReach = (i + (1 - phase)) * tPerBlock
if tReach < horizon + 0.5 then
local fy = baseFloor + (i + 1) * block
local prior = 1.15 * math.exp(-0.5 * ((tReach - horizon) / 0.35) ^ 2)
tryFloor(fy, math.max(prior, 0.2), string.format("climb_phase_%d", i))
end
end

local hspG = math.sqrt(targetVel.X * targetVel.X + targetVel.Z * targetVel.Z)
local pureStackGrid = hspG < 8 or (classInfo.meanSpeed and classInfo.meanSpeed < 6)
do
local jPeriod = classInfo.jumpPeriod
local jVel = classInfo.jumpVelocity
local jBase = classInfo.jumpBase
local jStart = classInfo.jumpStart
local cStep = classInfo.climbStep
local jSeen = classInfo.jumpSeen or 0
local cSeen = classInfo.climbSeen or 0
local plrG = isFinite(opts.targetGravity) and opts.targetGravity or 196
if plrG <= 0 then plrG = 196 end
if not (isFinite(jVel) and jVel > 0) then jVel = 42.6 end
if not (isFinite(jPeriod) and jPeriod > 0.15) then
jPeriod = 0.52
end
if not (isFinite(cStep) and cStep > 1) then
cStep = block
end
if not isFinite(jBase) then jBase = curY end
for _, tOff in ipairs((not pureStackGrid) and { horizon * 0.7, horizon, horizon * 1.15, horizon * 1.35 } or {}) do
local since = lag + tOff
if isFinite(jStart) then
local clock = opts.now
if isFinite(clock) and isFinite(jStart) then
since = (clock - jStart) + lag + tOff * 0.15
end
end
local cycles = math.floor(since / math.max(jPeriod, 0.15))
local phaseT = since - cycles * jPeriod
local arc = math.max(jVel * phaseT - 0.5 * plrG * phaseT * phaseT, 0)
local climbY = jBase + cycles * cStep + arc
local floorY = math.floor(climbY / block) * block
local prior = 1.4
if jSeen >= 2 and cSeen >= 1 then prior = 1.7 end
tryFloor(floorY, prior, string.format("climb_hopf%.0f", floorY))
tryFloor(climbY, prior * 0.95, string.format("climb_hopy%.0f", math.floor(climbY)))
end
if (jSeen or 0) < 2 then
for i = 1, 6 do
local fy = baseFloor + i * block
local tReach = (fy - curY) / math.max(rate, 3)
if tReach >= 0 and tReach < horizon + 0.6 then
local prior = 1.25 * math.exp(-0.5 * ((tReach - horizon) / 0.4) ^ 2)
tryFloor(fy, math.max(prior, 0.25), string.format("climb_plat_%.0f", fy))
end
end
end
end
return out
end

function Ballistics.predictShotMulti(origin, speed, gravity, targetPos, targetVel, opts, classInfo)
opts = type(opts) == "table" and opts or {}
classInfo = type(classInfo) == "table" and classInfo or { scenario = "straight", jukeScore = 0, accel = ZERO, confidence = 0.5 }
if not (isVec(origin) and isVec(targetPos) and isVec(targetVel)) then return nil end

local hypotheses = {}
local profile = opts.predictionProfile == "linear" and "linear" or "arc"
local function add(name, prior, velocity, shotOpts)
local merged = {}
for k, v in pairs(opts) do merged[k] = v end
shotOpts = type(shotOpts) == "table" and shotOpts or {}
local clearKeys = shotOpts.clearKeys
if type(clearKeys) == "table" then
for i = 1, #clearKeys do merged[clearKeys[i]] = nil end
end
for k, v in pairs(shotOpts) do
if k ~= "clearKeys" and v ~= nil then merged[k] = v end
end
local aim, t, impact, meta = Ballistics.predictShot(origin, speed, gravity, targetPos, velocity or targetVel, merged)
if aim and t and impact and isFinite(t) and isVec(aim) and isVec(impact) then
hypotheses[#hypotheses + 1] = { name = name, scoreKey = profile .. ":" .. name, prior = math.max(prior, 0.001), aim = aim, t = t, impact = impact, meta = meta }
end
end

local scenario = classInfo.scenario or "straight"
local juke = classInfo.jukeScore or 0
local accel = classInfo.accel or ZERO
local allowSpeculativeJuke = opts.allowSpeculativeJuke == true
local motionConfidence = classInfo.fitConfidence or classInfo.confidence or 0.5
local cvPrior = profile == "linear" and 1.65 or 1.2
if scenario == "still" then
cvPrior = 1.5
elseif scenario == "juke" or juke >= 0.6 then
-- Never pay for speculative anti-juke by under-leading the measured motion.
cvPrior = profile == "linear" and 1.8 or 1.4
end
add("cv", cvPrior, targetVel, {
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "climbRate" },
})

local climbR = classInfo.climbRate
if (scenario == "climb" or (isFinite(climbR) and climbR >= 3)) and isFinite(climbR) then
local hspC = math.sqrt(targetVel.X * targetVel.X + targetVel.Z * targetVel.Z)
local climbPrior = (hspC < 8) and 0.45 or 1.15
local climbVel = Vector3.new(targetVel.X, math.clamp(climbR, 3, 28), targetVel.Z)
add("climb", climbPrior, climbVel, {
climbRate = climbR,
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "jump" },
})
end

local turnR = classInfo.turnRate
if isFinite(turnR) and math.abs(turnR) >= 0.3 and math.abs(turnR) <= 5
and scenario ~= "juke" and scenario ~= "knockback" and scenario ~= "climb" then
-- learned-only strafe/turn: need proven loss OR strong signal + confidence
local turnKey = profile .. ":turn"
local turnLoss = type(modelLoss) == "table" and modelLoss[turnKey]
local turnCnt = type(modelCount) == "table" and (modelCount[turnKey] or 0) or 0
local cvL = type(modelLoss) == "table" and modelLoss[profile .. ":cv"]
local proven = isFinite(turnLoss) and isFinite(cvL) and turnCnt >= 12 and turnLoss < cvL * 0.7
local strong = math.abs(turnR) >= 0.9 and motionConfidence >= 0.55
if proven or strong then
local turnPrior = math.clamp(0.65 + math.abs(turnR) * 0.22, 0.65, 1.4)
turnPrior = turnPrior * (profile == "linear" and 0.35 or 0.65)
if not proven then turnPrior = turnPrior * 0.55 end -- unproven strong signal: soft prior
add("turn", turnPrior, targetVel, {
turnRate = turnR,
turnSweepLimit = opts.turnSweepLimit or 0.36,
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "hop" },
})
end
end

if isVec(accel) and accel.Magnitude > 1.0 and scenario ~= "still" and scenario ~= "knockback" and scenario ~= "climb" then
add("damped", (profile == "linear" and 0.34 or 0.62) * (0.55 + motionConfidence * 0.45), targetVel, {
horizontalAccel = accel,
horizontalAccelDecay = scenario == "juke" and 3.2 or 2.4,
clearKeys = { "inputLead", "turnRate", "stopTime", "zigHalf", "zigLeft", "zigVelocity" },
})
end

if isVec(accel) and accel.Magnitude > 3 and accel.Magnitude <= 120 and scenario == "straight" and motionConfidence > 0.35 then
add("accel", (profile == "linear" and 0.18 or 0.34) * motionConfidence, targetVel, {
horizontalAccel = accel,
constantAccel = true,
clearKeys = { "horizontalAccelDecay", "inputLead", "turnRate", "stopTime", "zigHalf", "zigLeft", "zigVelocity" },
})
end

if isVec(classInfo.intentVelocity) and scenario ~= "juke" and scenario ~= "knockback" and scenario ~= "climb" then
local ik = profile .. ":intent"
local iLoss = type(modelLoss) == "table" and modelLoss[ik]
local iCnt = type(modelCount) == "table" and (modelCount[ik] or 0) or 0
local cvL2 = type(modelLoss) == "table" and modelLoss[profile .. ":cv"]
local provenI = isFinite(iLoss) and isFinite(cvL2) and iCnt >= 12 and iLoss < cvL2 * 0.7
local priorI = (profile == "linear" and 0.22 or 0.38) * (0.6 + motionConfidence * 0.4)
if not provenI then priorI = priorI * 0.4 end
if provenI or motionConfidence >= 0.5 then
add("intent", priorI, classInfo.intentVelocity, {
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "turnRate", "stopTime", "zigHalf", "zigLeft", "zigVelocity" },
})
end
end

local stopT = classInfo.stopTime
if isFinite(stopT) and stopT >= 0.04 and stopT <= 0.6 and scenario ~= "knockback" then
add("stop", (profile == "linear" and 0.34 or 0.56) * (0.65 + motionConfidence * 0.35), targetVel, {
stopTime = stopT,
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "turnRate", "zigHalf", "zigLeft", "zigVelocity" },
})
end

if isFinite(classInfo.zigHalf) and (classInfo.zigSeen or 0) >= 2
and isFinite(classInfo.zigLeft) and isVec(classInfo.zigVelocity) then
add("zig", profile == "linear" and 0.06 or 0.16, targetVel, {
zigHalf = classInfo.zigHalf,
zigLeft = classInfo.zigLeft,
zigVelocity = classInfo.zigVelocity,
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "turnRate", "stopTime" },
})
end

local ageGate = classInfo.jukeAge
local recentFlip = isFinite(ageGate) and ageGate >= 0 and ageGate < 0.55
local lagNow = isFinite(opts.latency) and opts.latency or 0.1
local highLag = lagNow >= 0.18
local strongJuke = (scenario == "juke")
or (juke >= 0.65 and recentFlip)
or (highLag and juke >= 0.55 and recentFlip)
-- v9.28: strongJuke always gets under/stop/phase (CV anchor still protects straight).
-- allowSpeculativeJuke only unlocks reverse + aggressive soft.
if strongJuke then
local flat = Vector3.new(targetVel.X, 0, targetVel.Z)
local sp = math.max(flat.Magnitude, 2)
local unit = flat.Magnitude > 1e-3 and flat.Unit or Vector3.new(1, 0, 0)
local underFrac = highLag and 0.40 or 0.55
local underPrior = highLag and 1.45 or 1.15
local softPrior = highLag and 0.85 or 0.6
local under = unit * (sp * underFrac)
add("juke_under", underPrior, Vector3.new(under.X, targetVel.Y, under.Z), {
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "climbRate" },
})
add("juke_stop", highLag and 0.95 or 0.55, Vector3.new(0, targetVel.Y, 0), {
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "climbRate" },
})
if allowSpeculativeJuke then
local soft = unit * (sp * 0.30)
add("juke_soft", softPrior, Vector3.new(soft.X, targetVel.Y, soft.Z), {
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "climbRate" },
})
local reverse = -unit * sp
add("juke_rev", 0.45, Vector3.new(reverse.X, targetVel.Y, reverse.Z), {
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "climbRate" },
})
end
local period = classInfo.jukePeriod
local age = classInfo.jukeAge
if isFinite(period) and period > 0.12 and period < 1.2 then
local since = isFinite(age) and age or (period * 0.5)
local toFlip = period - (since % period)
local estFlight = math.clamp((targetPos - origin).Magnitude / math.max(speed, 1), 0.05, 0.6)
local horizon = lagNow + estFlight
local vx, vz = targetVel.X, targetVel.Z
if toFlip < horizon * 1.35 then
local w1 = math.clamp(toFlip / math.max(horizon, 1e-3), 0, 1)
local w2 = 1 - w1
local phaseVel = Vector3.new(vx * w1 + (-vx) * w2, targetVel.Y, vz * w1 + (-vz) * w2)
add("juke_phase", highLag and 1.25 or 1.05, phaseVel, {
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "climbRate" },
})
end
if highLag then
local toFlip2 = toFlip + period * 0.5
if toFlip2 < horizon * 1.6 then
local w1b = math.clamp(toFlip2 / math.max(horizon, 1e-3), 0, 1)
local w2b = 1 - w1b
local phaseVel2 = Vector3.new(vx * w1b + (-vx) * w2b, targetVel.Y, vz * w1b + (-vz) * w2b)
add("juke_phase2", 0.75, phaseVel2, {
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "climbRate" },
})
end
end
end
end

if scenario == "climb" or (isFinite(climbR) and climbR >= 3) then
local block = 3.0
local hip = 2.0
local curY = targetPos.Y
local nextFloor = math.floor(curY / block) * block + block
local dy = math.max(0, nextFloor - curY)
local lagC = isFinite(opts.latency) and opts.latency or 0.1
local estFlight = math.clamp((targetPos - origin).Magnitude / math.max(speed, 1), 0.05, 0.8)
local horizon = lagC + estFlight
local hx, hz = targetVel.X, targetVel.Z

if dy > 0.25 and dy < 5.0 then
local tTo = math.clamp(dy / math.max(climbR or 8, 3), 0.08, 0.55)
local boost = math.clamp(dy / math.max(tTo, 0.08), 4, 30)
add("climb_block", 1.25, Vector3.new(hx, boost, hz), {
climbRate = boost,
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "jump" },
})
end
if dy < 3.5 then
local holdY = nextFloor + hip * 0.15
local holdVy = math.clamp((holdY - curY) / 0.22, 2, 22)
add("climb_hold", 1.05, Vector3.new(hx * 0.4, holdVy, hz * 0.4), {
climbRate = holdVy,
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "jump" },
})
end
local next2 = nextFloor + block
local dy2 = next2 - curY
if dy2 > 1.0 and dy2 < 7.5 and isFinite(climbR) and climbR >= 6 then
local boost2 = math.clamp(dy2 / 0.45, 6, 32)
add("climb_block2", 0.85, Vector3.new(hx, boost2, hz), {
climbRate = boost2,
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "jump" },
})
end
if targetVel.Y > 10 then
add("climb_jump", 1.1, targetVel, {
airborne = true,
clearKeys = { "climbRate", "horizontalAccel", "inputLead", "horizontalAccelDecay" },
})
end

if isFinite(climbR) and climbR >= 3 then
local rate = math.clamp(climbR, 3, 28)
local yAtH = curY + rate * horizon
local loFloor = math.floor(curY / block) * block
local hiFloor = math.floor(yAtH / block) * block + block * 2
for fy = loFloor, hiFloor, block do
if fy >= curY - 0.5 then
local need = fy + hip * 0.1 - curY
if need > -0.5 and need < rate * (horizon + 0.35) + 1.5 then
local vyFloor = math.clamp(need / math.max(horizon * 0.85, 0.12), 2, 34)
local tag = string.format("climb_floor_%.0f", fy)
add(tag, 0.95, Vector3.new(hx * 0.5, vyFloor, hz * 0.5), {
climbRate = vyFloor,
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "jump" },
})
end
end
end
add("climb_stack", 1.2, Vector3.new(hx * 0.15, rate, hz * 0.15), {
climbRate = rate,
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "jump" },
})
for _, scale in ipairs({ 0.7, 1.3, 1.6 }) do
local r2 = math.clamp(rate * scale, 3, 32)
add(string.format("climb_rate%.0f", r2 * 10), 0.7, Vector3.new(hx * 0.3, r2, hz * 0.3), {
climbRate = r2,
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "jump" },
})
end
end

do
local hspJ = math.sqrt(targetVel.X * targetVel.X + targetVel.Z * targetVel.Z)
if hspJ < 8 or (classInfo.meanSpeed and classInfo.meanSpeed < 6) then
-- pure stack: no jump-phase hyps
else
local jPeriod = 0.52
if isFinite(classInfo.jukePeriod) and classInfo.jukePeriod > 0.25 and classInfo.jukePeriod < 0.9 then
jPeriod = classInfo.jukePeriod
end
local lastVy = targetVel.Y
local sincePeak = 0
if lastVy > 12 then
sincePeak = 0.05
elseif lastVy > 0 then
sincePeak = jPeriod * 0.35
else
sincePeak = jPeriod * 0.7
end
local toPeak = jPeriod - (sincePeak % jPeriod)
if toPeak < horizon * 1.4 then
local peakVy = math.clamp(36 - 8 * (sincePeak / jPeriod), 12, 42)
add("climb_jpeak", 1.15, Vector3.new(hx, peakVy, hz), {
airborne = true,
clearKeys = { "climbRate", "horizontalAccel", "inputLead", "horizontalAccelDecay" },
})
end
local fallVy = math.clamp((climbR or 8) * 0.9, 3, 20)
add("climb_jfall", 0.9, Vector3.new(hx * 0.5, fallVy, hz * 0.5), {
climbRate = fallVy,
clearKeys = { "horizontalAccel", "inputLead", "horizontalAccelDecay", "jump" },
})
add("climb_jair", 0.8, targetVel, {
airborne = true,
clearKeys = { "climbRate", "horizontalAccel", "inputLead", "horizontalAccelDecay" },
})
if lastVy > 8 or lastVy < -2 then
add("climb_japex", 0.75, Vector3.new(hx * 0.4, math.max(lastVy * 0.3, 2), hz * 0.4), {
airborne = true,
clearKeys = { "climbRate", "horizontalAccel", "inputLead", "horizontalAccelDecay" },
})
end
end
end
end

do
local climbR2 = classInfo.climbRate
if scenario == "climb" or (isFinite(climbR2) and climbR2 >= 3) then
local grid = Ballistics.climbGridCandidates(origin, speed, gravity, targetPos, targetVel, opts, classInfo)
for _, g in ipairs(grid) do
hypotheses[#hypotheses + 1] = {
name = g.name,
prior = g.prior,
aim = g.aim,
t = g.t,
impact = g.impact,
meta = g.meta,
}
end
local rAim, rT, rImpact, rMeta = Ballistics.refineClimbAim(
origin, speed, gravity, targetPos, targetVel, opts, classInfo)
if rAim and rT and rImpact then
local prior = 1.85
if (classInfo.jumpSeen or 0) >= 2 and (classInfo.climbSeen or 0) >= 1 then
prior = 2.2
end
hypotheses[#hypotheses + 1] = {
name = (rMeta and rMeta.selectedModel) or "climb_refine",
prior = prior,
aim = rAim,
t = rT,
impact = rImpact,
meta = rMeta,
}
end
local hsp = math.sqrt(targetVel.X * targetVel.X + targetVel.Z * targetVel.Z)
local pureStack = hsp < 8 or (classInfo.meanSpeed and classInfo.meanSpeed < 6)
local jumpPhase = targetVel.Y > 10 or targetVel.Y < -6
if (pureStack or (classInfo.climbSeen or 0) >= 1) and not jumpPhase then
local stackHy = Ballistics.predictClimbStack(
origin, speed, gravity, targetPos, targetVel, opts, classInfo)
local boost = pureStack and 1.55 or 1.15
for _, g in ipairs(stackHy) do
hypotheses[#hypotheses + 1] = {
name = g.name,
prior = g.prior * boost,
aim = g.aim,
t = g.t,
impact = g.impact,
}
end
end
if jumpPhase then
if rAim and rT and rImpact then
hypotheses[#hypotheses + 1] = {
name = "climb_jump_refine",
prior = 2.15,
aim = rAim,
t = rT,
impact = rImpact,
meta = rMeta,
}
end
end
end
end

if #hypotheses == 0 then
return Ballistics.predictShot(origin, speed, gravity, targetPos, targetVel, opts)
end
if #hypotheses == 1 then
local h = hypotheses[1]
local meta = h.meta or {}
meta.multiModel, meta.hypotheses, meta.scenario = true, { { name = h.name, scoreKey = h.scoreKey, weight = 1, t = h.t, impact = h.impact } }, scenario
meta.selectedModel = h.name
meta.predictionProfile = profile
meta.cvAnchored = h.name == "cv"
return h.aim, h.t, h.impact, meta
end

-- Per-target online candidate loss (same principle as Aero's model scores).
local modelLoss, modelCount = classInfo.modelLoss, classInfo.modelCount
local cvScoreKey = profile .. ":cv"
if type(modelLoss) == "table" and type(modelCount) == "table" then
local cvLoss = modelLoss[cvScoreKey]
for _, h in ipairs(hypotheses) do
local count = modelCount[h.scoreKey] or 0
if h.name ~= "cv" and count >= 5 and isFinite(modelLoss[h.scoreKey]) then
local baseline = isFinite(cvLoss) and cvLoss or modelLoss[h.scoreKey]
local ratio = math.clamp((baseline + 0.75) / (modelLoss[h.scoreKey] + 0.75), 0.3, 1.7)
local reliability = 0.5 + 0.5 * ratio
h.prior = math.max(0.001, h.prior * reliability)
end
end
end
local priorSum, center = 0, ZERO
for _, h in ipairs(hypotheses) do priorSum = priorSum + h.prior; center = center + h.impact * h.prior end
center = center / math.max(priorSum, 1e-6)
local sumW, impactAcc = 0, ZERO
local sigma = isFinite(opts.hypothesisSigma) and math.max(opts.hypothesisSigma, 0.25) or 3.0
do
local ageS = classInfo.jukeAge
local recentS = isFinite(ageS) and ageS >= 0 and ageS < 0.55
local lagS = isFinite(opts.latency) and opts.latency or 0.1
if (scenario == "juke") or (juke >= 0.65 and recentS) or (lagS >= 0.18 and juke >= 0.55 and recentS) then
sigma = math.max(sigma, lagS >= 0.18 and 5.5 or 4.0)
end
end
local best, bestW = nil, -1
for _, h in ipairs(hypotheses) do
local residual = (h.impact - center).Magnitude
local confidence = math.exp(-0.5 * (residual / sigma) ^ 2)
local w = h.prior * confidence
h.weight, h.residual, h.confidence = w, residual, confidence
sumW = sumW + w
if w > bestW then best, bestW = h, w end
end
if sumW < 1e-6 then best = best or hypotheses[1]; sumW = 1; best.weight = 1 end
for _, h in ipairs(hypotheses) do
impactAcc = impactAcc + h.impact * (h.weight / sumW)
end
local pick, pickDist = best, math.huge
for _, h in ipairs(hypotheses) do
local d = (h.impact - impactAcc).Magnitude
if d < pickDist then
pickDist = d
pick = h
end
end
local ageGate2 = classInfo.jukeAge
local recent2 = isFinite(ageGate2) and ageGate2 >= 0 and ageGate2 < 0.55
local lag2 = isFinite(opts.latency) and opts.latency or 0.1
local strong2 = (scenario == "juke") or (juke >= 0.65 and recent2)
or (lag2 >= 0.18 and juke >= 0.55 and recent2)
if strong2 then
local slack = lag2 >= 0.18 and 1.85 or 1.0
for _, h in ipairs(hypotheses) do
if h.name == "juke_under" or h.name == "juke_phase" or h.name == "juke_stop"
or h.name == "juke_phase2" or h.name == "juke_soft" then
local d = (h.impact - impactAcc).Magnitude
if d <= pickDist + slack then
pick = h
pickDist = d
end
end
end
end
best = pick or best

do
local climbR3 = classInfo.climbRate
local isClimb = (scenario == "climb") or (isFinite(climbR3) and climbR3 >= 3)
if isClimb and best and isVec(best.impact) then
local block = 3.0
local hipP = isFinite(opts.hipHeight) and opts.hipHeight or 2.0
local rate3 = isFinite(climbR3) and climbR3 or 10
local lag3 = isFinite(opts._rawLag) and opts._rawLag
or (isFinite(opts.latency) and opts.latency or 0.1)
local estF = math.clamp((targetPos - origin).Magnitude / math.max(speed, 1), 0.05, 1.4)
local expY = targetPos.Y + rate3 * (lag3 + estF)
local snapY = math.floor(best.impact.Y / block + 0.5) * block
local snapY2 = math.floor(expY / block + 0.5) * block
local candidates = { best }
for _, h in ipairs(hypotheses) do
if type(h.name) == "string" and (
h.name:find("climb_grid", 1, true)
or h.name:find("climb_phase", 1, true)
or h.name:find("climb_hop", 1, true)
or h.name:find("climb_plat", 1, true)
or h.name:find("climb_refine", 1, true)
or h.name:find("climb_tower", 1, true)
or h.name:find("stack_f", 1, true)
or h.name:find("stack_t", 1, true)
or h.name:find("stack_cont", 1, true)
or h.name == "stack_mid"
or h.name == "climb_stack"
or h.name == "climb_jump_refine"
or h.name:find("climb_floor", 1, true)
) then
candidates[#candidates + 1] = h
end
end
local function score(h)
if not (h and isVec(h.impact)) then return 1e9 end
local dy1 = math.abs(h.impact.Y - snapY)
local dy2 = math.abs(h.impact.Y - snapY2)
local dy = math.min(dy1, dy2)
local dCons = (h.impact - impactAcc).Magnitude
local bonus = 0
if type(h.name) == "string" and (h.name:find("stack", 1, true) or h.name:find("refine", 1, true)) then
bonus = -0.4
end
return dy * 1.4 + dCons * 0.35 + bonus
end
local bestS, bestH = score(best), best
for _, h in ipairs(candidates) do
local s = score(h)
if s < bestS then bestS, bestH = s, h end
end
best = bestH or best
-- v9.24 FIX: pt is already the led impact position. Re-solve with ZERO velocity
-- so predictShot does not double-lead. (Was: hLead = targetVel → double lead.)
if best and isVec(best.impact) then
local ySnap = math.floor(best.impact.Y / block + 0.5) * block + hipP
local pt = Vector3.new(best.impact.X, ySnap, best.impact.Z)
local shotOpts = {}
for k, v in pairs(opts) do shotOpts[k] = v end
shotOpts.latency = 0
shotOpts.climbRate = nil
shotOpts.airborne = false
shotOpts.jump = nil
shotOpts.horizontalAccel = nil
local reAim, reT, reImpact = Ballistics.predictShot(
origin, speed, gravity, pt, Vector3.zero, shotOpts)
if reAim and reT and reImpact then
best.aim = reAim
best.t = reT
best.impact = Vector3.new(reImpact.X, ySnap, reImpact.Z)
else
best.impact = Vector3.new(best.impact.X, ySnap, best.impact.Z)
end
end
end
end

-- Conservative anchor: CV is always present and always exactly solved. Non-physics
-- model candidates cannot pull the shot far away from it, and juke never forces CV off.
do
local anchor
for _, h in ipairs(hypotheses) do
if h.name == "cv" then anchor = h; break end
end
if anchor and best then
local name = best.name or ""
local nonPhysics = name == "damped" or name == "accel" or name == "turn"
or name == "intent" or name == "stop" or (name:find("juke", 1, true) == 1)
local cap = isFinite(opts.maxLeadDeviation) and math.max(opts.maxLeadDeviation, 0.1)
or (profile == "linear" and 0.95 or 1.8)
local isClimbSc = scenario == "climb" or (isFinite(classInfo.climbRate) and classInfo.climbRate >= 3)
local climbName = name:find("climb", 1, true) or name:find("stack", 1, true)
if isClimbSc and not climbName and name ~= "cv" then
local climbBest
for _, h in ipairs(hypotheses) do
local hn = h.name or ""
if hn:find("stack", 1, true) or hn:find("climb_refine", 1, true)
or hn:find("climb_grid", 1, true) or hn == "climb_jump_refine" then
if not climbBest or (h.prior or 0) > (climbBest.prior or 0) then
climbBest = h
end
end
end
if climbBest then best = climbBest end
elseif scenario == "juke" or (classInfo.jukeScore or 0) >= 0.6 then
-- allow under/stop/phase; block only soft/rev/speculative pull
local okJuke = name == "cv" or name == "juke_under" or name == "juke_stop"
or name == "juke_phase" or name == "juke_phase2" or name == "zig"
if not okJuke then
-- pick best among safe juke hyps
local safe
for _, h in ipairs(hypotheses) do
local hn = h.name or ""
if hn == "cv" or hn == "juke_under" or hn == "juke_stop"
or hn == "juke_phase" or hn == "juke_phase2" or hn == "zig" then
if not safe or (h.prior or 0) > (safe.prior or 0) then safe = h end
end
end
best = safe or anchor
end
elseif nonPhysics and (best.impact - anchor.impact).Magnitude > cap then
best = anchor
end
end
end

local metaOnlineSelected = nil
-- Online-best override (v9.28): stricter proof, climb never overridden,
-- turn/damped/accel/intent/stop require higher count + larger margin.
do
local allowOnline = opts.allowOnlineModelSelection ~= false
-- climb floors are discrete; online CV swap destroys stack_f selection
if scenario == "climb" or (isFinite(classInfo.climbRate) and classInfo.climbRate >= 3) then
allowOnline = false
end
if allowOnline and type(modelLoss) == "table" and type(modelCount) == "table" then
local cvLoss = modelLoss[cvScoreKey]
local learned, learnedLoss = nil, math.huge
-- need meaningful CV baseline
if isFinite(cvLoss) and cvLoss > 0.08 then
for _, h in ipairs(hypotheses) do
local count = modelCount[h.scoreKey] or 0
local loss = modelLoss[h.scoreKey]
if h.name == "cv" or not isFinite(loss) then
-- skip
elseif count < 12 then
-- not enough evidence
else
local ratioLimit = 0.62
local minCount = 12
local allowed = true
local nm = h.name or ""
-- juke: only proven zig
if scenario == "juke" or (classInfo.jukeScore or 0) >= 0.6 then
allowed = (nm == "zig") and count >= 16 and loss < cvLoss * 0.55
ratioLimit = 0.55
minCount = 16
-- speculative non-physics need more proof
elseif nm == "turn" or nm == "damped" or nm == "accel" or nm == "intent" or nm == "stop" then
minCount = 18
ratioLimit = 0.55
allowed = count >= minCount
-- climb/stack names should never be online-swapped onto non-climb
elseif nm:find("climb", 1, true) or nm:find("stack", 1, true) then
allowed = false
-- juke_* names only when scenario is juke (handled above)
elseif nm:find("juke", 1, true) == 1 then
allowed = false
end
if allowed and count >= minCount and loss < cvLoss * ratioLimit and loss < learnedLoss then
learned, learnedLoss = h, loss
end
end
end
end
if learned then
best = learned
metaOnlineSelected = learned.name
end
end
end

local meta = best.meta or {}
meta.multiModel, meta.hypotheses, meta.scenario, meta.jukeScore = true, {}, scenario, juke
meta.predictionProfile = profile
meta.cvAnchored = best.name == "cv"
meta.onlineModelSelected = metaOnlineSelected or nil
for _, h in ipairs(hypotheses) do
meta.hypotheses[#meta.hypotheses + 1] = { name = h.name, scoreKey = h.scoreKey, prior = h.prior, weight = h.weight / sumW, residual = h.residual, confidence = h.confidence, t = h.t, impact = h.impact }
end
meta.fusionSpread = (impactAcc - center).Magnitude
meta.selectedModel = best.name
return best.aim, best.t, best.impact, meta
end

local kbProbeMeasurements = { air = {}, ground = {} }
local function probeDecayRecord(decay, airborne)
if not (type(decay) == 'number' and decay == decay and decay > 0.1 and decay < 20) then return end
local list = airborne and kbProbeMeasurements.air or kbProbeMeasurements.ground
list[#list + 1] = decay
if #list > 20 then table.remove(list, 1) end
end
local function probeDecayAvg(airborne)
local list = airborne and kbProbeMeasurements.air or kbProbeMeasurements.ground
if #list == 0 then return nil end
local s = 0
for i = 1, #list do s = s + list[i] end
return s / #list
end

--═════════════════════════════════════════════════════
-- 3) Tracker
--═════════════════════════════════════════════════════
local TRACK_RESET_GAP = 0.75
local TRACK_WINDOW = 0.28
local TRACK_MAX_SAMPLES = 16
local TRACK_MAX_SPEED = 260
local KB_DURATION = 0.65
local KB_DECAY_AIR = 1.8
local KB_DECAY_GROUND = 3.5
local KIN_WINDOW = 0.85
local MIN_OBSERVE_INTERVAL = 0.012

function Ballistics.newTracker(opts)
opts = type(opts) == 'table' and opts or {}
-- v9.24 FIX: weak tables (was: plain {} → leak on target despawn)
local tracks = setmetatable({}, { __mode = 'k' })
local stateEst = setmetatable({}, { __mode = 'k' })

local function keyOf(root) return root end

local function restart(key, position, velocity, now, airborne)
tracks[key] = {
samples = { { p = position, t = now, v = velocity } },
kinSamples = { { p = position, t = now } },
lastTime = now,
velocity = velocity,
airborne = airborne,
jukeStartedAt = nil,
knockback = nil,
expectedKnockback = nil,
hop = nil,
scenario = "still",
jukeScore = 0,
fitConfidence = 0,
horizontalAccel = ZERO,
stateVel = velocity,
stateAccel = ZERO,
jumpVelocity = nil,
jumpPeriod = nil,
jumpStart = nil,
jumpBase = nil,
jumpSeen = 0,
jumpDrift = nil,
climbStep = nil,
climbSeen = 0,
prevAirborne = airborne,
prevVy = velocity.Y,
modelLoss = {},
modelCount = {},
pendingModels = {},
lastModelRecord = -math.huge,
zigDirection = nil, zigReversal = nil, zigHalf = nil, zigSeen = 0, zigSpeed = 0,
}
if not stateEst[key] then
stateEst[key] = Ballistics.newStateEstimator({})
else
stateEst[key].reset()
end
stateEst[key].update(position, now)
end

local function processPendingModels(track, position, assemblyVelocity, now)
if type(track.pendingModels) ~= "table" or #track.pendingModels == 0 then return end
for i = #track.pendingModels, 1, -1 do
local item = track.pendingModels[i]
if now >= item.due then
local late = math.clamp(now - item.due, 0, 0.08)
local observed = position - assemblyVelocity * late
local loss = (item.impact - observed).Magnitude
if isFinite(loss) and loss < 40 then
local previous = track.modelLoss[item.name]
track.modelLoss[item.name] = previous and (previous + (loss - previous) * 0.2) or loss
track.modelCount[item.name] = (track.modelCount[item.name] or 0) + 1
end
table.remove(track.pendingModels, i)
elseif now - item.due > 0.25 then
table.remove(track.pendingModels, i)
end
end
end

local function update(root, position, assemblyVelocity, now, ctx)
ctx = ctx or {}
if not (root and isVec(position) and isVec(assemblyVelocity) and isFinite(now)) then
return nil, "bad", {}
end
local key = keyOf(root)
local track = tracks[key]
if not track or (now - track.lastTime) > TRACK_RESET_GAP then
restart(key, position, assemblyVelocity, now, ctx.airborne)
track = tracks[key]
return assemblyVelocity, "fresh", {
scenario = "still",
fitConfidence = 0.2,
horizontalAccel = ZERO,
jukeScore = 0,
}
end
local dt = now - track.lastTime
if dt < MIN_OBSERVE_INTERVAL then
return track.velocity, "stale", track
end

local instant = (position - track.samples[#track.samples].p) / math.max(dt, 1e-3)
local limit = (math.max(track.velocity.Magnitude, assemblyVelocity.Magnitude) + 30) * dt * 1.5
local agree = assemblyVelocity.Magnitude > 5
and instant.Magnitude > 5
and assemblyVelocity.Unit:Dot(instant.Unit) > 0.75
if (instant.Magnitude > TRACK_MAX_SPEED or (position - track.samples[#track.samples].p).Magnitude > limit)
and not agree then
restart(key, position, assemblyVelocity, now, ctx.airborne)
return assemblyVelocity, "teleport", {}
end

processPendingModels(track, position, assemblyVelocity, now)

local fused = assemblyVelocity
if instant.Magnitude > 1 then
local w = agree and 0.35 or 0.55
fused = assemblyVelocity * (1 - w) + instant * w
end

track.samples[#track.samples + 1] = { p = position, t = now, v = fused }
while #track.samples > TRACK_MAX_SAMPLES
or (#track.samples > 2 and now - track.samples[1].t > TRACK_WINDOW) do
table.remove(track.samples, 1)
end
track.kinSamples[#track.kinSamples + 1] = { p = position, t = now }
while #track.kinSamples > 1 and now - track.kinSamples[1].t > KIN_WINDOW do
table.remove(track.kinSamples, 1)
end

local se = stateEst[key]
if not se then
se = Ballistics.newStateEstimator({})
stateEst[key] = se
end
local sp, sv, sa = se.update(position, now)
track.stateVel = sv
track.stateAccel = sa

local class = classifyFromSamples(track.samples, now)
-- Circular-heading model: unwrap horizontal headings and fit angular velocity.
local turnEstimate, turnFit = nil, 0
do
local samples = track.samples
if #samples >= 4 then
local angles, times = {}, {}
local previous, unwrapped = nil, 0
for i = 1, #samples do
local v = samples[i].v
if v.X * v.X + v.Z * v.Z >= 64 then
local angle = math.atan2(v.Z, v.X)
if previous then
local delta = angle - previous
while delta > math.pi do delta = delta - 2 * math.pi end
while delta < -math.pi do delta = delta + 2 * math.pi end
unwrapped = unwrapped + delta
else
unwrapped = angle
end
previous = angle
angles[#angles + 1], times[#times + 1] = unwrapped, samples[i].t
end
end
local n = #angles
if n >= 4 and times[n] - times[1] >= 0.12 then
local st, angleSum, stt, sta = 0, 0, 0, 0
for i = 1, n do
local t, a = times[i] - times[1], angles[i]
st, angleSum, stt, sta = st + t, angleSum + a, stt + t * t, sta + t * a
end
local det = n * stt - st * st
if math.abs(det) > 1e-8 then
local slope = (n * sta - st * angleSum) / det
if isFinite(slope) and math.abs(slope) >= 0.2 and math.abs(slope) <= 5 then
turnEstimate, turnFit = slope, math.min(1, n / 7)
end
end
end
end
end
if turnEstimate and class.jukeScore < 0.45 and not track.knockback then
track.turnRate = track.turnRate and (track.turnRate * 0.65 + turnEstimate * 0.35) or turnEstimate
track.turnSeen = math.min((track.turnSeen or 0) + 1, 20)
elseif track.turnRate then
track.turnRate = track.turnRate * 0.8
track.turnSeen = math.max(0, (track.turnSeen or 0) - 1)
if math.abs(track.turnRate) < 0.2 then track.turnRate = nil end
end
-- Repetitive strafe clock, used only by the low-prior zig candidate and online scorer.
do
local flat = Vector3.new(assemblyVelocity.X, 0, assemblyVelocity.Z)
if flat.Magnitude > 4 and not track.knockback then
track.zigSpeed = track.zigSpeed > 0 and (track.zigSpeed * 0.8 + flat.Magnitude * 0.2) or flat.Magnitude
local unit = flat.Unit
local prev = track.zigDirection
if prev and unit:Dot(prev) < 0.35 and (not track.zigReversal or now - track.zigReversal > 0.05) then
local lastFlip = track.zigReversal
if lastFlip then
local half = now - lastFlip
if half > 0.08 and half < 1.2 then
track.zigHalf = track.zigHalf and (track.zigHalf * 0.65 + half * 0.35) or half
track.zigSeen = math.min((track.zigSeen or 0) + 1, 8)
end
end
track.zigDirection = unit
track.zigReversal = now
elseif not prev or unit:Dot(prev) > 0.5 then
track.zigDirection = unit
end
elseif flat.Magnitude < 1 then
track.zigDirection = nil
end
if track.zigReversal and now - track.zigReversal > (track.zigHalf and track.zigHalf * 1.5 or 2.5) then
track.zigHalf, track.zigReversal, track.zigSeen = nil, nil, 0
end
end

track.scenario = class.scenario
track.jukeScore = class.jukeScore
track.jukeAge = class.jukeAge
track.fitConfidence = class.confidence
track.horizontalAccel = class.accel
track.climbRate = class.climbRate or 0
track.meanSpeed = class.meanSpeed or 0
track.jukePeriod = class.jukePeriod
if class.jukeScore >= 0.55 and not track.jukeStartedAt then
track.jukeStartedAt = now
elseif class.jukeScore < 0.3 then
track.jukeStartedAt = nil
end

if track.knockback and now > track.knockback.untilT then
track.knockback = nil
end
if track.expectedKnockback and now > track.expectedKnockback.untilT then
track.expectedKnockback = nil
end
do
local prevV = track.velocity
local dv = fused - prevV
local dvH = Vector3.new(dv.X, 0, dv.Z)
local damageBoost = false
if ctx.damageTime and isFinite(ctx.damageTime) then
local age = now - ctx.damageTime
if age >= 0 and age < 0.35 then damageBoost = true end
end
local thresh = damageBoost and 12 or 22
if dvH.Magnitude > thresh and dt < 0.12 and not track.knockback then
local decay = (ctx.airborne and KB_DECAY_AIR) or KB_DECAY_GROUND
if opts.getAirDecay and ctx.airborne then
local d = opts.getAirDecay(); if type(d) == 'number' and d > 0 then decay = d end
elseif opts.getGroundDecay and not ctx.airborne then
local d = opts.getGroundDecay(); if type(d) == 'number' and d > 0 then decay = d end
end
track.knockback = {
base = ZERO,
push = dvH,
decay = decay,
baseY = 0,
pushY = math.clamp(dv.Y, -40, 60),
untilT = now + KB_DURATION,
detectedAt = now,
lastSpeed = dvH.Magnitude,
lastSampleT = now,
}
track.scenario = "knockback"
elseif track.knockback and dt > 1e-3 then
local kb = track.knockback
local curH = Vector3.new(fused.X, 0, fused.Z).Magnitude
local prevS = kb.lastSpeed
if type(prevS) == 'number' and prevS > 2 and curH > 0.5 and curH < prevS then
local ratio = math.clamp(curH / prevS, 1e-3, 0.999)
local lambda = -math.log(ratio) / dt
if lambda > 0.2 and lambda < 15 then
probeDecayRecord(lambda, ctx.airborne == true)
kb.decay = kb.decay + (lambda - kb.decay) * 0.25
end
end
kb.lastSpeed = curH
kb.lastSampleT = now
end
end

do
local inair = ctx.airborne == true
local nowVy = fused.Y
local prevVy = track.prevVy or 0
local wasAir = track.prevAirborne == true
if inair and (not wasAir or (prevVy <= 0 and nowVy > 8)) and not track.knockback then
local takeoff = nowVy
local takeoffBase = position.Y
local ref = track.jumpVelocity or takeoff
if takeoff < ref * 1.5 and takeoff > ref * 0.5 then
track.jumpVelocity = track.jumpVelocity
and (track.jumpVelocity + (takeoff - track.jumpVelocity) * 0.35)
or takeoff
if track.jumpStart then
local period = now - track.jumpStart
local rise = track.jumpBase and (takeoffBase - track.jumpBase) or nil
if period > 0.15 and period < 1.5 then
if track.jumpPeriod then
local drift = math.abs(period - track.jumpPeriod) / math.max(track.jumpPeriod, 1e-3)
track.jumpDrift = track.jumpDrift
and (track.jumpDrift + (drift - track.jumpDrift) * 0.35)
or drift
end
track.jumpPeriod = track.jumpPeriod
and (track.jumpPeriod + (period - track.jumpPeriod) * 0.35)
or period
track.jumpSeen = math.min((track.jumpSeen or 0) + 1, 6)
else
track.jumpSeen, track.jumpPeriod = 0, nil
end
if period > 0.15 and period < 1.5 and rise and rise > 1 and rise < 8 then
track.climbStep = track.climbStep
and (track.climbStep + (rise - track.climbStep) * 0.35)
or rise
track.climbSeen = math.min((track.climbSeen or 0) + 1, 6)
end
end
track.jumpStart = now
track.jumpBase = takeoffBase
elseif not track.jumpVelocity then
track.jumpVelocity = takeoff
track.jumpStart = now
track.jumpBase = takeoffBase
end
end
if track.jumpPeriod and track.jumpStart
and now - track.jumpStart > track.jumpPeriod
+ math.max(0.1, track.jumpPeriod * (track.jumpDrift or 0) * 2) then
track.jumpPeriod, track.jumpSeen = nil, 0
end
if inair or (track.climbRate or 0) >= 3 then
local block = 3.0
local near = position.Y - math.floor(position.Y / block + 0.5) * block
if math.abs(near) < 0.55 and nowVy > 1.5 then
local snapY = math.floor(position.Y / block + 0.5) * block
if track.lastSnapY and math.abs(snapY - track.lastSnapY - block) < 0.8 then
local dtSnap = now - (track.lastSnapT or now)
if dtSnap > 0.12 and dtSnap < 1.2 then
track.climbStep = track.climbStep
and (track.climbStep + (block - track.climbStep) * 0.4)
or block
track.jumpPeriod = track.jumpPeriod
and (track.jumpPeriod + (dtSnap - track.jumpPeriod) * 0.35)
or dtSnap
track.climbSeen = math.min((track.climbSeen or 0) + 1, 8)
track.jumpSeen = math.min((track.jumpSeen or 0) + 1, 8)
end
end
track.lastSnapY = snapY
track.lastSnapT = now
end
end
track.prevAirborne = inair
track.prevVy = nowVy
end

track.velocity = fused
track.lastTime = now
track.airborne = ctx.airborne == true

-- A stacked climb is periodic: instantaneous Y velocity can be near zero
-- between hops even though the target is gaining one block per cycle.
local effectiveClimbRate = track.climbRate or 0
local repeatedStackClimb = (track.climbSeen or 0) >= 2
and isFinite(track.climbStep) and track.climbStep >= 2.0
and isFinite(track.jumpPeriod) and track.jumpPeriod > 0.15
if repeatedStackClimb then
local stepRate = math.clamp(track.climbStep / track.jumpPeriod, 3, 28)
if effectiveClimbRate < 3 then
effectiveClimbRate = stepRate
else
effectiveClimbRate = math.clamp(effectiveClimbRate * 0.65 + stepRate * 0.35, 3, 28)
end
if track.jukeScore < 0.55 then
track.scenario = "climb"
end
end

local info = {
scenario = track.scenario,
jukeScore = track.jukeScore,
jukeAge = track.jukeAge,
fitConfidence = track.fitConfidence,
horizontalAccel = track.horizontalAccel,
climbRate = effectiveClimbRate,
meanSpeed = track.meanSpeed or 0,
jukePeriod = track.jukePeriod,
turnRate = (track.turnSeen or 0) >= 2 and turnFit > 0 and track.turnRate or nil,
stateVel = track.stateVel,
stateAccel = track.stateAccel,
knockback = track.knockback,
expectedKnockback = track.expectedKnockback,
hop = track.hop,
airborne = track.airborne,
jumpVelocity = track.jumpVelocity,
jumpPeriod = track.jumpPeriod,
jumpStart = track.jumpStart,
jumpBase = track.jumpBase,
jumpSeen = track.jumpSeen or 0,
climbStep = track.climbStep,
climbSeen = track.climbSeen or 0,
repeatedStackClimb = repeatedStackClimb,
modelLoss = track.modelLoss,
modelCount = track.modelCount,
stopTime = (function()
local flat = Vector3.new(fused.X, 0, fused.Z)
local a = Vector3.new(track.horizontalAccel.X, 0, track.horizontalAccel.Z)
if flat.Magnitude > 2 and a.Magnitude > 2 then
local decel = -a:Dot(flat.Unit)
local tStop = decel > 5 and flat.Magnitude / decel or nil
if tStop and tStop >= 0.04 and tStop <= 0.6 then return tStop end
end
return nil
end)(),
zigHalf = track.zigHalf,
zigLeft = track.zigHalf and track.zigReversal and math.clamp(track.zigHalf - (now - track.zigReversal), 0, track.zigHalf) or nil,
zigSeen = track.zigSeen or 0,
zigVelocity = (function()
local av = Vector3.new(assemblyVelocity.X, 0, assemblyVelocity.Z)
if av.Magnitude > 2 then return av.Unit * (track.zigSpeed and track.zigSpeed > 0 and math.min(track.zigSpeed, av.Magnitude * 1.2) or av.Magnitude) end
return nil
end)(),
}
return fused, "ok", info
end

local function expect(root, push, untilT, lift)
if not root then return false end
local key = keyOf(root)
local track = tracks[key]
if not track then return false end
local decay = track.airborne and KB_DECAY_AIR or KB_DECAY_GROUND
if opts.getAirDecay and track.airborne then
local d = opts.getAirDecay()
if type(d) == 'number' and d > 0 then decay = d end
elseif opts.getGroundDecay and not track.airborne then
local d = opts.getGroundDecay()
if type(d) == 'number' and d > 0 then decay = d end
end
track.expectedKnockback = {
push = push,
decay = decay,
delay = math.max(0, untilT - os.clock()),
lift = lift or 0,
untilT = untilT + KB_DURATION,
}
return true
end

local function forget(root)
if root then
tracks[root] = nil
stateEst[root] = nil
end
end

local function recordModels(root, meta, latency, rootOffset)
if not (root and type(meta) == "table" and type(meta.hypotheses) == "table") then return end
local track = tracks[keyOf(root)]
if not track then return end
local now = os.clock()
if now - (track.lastModelRecord or -math.huge) < 0.06 then return end
track.lastModelRecord = now
track.pendingModels = track.pendingModels or {}
while #track.pendingModels > 32 do table.remove(track.pendingModels, 1) end
local offset = isVec(rootOffset) and rootOffset or ZERO
local added = 0
for _, h in ipairs(meta.hypotheses) do
if added >= 10 then break end
if type(h) == "table" and type(h.name) == "string" and isVec(h.impact)
and isFinite(h.t) and h.t > 0 and h.t < 5 then
track.pendingModels[#track.pendingModels + 1] = {
name = h.scoreKey or h.name,
impact = h.impact + offset,
due = now + math.max(latency or 0, 0) + h.t,
}
added = added + 1
end
end
end

return {
update = update,
expect = expect,
forget = forget,
recordModels = recordModels,
}
end

function Ballistics.newLatencyFilter(opts)
opts = type(opts) == 'table' and opts or {}
local alpha = isFinite(opts.alpha) and math.clamp(opts.alpha, 0.01, 1) or 0.2
local maxLag = isFinite(opts.maxLag) and math.clamp(opts.maxLag, 0.01, 1.5) or 0.55
local value = nil
return {
add = function(x)
if not isFinite(x) or x < 0 then return end
x = math.min(x, maxLag)
if value == nil then value = x else value = value + (x - value) * alpha end
end,
get = function() return value end,
}
end

function Ballistics.newAimSmoother(opts)
opts = type(opts) == 'table' and opts or {}
local alpha = isFinite(opts.alpha) and math.clamp(opts.alpha, 0.05, 1) or 0.6
local deadzone = isFinite(opts.deadzone) and math.max(opts.deadzone, 0) or 0.15
local last = nil
return {
peek = function(aim)
if not last then return aim end
local d = aim - last
if d.Magnitude < deadzone then return last end
return last + d * alpha
end,
apply = function(aim) last = aim end,
reset = function() last = nil end,
}
end

local AUTO_CALIBRATE_LAG = true
local AUTO_CALIBRATE_SCALE = true

--═════════════════════════════════════════════════════
-- 4) ErrorCorrection (v9.24 FIX: lagBias single gate)
--═════════════════════════════════════════════════════
local ErrorCorrection = (function()
local EC = {}
function EC.new()
local self = { byWeapon = {}, fpsEma = 60 }
local function bucket(weaponId)
weaponId = weaponId or "_default"
local b = self.byWeapon[weaponId]
if not b then
b = {
misses = {}, lagBias = 0, hScale = 1, vScale = 1,
realHits = 0, shots = 0, bias = ZERO, biasCount = 0, biasFlight = 0.3,
}
self.byWeapon[weaponId] = b
end
return b
end
function self.noteFps(dt)
if isFinite(dt) and dt > 0 and dt < 0.2 then
local fps = 1 / dt
self.fpsEma = self.fpsEma + (fps - self.fpsEma) * 0.05
end
end
function self.reportOutcome(predicted, observed, flight, scenario, now, opts)
opts = type(opts) == 'table' and opts or {}
if not (isVec(predicted) and isVec(observed)) then return end
local err = (predicted - observed).Magnitude
if err > 25 then return end
local b = bucket(opts.weaponId)
b.shots = b.shots + 1
if opts.realHit == true then b.realHits = b.realHits + 1 end
b.misses[#b.misses + 1] = err
while #b.misses > 80 do table.remove(b.misses, 1) end
local miss = observed - predicted

-- Convert along-motion displacement into seconds: Δt ≈ miss·v / |v|².
-- The previous fixed-studs gain could not distinguish 16 studs/s from 60 studs/s.
if AUTO_CALIBRATE_LAG and isVec(opts.targetVelocity) and scenario ~= "juke" and scenario ~= "knockback" then
local tv = opts.targetVelocity
local vv = tv:Dot(tv)
if vv > 4 then
local dtError = miss:Dot(tv) / vv
if isFinite(dtError) then
local bounded = math.clamp(dtError, -0.06, 0.06)
b.lagBias = math.clamp(b.lagBias * 0.995 + bounded * 0.12, -0.08, 0.08)
end
end
end

-- Cross-track error is not a horizontal-speed scale error. Keep scale learning
-- disabled and learn the bounded residual vector directly instead.
if isVec(miss) and err < 14 then
local clipped = miss.Magnitude > 6 and miss.Unit * 6 or miss
local gain = b.biasCount < 8 and 0.16 or 0.07
b.bias = b.bias + (clipped - b.bias) * gain
if b.bias.Magnitude > 3 then b.bias = b.bias.Unit * 3 end
b.biasCount = math.min(b.biasCount + 1, 200)
if isFinite(flight) and flight > 0 then
b.biasFlight = b.biasCount <= 2 and flight or (b.biasFlight * 0.9 + flight * 0.1)
end
end
end
function self.getLag(latency, weaponId)
local b = bucket(weaponId)
return math.max(0, (latency or 0) + b.lagBias)
end
function self.scales(weaponId)
local b = bucket(weaponId)
return b.hScale, b.vScale
end
function self.getBias(weaponId, flight)
local b = bucket(weaponId)
if b.biasCount < 6 or b.bias.Magnitude < 0.02 then return ZERO end
local countWeight = math.clamp((b.biasCount - 4) / 12, 0, 1)
local horizonWeight = 1
if isFinite(flight) and flight > 0 and b.biasFlight > 0 then
local width = math.max(0.12, b.biasFlight * 0.55)
local z = (flight - b.biasFlight) / width
horizonWeight = math.exp(-0.5 * z * z)
end
return b.bias * (countWeight * horizonWeight * 0.75)
end
function self.getStats(weaponId)
local b = bucket(weaponId)
local arr = {}
for i = 1, #b.misses do arr[i] = b.misses[i] end
table.sort(arr)
local p95 = arr[math.max(1, math.ceil(#arr * 0.95))] or 0
local mean = 0
for i = 1, #arr do mean = mean + arr[i] end
if #arr > 0 then mean = mean / #arr end
return {
p95Miss = p95,
meanMiss = mean,
n = #arr,
realHitRate = b.shots > 0 and (b.realHits / b.shots) or nil,
lagBias = b.lagBias,
biasVector = b.bias,
biasSamples = b.biasCount,
}
end
return self
end
return EC
end)()

local adaptiveEC = ErrorCorrection.new()

local function reportPredictionOutcome(predictedImpact, observedPos, flight, scenario, now, opts)
return adaptiveEC.reportOutcome(predictedImpact, observedPos, flight, scenario, now, opts)
end
local function getCorrectionStats(weaponId) return adaptiveEC.getStats(weaponId) end

local Profiler = (function()
local P = {}
function P.new()
local self = { calls = 0, total = 0, max = 0, errors = 0, no_solution = 0, samples = {} }
function self.record(dt, errored, noSolution)
self.calls = self.calls + 1
self.total = self.total + dt
if dt > self.max then self.max = dt end
if errored then self.errors = self.errors + 1 end
if noSolution then self.no_solution = self.no_solution + 1 end
local s = self.samples
s[#s + 1] = dt
while #s > 120 do table.remove(s, 1) end
end
function self.avg()
if self.calls == 0 then return 0 end
return self.total / self.calls
end
function self.p95()
if #self.samples < 10 then return self.max end
local s = {}
for i = 1, #self.samples do s[i] = self.samples[i] end
table.sort(s)
return s[math.floor(#s * 0.95) + 1] or self.max
end
function self.stats()
return {
calls = self.calls,
avgMs = self.avg() * 1000,
p95Ms = self.p95() * 1000,
maxMs = self.max * 1000,
errors = self.errors,
noSolution = self.no_solution,
}
end
function self.reset()
self.calls, self.total, self.max, self.errors, self.no_solution, self.samples = 0, 0, 0, 0, 0, {}
end
return self
end
return P
end)()

local predictProfiler = Profiler.new()
local function getProfilerStats(reset)
local s = predictProfiler.stats()
if reset == true then predictProfiler.reset() end
return s
end

--═════════════════════════════════════════════════════
-- 5) Config
--═════════════════════════════════════════════════════
local TERMINAL_FALL = 150
local DEFAULT_HOP = 42.6
local PROJECTILE_CATALOG = {
arrow = { launchVelocity = 240, gravitationalAcceleration = 35, lifetimeSec = 2.8, predictionLifetimeSec = 2 },
iron_arrow = { launchVelocity = 240, gravitationalAcceleration = 35, lifetimeSec = 2.8, predictionLifetimeSec = 2 },
firework_arrow = { launchVelocity = 300, gravitationalAcceleration = 35, lifetimeSec = 2.8, predictionLifetimeSec = 2 },
golden_arrow = { launchVelocity = 320, gravitationalAcceleration = 35, lifetimeSec = 2, predictionLifetimeSec = 1.1 },
golden_arrow_iron = { launchVelocity = 320, gravitationalAcceleration = 35, lifetimeSec = 2, predictionLifetimeSec = 1.1 },
crossbow_arrow = { launchVelocity = 400, gravitationalAcceleration = 35, lifetimeSec = 2, predictionLifetimeSec = 1.1 },
crossbow_arrow_iron = { launchVelocity = 400, gravitationalAcceleration = 35, lifetimeSec = 2, predictionLifetimeSec = 1.1 },
crossbow_firework_arrow = { launchVelocity = 400, gravitationalAcceleration = 35, lifetimeSec = 2, predictionLifetimeSec = 1.1 },
tactical_crossbow_arrow = { launchVelocity = 500, gravitationalAcceleration = 35, lifetimeSec = 2, predictionLifetimeSec = 1.1 },
tactical_crossbow_arrow_iron = { launchVelocity = 500, gravitationalAcceleration = 35, lifetimeSec = 2, predictionLifetimeSec = 1.1 },
tactical_headhunter_arrow = { launchVelocity = 500, gravitationalAcceleration = 35, lifetimeSec = 2, predictionLifetimeSec = 1.1 },
tactical_headhunter_arrow_iron = { launchVelocity = 500, gravitationalAcceleration = 35, lifetimeSec = 2, predictionLifetimeSec = 1.1 },
tactical_crossbow_firework_arrow = { launchVelocity = 500, gravitationalAcceleration = 35, lifetimeSec = 2, predictionLifetimeSec = 1.1 },
sheriff_crossbow_arrow = { launchVelocity = 500, gravitationalAcceleration = 35, lifetimeSec = 2, predictionLifetimeSec = 1.1 },
telepearl = { launchVelocity = 120, gravitationalAcceleration = 70 },
zipline = { launchVelocity = 140, gravitationalAcceleration = 65, lifetimeSec = 2.8, predictionLifetimeSec = 2 },
fireball = { launchVelocity = 68, gravitationalAcceleration = 0 },
lasso = { launchVelocity = 200, gravitationalAcceleration = 135, lifetimeSec = 2, predictionLifetimeSec = 0.8 },
lightning_strike = { launchVelocity = 120, gravitationalAcceleration = 50 },
electric_orb = { launchVelocity = 20, gravitationalAcceleration = 0, lifetimeSec = 3 },
autoTurretBullet = { launchVelocity = 260, gravitationalAcceleration = 10, lifetimeSec = 1, predictionLifetimeSec = 1 },
rocket_launcher_missile = { launchVelocity = 125, gravitationalAcceleration = 0.1 },
impulse_grenade = { launchVelocity = 60, gravitationalAcceleration = 50 },
water_balloon = { launchVelocity = 60, gravitationalAcceleration = 50 },
}
local META_CROSSBOW = PROJECTILE_CATALOG.crossbow_arrow
local META_TACTICAL = PROJECTILE_CATALOG.tactical_crossbow_arrow
local DEFAULT_PROJ_SPEED = META_CROSSBOW.launchVelocity
local DEFAULT_PROJ_GRAVITY = META_CROSSBOW.gravitationalAcceleration
local DEFAULT_PROJ_LIFETIME = META_CROSSBOW.lifetimeSec
local DEFAULT_PRED_LIFETIME = META_CROSSBOW.predictionLifetimeSec
local MAX_LATENCY = 0.55
local USE_OBSERVED_GRAVITY = true
local USE_AIM_SMOOTHING = true
local MAX_SHOT_ERROR = 0.65
local ENABLE_TRAJECTORY_CHECK = true
local TRAJECTORY_CHECK_STRICT = false
local PING_SOURCE = "player"
local PING_UNIT = "seconds"
local LATENCY_IS_ONE_WAY = false
local CONFIRM_MAX_OBSERVE_DIST = 22
local REPORT_MAX_ERROR_DIST = 25
local CONFIRM_MIN_DELAY = 0.02
local CONFIRM_MAX_LATE = 0.25
local USE_INPUT_LEAD = false
local INPUT_TAU_DEFAULT = 0.12
local INPUT_TAU_MIN = 0.04
local INPUT_TAU_MAX = 0.35
local USE_STATE_ESTIMATOR = true
local STATE_ESTIMATOR_BLEND = 0.35
local USE_MULTI_MODEL = true
local BOX_HALF = Vector3.new(1.5, 3.0, 1.5)

local MotionDrift = setmetatable({}, { __mode = 'k' })
local function updateMotionDrift(root)
if not root then return nil end
local vel = root.AssemblyLinearVelocity
local flat = Vector3.new(vel.X, 0, vel.Z)
local sample = MotionDrift[root]
local now = os.clock()
if not sample then
sample = { velocity = flat, clock = now, accel = 0, speed = flat.Magnitude }
MotionDrift[root] = sample
return sample
end
local step = now - sample.clock
if step >= 0.05 then
local blend = math.min(step * 5, 1)
local dAccel = (flat - sample.velocity).Magnitude / math.max(step, 1e-3)
sample.accel = sample.accel + (dAccel - sample.accel) * blend
sample.speed = sample.speed + (flat.Magnitude - sample.speed) * blend
sample.velocity, sample.clock = flat, now
end
return sample
end

local function hitChanceFromDrift(root, flight)
if not (root and isFinite(flight) and flight > 0) then return 0.5 end
local sample = updateMotionDrift(root)
if not sample then return 0.5 end
local vel = root.AssemblyLinearVelocity
local flatMag = Vector3.new(vel.X, 0, vel.Z).Magnitude
local drift = math.max(sample.speed, flatMag) * math.min(flight, 0.4) * math.clamp(sample.accel / 120, 0, 1)
return 1 / (1 + ((drift / 3) ^ 2))
end

local function applyBowOffset(fromPos, lookAtPos, rel)
if typeof(fromPos) ~= 'Vector3' or typeof(lookAtPos) ~= 'Vector3' then return fromPos end
if type(rel) ~= 'table' then return fromPos end
local rx = tonumber(rel.RelX) or tonumber(rel.relX) or 0
local ry = tonumber(rel.RelY) or tonumber(rel.relY) or 0
local rz = tonumber(rel.RelZ) or tonumber(rel.relZ) or 0
if rx == 0 and ry == 0 and rz == 0 then return fromPos end
return (CFrame.new(fromPos, lookAtPos) * CFrame.new(Vector3.new(-rx, -ry, -rz))).Position
end

local function resolveLaunchMultipliers()
local vMul, gMul, fromOff = 1, 1, nil
if type(LaunchData) == 'table' then
if type(LaunchData.velocityMultiplier) == 'number' and LaunchData.velocityMultiplier > 0 then
vMul = LaunchData.velocityMultiplier
end
if type(LaunchData.gravityMultiplier) == 'number' and LaunchData.gravityMultiplier > 0 then
gMul = LaunchData.gravityMultiplier
end
if typeof(LaunchData.fromPositionOffset) == 'Vector3' then
fromOff = LaunchData.fromPositionOffset
end
end
return vMul, gMul, fromOff
end

local function adaptiveGate(info, latency, weaponId)
local scenario = (info and info.scenario) or "straight"
-- Network age is a physical delay, not a motion-model confidence knob. Juke/climb
-- uncertainty is handled by candidate selection rather than latency deletion.
local lag = adaptiveEC.getLag(latency, weaponId)
local hScale, vScale = adaptiveEC.scales(weaponId)
return math.max(lag, 0.02), hScale, vScale, scenario == "juke"
end

local tauEstimator = Ballistics.newTauEstimator({
defaultTau = INPUT_TAU_DEFAULT,
minTau = INPUT_TAU_MIN,
maxTau = INPUT_TAU_MAX,
alpha = 0.25,
minSamples = 3,
})
local function getTauEstimate() return tauEstimator.get() end

local groundTruthStream = {}
local MAX_GROUND_TRUTH = 5000
local function recordGroundTruth(t, pos, velocity, acceleration, mode)
if not (isFiniteNumber(t) and isFiniteVec(pos)) then return end
local previous = groundTruthStream[#groundTruthStream]
local dt = previous and (t - previous.t) or 0
if not isFiniteVec(velocity) and previous and isFiniteVec(previous.pos) and dt > 1e-4 then
velocity = (pos - previous.pos) / dt
end
if not isFiniteVec(acceleration) and previous and isFiniteVec(velocity)
and isFiniteVec(previous.velocity) and dt > 1e-4 then
acceleration = (velocity - previous.velocity) / dt
end
groundTruthStream[#groundTruthStream + 1] = {
t = t, pos = pos,
velocity = isFiniteVec(velocity) and velocity or nil,
acceleration = isFiniteVec(acceleration) and acceleration or nil,
mode = type(mode) == 'string' and mode or nil,
}
while #groundTruthStream > MAX_GROUND_TRUTH do
table.remove(groundTruthStream, 1)
end
end
local function exportGroundTruth()
local out = {}
for i = 1, #groundTruthStream do
local s = groundTruthStream[i]
out[i] = { t = s.t, pos = s.pos, vel = s.velocity, accel = s.acceleration, mode = s.mode }
end
return out
end
local function clearGroundTruth() groundTruthStream = {} end

--═════════════════════════════════════════════════════
-- 6) GetValues / ConfirmShot (v9.24 FIX: mapRaycast, warn-once, ConfirmShot guards,
-- result.hypotheses = shotMeta, shotOpts groundedClimb)
--═════════════════════════════════════════════════════
local targetTracker = Ballistics.newTracker({
getAirDecay = function() return probeDecayAvg(true) end,
getGroundDecay = function() return probeDecayAvg(false) end,
})
local aimSmoothers = setmetatable({}, { __mode = 'k' })
local function getAimSmoother(key)
local s = aimSmoothers[key]
if not s then
s = Ballistics.newAimSmoother({ alpha = 0.82, deadzone = 0.03 })
aimSmoothers[key] = s
end
return s
end

local playersService = game:GetService('Players')
local latencyFilter = Ballistics.newLatencyFilter({ alpha = 0.2, margin = 0, maxLag = MAX_LATENCY })
local lastLatencySample = -math.huge

local function normalizeLatency(raw)
if type(raw) ~= 'number' or raw ~= raw or raw < 0 then return nil end
if raw == math.huge or raw == -math.huge then return nil end
if PING_UNIT == "ms" then
raw = raw / 1000
elseif PING_UNIT ~= "seconds" then
return nil
end
if not LATENCY_IS_ONE_WAY then raw = raw * 0.5 end
return raw
end

local firstPingLogged = false
local function readRawLatency()
local raw
if PING_SOURCE == "store" then
if store and store.ping and store.ping.total then raw = store.ping.total end
else
local ok, ping = pcall(
playersService.LocalPlayer.GetNetworkPing,
playersService.LocalPlayer)
if ok then raw = ping end
end
if not firstPingLogged and type(raw) == "number" then
firstPingLogged = true
warn(string.format(
"[RepV4] First ping sample: raw=%s → normalized=%s (source=%s unit=%s oneway=%s)",
tostring(raw), tostring(normalizeLatency(raw)),
PING_SOURCE, PING_UNIT, tostring(LATENCY_IS_ONE_WAY)))
end
return normalizeLatency(raw)
end

local function getLatency()
local nowClock = os.clock()
if nowClock - lastLatencySample >= 0.05 then
lastLatencySample = nowClock
local raw = readRawLatency()
if type(raw) == 'number' then latencyFilter.add(raw) end
end
return latencyFilter.get() or 0
end

local function ExpectKnockback(ent, push, delay, lift)
if not (ent and ent.RootPart) then return false end
if type(delay) == 'number' and (delay ~= delay or delay < 0) then delay = 0
elseif type(delay) ~= 'number' then delay = 0 end
return targetTracker.expect(ent.RootPart, push, os.clock() + delay, lift)
end

local function computeGravity(ent)
local pgravity = workspace.Gravity
local balloons = ent.Character:GetAttribute('InflatedBalloons')
if balloons and balloons > 0 then
pgravity = workspace.Gravity * (
1 - (balloons >= 4 and 1.2 or balloons >= 3 and 1 or 0.975))
end
if ent.Character.PrimaryPart
and ent.Character.PrimaryPart.Name == 'rbxassetid://8200754399' then
pgravity = 6
end
if ent.Player and ent.Player:GetAttribute('IsOwlTarget') then
local cs = collectionService
if cs and type(cs.GetTagged) == 'function' then
for _, owl in cs:GetTagged('Owl') do
if owl:GetAttribute('Target') == ent.Player.UserId
and owl:GetAttribute('Status') == 2 then
pgravity = 0
end
end
end
end
return pgravity
end

local function hasFloorBelow(root, hipHeight)
if not (root and typeof(root.Position) == 'Vector3') then return false end
local hh = (type(hipHeight) == 'number' and hipHeight > 0) and hipHeight or 3
local origin = root.Position + Vector3.new(0, 0.1, 0)
local dir = Vector3.new(0, -(hh + 2.5), 0)
local ok, hit = pcall(function()
local params = RaycastParams.new()
params.FilterType = Enum.RaycastFilterType.Exclude
local ignore = {}
if root.Parent then ignore[1] = root.Parent end
params.FilterDescendantsInstances = ignore
return workspace:Raycast(origin, dir, params)
end)
return ok and hit ~= nil
end

local function isAirborne(ent)
local hum = ent.Humanoid
local root = ent.RootPart
if not root then return false end
if hum and hum.FloorMaterial ~= Enum.Material.Air then
return false
end
local hip = hum and hum.HipHeight or 2
if hasFloorBelow(root, hip) then
return false
end
local vy = root.AssemblyLinearVelocity.Y
if math.abs(vy) > 2.0 then return true end
return (hum and hum.FloorMaterial == Enum.Material.Air) or false
end

local function observe(ent, pgravity, airborne)
local root, hum = ent.RootPart, ent.Humanoid
local fused, status, info = targetTracker.update(
root, root.Position, root.AssemblyLinearVelocity, os.clock(), {
airborne = airborne,
gravity = pgravity,
terminalFall = TERMINAL_FALL,
damageTime = ent.Character:GetAttribute('LastDamageTakenTime'),
platformStand = hum and hum.PlatformStand or false,
})
return fused, info or {}, status
end

local function WarmTargets(entities)
for _, ent in entities do
if ent.Character and ent.RootPart then
local ok = pcall(function()
observe(ent, computeGravity(ent), isAirborne(ent))
end)
if not ok then targetTracker.forget(ent.RootPart) end
end
end
end

local heartbeatConn = nil
if type(provideTargetEntities) == 'function' then
local runService = game:GetService('RunService')
heartbeatConn = runService.Heartbeat:Connect(function(dt)
adaptiveEC.noteFps(dt)
local ok, list = pcall(provideTargetEntities)
if ok and type(list) == 'table' then
WarmTargets(list)
end
end)
end

local pendingPredictions = {}
local nextPredictionId = 0
local PENDING_TTL = 3.0
local lastHypotheses = nil
local disposed = false

-- v9.24 FIX: disposed guard + late-call guard
local function ConfirmShot(predictionId, opts)
if type(predictionId) ~= 'number' then return false end
if disposed then return false end
local data = pendingPredictions[predictionId]
if not data then return false end
pendingPredictions[predictionId] = nil
opts = type(opts) == 'table' and opts or {}

local elapsed = os.clock() - data.ts
if elapsed < CONFIRM_MIN_DELAY then
warn(string.format(
"[RepV4] ConfirmShot too fast (%.3fs after GetValues) - shot may not have fired. Ignoring.",
elapsed))
return false
end
-- v9.24 FIX: reject stale confirm (elapsed beyond flight+latency+0.25s)
if elapsed > data.flight + data.latency + CONFIRM_MAX_LATE then
warn(string.format(
"[RepV4] ConfirmShot too late (elapsed=%.3fs, flight+latency=%.3fs). Ignoring.",
elapsed, data.flight + data.latency))
return false
end

if not (task and task.delay) then return false end
local remainingDelay = data.flight + data.latency - elapsed
local schedDelay = math.max(remainingDelay, CONFIRM_MIN_DELAY)
local dueClock = os.clock() + schedDelay
task.delay(schedDelay, function()
-- v9.24 FIX: disposed guard inside callback
if disposed then return end
if not (data.aimPart and data.aimPart.Parent) then return end
local late = math.clamp(os.clock() - dueClock, 0, 0.06)
local observed = data.aimPart.Position - (data.targetVel or ZERO) * late
local positionError = (observed - data.impact).Magnitude
if positionError > CONFIRM_MAX_OBSERVE_DIST then return end
adaptiveEC.reportOutcome(
data.impact, observed, data.flight, data.scenario, os.clock(), {
shotDir = data.shotDir,
targetVelDir = data.targetVelDir,
targetVelocity = data.targetVel,
weaponId = data.weaponId,
realHit = opts.realHit,
})
end)
return true
end

local ttlTask = nil
if task and task.spawn and task.wait then
ttlTask = task.spawn(function()
while not disposed do
task.wait(1)
local now = os.clock()
for id, data in pairs(pendingPredictions) do
if now - data.ts > PENDING_TTL then pendingPredictions[id] = nil end
end
end
end)
end

-- v9.24 FIX: preserve MapCheck Include filter; merge ignoreList only into Exclude
local function mapRaycast(from, direction, ignoreList)
local hasIgnore = ignoreList and #ignoreList > 0
if not MapCheck then
if not hasIgnore then return workspace:Raycast(from, direction) end
local params = RaycastParams.new()
params.FilterType = Enum.RaycastFilterType.Exclude
params.FilterDescendantsInstances = ignoreList
return workspace:Raycast(from, direction, params)
end
if not hasIgnore then
return workspace:Raycast(from, direction, MapCheck)
end
local params = RaycastParams.new()
params.FilterType = MapCheck.FilterType
params.IgnoreWater = MapCheck.IgnoreWater
params.CollisionGroup = MapCheck.CollisionGroup
local combined = {}
if MapCheck.FilterDescendantsInstances then
for i = 1, #MapCheck.FilterDescendantsInstances do
combined[#combined + 1] = MapCheck.FilterDescendantsInstances[i]
end
end
if MapCheck.FilterType == Enum.RaycastFilterType.Exclude then
for i = 1, #ignoreList do
combined[#combined + 1] = ignoreList[i]
end
end
params.FilterDescendantsInstances = combined
return workspace:Raycast(from, direction, params)
end

local function resolveProjectileMeta(name)
name = tostring(name or "")
if name == "" then return nil end
local exact = PROJECTILE_CATALOG[name]
if exact then return exact end
local lower = string.lower(name)
local best, bestLen = nil, 0
for key, meta in pairs(PROJECTILE_CATALOG) do
if lower:find(key, 1, true) or key:find(lower, 1, true) then
local n = #key
if n > bestLen then best, bestLen = meta, n end
end
end
return best
end

local function flightCapFromMeta(meta)
local cap = DEFAULT_MAX_FLIGHT
if type(meta) ~= "table" then return cap end
if type(meta.predictionLifetimeSec) == "number" and meta.predictionLifetimeSec > 0 then
cap = math.min(cap, meta.predictionLifetimeSec)
end
if type(meta.lifetimeSec) == "number" and meta.lifetimeSec > 0 then
cap = math.min(cap, meta.lifetimeSec)
end
return cap
end

local function readScale(bind, default)
default = (type(default) == 'number' and default) or 1
if bind == nil then return default end
local t = typeof(bind)
if t == 'number' and isFinite(bind) and bind > 0 then return math.clamp(bind, 0.1, 5) end
if t == 'Instance' or t == 'NumberValue' then
local ok, v = pcall(function() return bind.Value end)
if ok and isFinite(v) and v > 0 then return math.clamp(v, 0.1, 5) end
return default
end
if type(bind) == 'table' and isFinite(bind.Value) and bind.Value > 0 then
return math.clamp(bind.Value, 0.1, 5)
end
return default
end

-- v9.24 FIX: warn-once flags
local warnedSpeed = false
local warnedGrav = false

local function GetValues(ent)
if disposed then return nil end
if not ent.Character or not ent.RootPart then return nil end

local weaponId = tostring(projectile or "_default")
local t0 = os.clock()
local okRun, result = pcall(function()
local meta = resolveProjectileMeta(projectile)
local baseSpeed = (type(Speed) == 'number' and Speed > 0) and Speed or nil
local baseGrav = (type(Gravity) == 'number') and Gravity or nil
if not baseSpeed then
if meta and type(meta.launchVelocity) == 'number' then
baseSpeed = meta.launchVelocity
if not warnedSpeed then
warnedSpeed = true
warn(string.format('[RepV4] Speed auto-bound from meta: %.0f (%s)', baseSpeed, tostring(projectile)))
end
else
if not warnedSpeed then
warnedSpeed = true
warn('[RepV4] Speed unbound — set to meta.launchVelocity (crossbow=400, tactical=500)')
end
return nil
end
end
if not baseGrav then
if meta and type(meta.gravitationalAcceleration) == 'number' then
baseGrav = meta.gravitationalAcceleration
if not warnedGrav then
warnedGrav = true
warn(string.format('[RepV4] Gravity auto-bound from meta: %.0f (projectile, not workspace)', baseGrav))
end
else
if not warnedGrav then
warnedGrav = true
warn('[RepV4] Gravity unbound — set to projectile gravitationalAcceleration (crossbow=35, NOT workspace.Gravity)')
end
return nil
end
end
if baseGrav > 80 then
warn(string.format('[RepV4] Gravity=%.1f looks like character gravity — crossbow arrow uses 35', baseGrav))
end
local life = (isFinite(Lifetime) and Lifetime > 0) and Lifetime or nil
if not life and meta and type(meta.lifetimeSec) == 'number' then
life = meta.lifetimeSec
end
local vMul, gMul, fromOff = resolveLaunchMultipliers()
local speed = baseSpeed * vMul
local gravity = baseGrav * gMul
if not (isFinite(speed) and speed > 0 and isFinite(gravity) and gravity >= 0) then return nil end
if not OffsetPosition or typeof(OffsetPosition) ~= 'Vector3' then
warn('[RepV4] OffsetPosition unbound — set to muzzle / camera origin')
return nil
end
local origin = OffsetPosition
if fromOff then
origin = origin + fromOff
end
local bowRel = nil
if type(BowConstants) == 'table' then bowRel = BowConstants
elseif type(BowConstantsTable) == 'table' then bowRel = BowConstantsTable
end
local pgravity = computeGravity(ent)
local aimPart = nil
local partName = type(PartName) == 'string' and PartName or nil
local wantHead = partName and (string.lower(partName) == 'head')
if wantHead and type(targetPart) == 'function' then
aimPart = targetPart(ent, PartName)
end
if not aimPart and ent.RootPart then
aimPart = ent.RootPart
end
if not aimPart and ent.Character then
aimPart = ent.Character:FindFirstChild('HumanoidRootPart')
or ent.Character:FindFirstChild('UpperTorso')
or ent.Character:FindFirstChild('Torso')
end
if not aimPart and type(targetPart) == 'function' then
aimPart = targetPart(ent, PartName or 'HumanoidRootPart')
end
if not aimPart and ent.Character then
aimPart = ent.Character:FindFirstChild('Head')
end
if not aimPart then return nil end

local baseOrigin = origin
if bowRel then
origin = applyBowOffset(origin, aimPart.Position, bowRel)
end

local root, hum = ent.RootPart, ent.Humanoid
local still = projectile == 'telepearl'
local airborne = not still and isAirborne(ent)
local scenarioIsAir = airborne

local vel = Vector3.zero
local info
local hAccel
if not still then
updateMotionDrift(root)
local fused, state, status = observe(ent, pgravity, airborne)
vel = fused or aimPart.AssemblyLinearVelocity
info = state

if USE_AIM_SMOOTHING and (status == 'fresh' or status == 'teleport') then
getAimSmoother(root).reset()
end
if info and not info.knockback and (info.fitConfidence or 0) >= 0.18 then
hAccel = info.horizontalAccel
end
if airborne and info then
info.scenario = info.scenario or "air"
if info.scenario == "straight" or info.scenario == "still" then
info.scenario = "air"
end
scenarioIsAir = true
end

if USE_STATE_ESTIMATOR and info and info.stateVel
and not info.knockback and STATE_ESTIMATOR_BLEND > 0 then
-- During a turn, the smoothed state estimate trails the measured reversal.
-- Prefer the fresh fused velocity until the new direction stabilizes.
local blend = STATE_ESTIMATOR_BLEND
if (info.jukeScore or 0) >= 0.55 then
blend = math.min(blend, 0.08)
end
vel = Vector3.new(
vel.X * (1 - blend) + info.stateVel.X * blend,
vel.Y,
vel.Z * (1 - blend) + info.stateVel.Z * blend)
end

local climbRate = (info and isFinite(info.climbRate) and info.climbRate) or 0
local climbing = climbRate >= 3 or (info and info.scenario == "climb")
if climbing then
if vel.Y > 8 then
airborne = true
scenarioIsAir = true
if info then info.scenario = "climb" end
elseif vel.Y < -3 then
-- v9.24 FIX: falling during climb → keep airborne, don't force upward
if info then info.scenario = "climb" end
else
local vyClimb = math.max(vel.Y, climbRate)
vyClimb = math.clamp(vyClimb * 1.05, 3, 28)
vel = Vector3.new(vel.X, vyClimb, vel.Z)
if info then
info.scenario = "climb"
info.hop = nil
info.climbRate = vyClimb
end
scenarioIsAir = false
end
elseif not airborne then
vel = Vector3.new(vel.X, 0, vel.Z)
if info then
info.hop = nil
if info.scenario == "air" then info.scenario = "straight" end
end
end
end

local targetGravity = pgravity
if USE_OBSERVED_GRAVITY and info and info.gravityConfident and info.observedGravity then
local obs = info.observedGravity
local wg = workspace.Gravity
if obs > 0 and obs < wg * 2 then
targetGravity = math.clamp(obs, wg * 0.3, wg * 1.5)
end
end

local hop
if info and info.hop then
hop = {
velocity = math.clamp(info.hop.velocity, DEFAULT_HOP * 0.6, DEFAULT_HOP * 1.6),
period = info.hop.period,
since = info.hop.since,
base = info.hop.baseY + (aimPart.Position.Y - root.Position.Y),
}
end

local rawLatency = getLatency()
local gateLag, gateH, gateV = adaptiveGate(info, rawLatency, weaponId)
local finalLatency = still and 0 or gateLag
local weaponLower = string.lower(weaponId)
local linearProfile = weaponLower:find("crossbow", 1, true) ~= nil
or weaponLower:find("headhunter", 1, true) ~= nil
or weaponLower:find("tactical", 1, true) ~= nil
or speed >= 360
local predictionProfile = linearProfile and "linear" or "arc"

-- Aero-style intent candidate, kept as a candidate rather than overwriting measured velocity.
local intentVelocity = nil
if not airborne and info and info.scenario == "straight" and (info.jukeScore or 0) < 0.35 and not info.knockback then
local hum = ent.Humanoid
if hum and isFinite(hum.WalkSpeed) and hum.WalkSpeed > 1 and hum.WalkSpeed < 60 and isVec(hum.MoveDirection) then
local flat = Vector3.new(vel.X, 0, vel.Z)
local direction = Vector3.new(hum.MoveDirection.X, 0, hum.MoveDirection.Z)
if flat.Magnitude < 45 then
local pressing = direction.Magnitude > 0.1
if not pressing or direction.Unit:Dot(flat.Magnitude > 0.1 and flat.Unit or direction.Unit) > 0.2 then
local want = pressing and direction.Unit * hum.WalkSpeed or Vector3.zero
local mixed = flat * 0.7 + want * 0.3
intentVelocity = Vector3.new(mixed.X, vel.Y, mixed.Z)
end
end
end
end

-- v9.24 FIX: only pass climbRate when grounded climb (not mid-jump, not falling)
local climbRateOpt = (info and info.climbRate) or 0
local groundedClimb = (climbRateOpt >= 3) and not airborne
local shotOpts = {
targetGravity = targetGravity,
airborne = airborne and not groundedClimb,
climbRate = groundedClimb and climbRateOpt or nil,
_now = os.clock(),
_rawLag = still and 0 or rawLatency,
jump = (not still and airborne and ent.Jumping and not groundedClimb) and DEFAULT_HOP or nil,
hipHeight = ent.HipHeight,
rootPosition = root.Position,
raycast = mapRaycast,
horizontalScale = readScale(Horizontal, 1) * gateH,
verticalScale = readScale(Vertical, 1) * gateV,
maxTime = (function()
local cap = flightCapFromMeta(meta)
if isFinite(life) and life > 0 then
cap = math.min(cap, life)
end
return cap
end)(),
latency = finalLatency,
terminalFall = TERMINAL_FALL,
voidY = workspace.FallenPartsDestroyHeight,
knockback = info and info.knockback or nil,
expectedKnockback = info and info.expectedKnockback or nil,
hop = hop,
horizontalAccel = hAccel,
horizontalAccelDecay = (info and info.scenario == "juke") and 3.2 or 2.4,
maxHorizontalAccel = MAX_HORIZONTAL_ACCEL,
inputLead = nil,
predictionProfile = predictionProfile,
maxLeadDeviation = linearProfile and 0.95 or 1.8,
allowSpeculativeJuke = false,
}

-- Systematic model error is fed back as a bounded world-space offset, then the
-- full nonlinear solver is re-run. This preserves projectile launch speed.
local solveTarget = aimPart.Position
local feedbackEstimate = (aimPart.Position - origin).Magnitude / math.max(speed, 1)
if not (info and (info.scenario == "juke" or info.scenario == "knockback" or info.scenario == "climb" or (info.jukeScore or 0) >= 0.55)) then
-- World-space residual vectors are target-direction dependent and can poison a
-- new target. Keep them in statistics only; per-model losses drive adaptation.
end

local classInfo = nil
if info then
classInfo = {}
for k, v in pairs(info) do classInfo[k] = v end
classInfo.intentVelocity = intentVelocity
end
local function solveAt(solveOrigin, options)
local useMulti = USE_MULTI_MODEL and classInfo ~= nil and not options.highArc
if useMulti then
return Ballistics.predictShotMulti(
solveOrigin, speed, gravity, solveTarget, vel, options, classInfo)
end
return Ballistics.predictShot(
solveOrigin, speed, gravity, solveTarget, vel, options)
end

local aim, travel, impact, shotMeta
local currentOrigin = origin
local lastSolvedOrigin = origin
local originIterations = 0
local originDelta = 0
for pass = 1, 5 do
local a, t, iPos, m = solveAt(currentOrigin, shotOpts)
if not a then
if pass == 1 then return nil end
currentOrigin = lastSolvedOrigin
break
end
aim, travel, impact, shotMeta = a, t, iPos, m
lastSolvedOrigin = currentOrigin
originIterations = pass
if not bowRel then
currentOrigin = lastSolvedOrigin
break
end
local nextOrigin = applyBowOffset(baseOrigin, aim, bowRel)
originDelta = (nextOrigin - currentOrigin).Magnitude
currentOrigin = nextOrigin
if originDelta < 0.001 then break end
end
-- Make sure the returned solution belongs to the exact origin it advertises.
if (lastSolvedOrigin - currentOrigin).Magnitude > 0.0005 then
local a, t, iPos, m = solveAt(currentOrigin, shotOpts)
if a then
aim, travel, impact, shotMeta = a, t, iPos, m
lastSolvedOrigin = currentOrigin
else
currentOrigin = lastSolvedOrigin
end
end
local finalOriginDelta = (currentOrigin - lastSolvedOrigin).Magnitude
origin = lastSolvedOrigin
if shotMeta then
shotMeta.originIterations = originIterations
shotMeta.originConvergenceStud = finalOriginDelta
end

-- Optional high-arc reroute only when the direct arc actually hits map geometry.
local trajectoryRerouted = false
if ENABLE_TRAJECTORY_CHECK and travel and type(mapRaycast) == "function" and not shotOpts.highArc then
local ignoreList = { ent.Character }
local localChar = playersService.LocalPlayer and playersService.LocalPlayer.Character
if localChar then ignoreList[#ignoreList + 1] = localChar end
local function arcClear(testAim, testTravel)
local direction = testAim - origin
if direction.Magnitude <= 0.001 then return false end
local yaw, pitch = anglesFrom(direction)
local ok, clear = pcall(Ballistics.isTrajectoryClear,
origin, yaw, pitch, speed, gravity,
function(fromPos, delta) return mapRaycast(fromPos, delta, ignoreList) end,
nil, testTravel, 18)
return ok and clear == true
end
if arcClear(aim, travel) == false then
local highOpts = {}
for k, v in pairs(shotOpts) do highOpts[k] = v end
highOpts.highArc = true
local ha, ht, hi, hm = Ballistics.predictShot(origin, speed, gravity, solveTarget, vel, highOpts)
if ha and ht and hi and arcClear(ha, ht) then
aim, travel, impact, shotMeta = ha, ht, hi, hm
trajectoryRerouted = true
end
end
end

local driftChance = hitChanceFromDrift(root, travel)

if USE_AIM_SMOOTHING and not still then
local smoother = getAimSmoother(root)
local candidate = smoother.peek(aim)
local smoothErr = Ballistics.shotError(
origin, candidate, speed, gravity, travel, impact)
if smoothErr and smoothErr <= MAX_SHOT_ERROR * 0.45 then
smoother.apply(candidate)
aim = candidate
else
smoother.apply(aim)
end
end

local err = Ballistics.shotError(origin, aim, speed, gravity, travel, impact)
local errCap = MAX_SHOT_ERROR
-- multi-model residual can be larger at range; don't reject solvable shots
if shotMeta and shotMeta.multiModel then
errCap = math.max(errCap, 1.35)
if info and (info.fitConfidence or 0) >= 0.45 then
errCap = math.max(errCap, 1.55)
end
end
if scenarioIsAir then
errCap = math.max(errCap, 1.45)
end
if info and (info.scenario == "climb" or (info.climbRate or 0) >= 3) then
errCap = math.max(errCap, 2.6)
end
-- long flight: geometric residual grows
if isFinite(travel) and travel > 0.35 then
errCap = math.max(errCap, 1.2 + math.min(travel, 1.2) * 0.9)
end
if not err or err > errCap then return nil end
if shotMeta then
shotMeta.trajectoryRerouted = trajectoryRerouted
end

local dir = aim - origin
if dir.Magnitude <= 0.001 then return nil end
local initialVel = dir.Unit * speed

local conf = 0
if info then
conf = info.fitConfidence or 0
if info.jukeScore and info.jukeScore >= 0.55 then
conf = conf * 0.55
end
end
conf = math.clamp(
conf * (1 - math.min(err / math.max(MAX_SHOT_ERROR, 1e-3), 1) * 0.35),
0, 1)
if type(driftChance) == 'number' then
conf = math.clamp(conf * (0.55 + 0.45 * driftChance), 0, 1)
end

local stats = adaptiveEC.getStats(weaponId)
local expectedErr = stats.p95Miss
if not expectedErr or expectedErr <= 0 then
expectedErr = math.max(err * 3, 0.5)
end

if targetTracker.recordModels then
targetTracker.recordModels(root, shotMeta, finalLatency, root.Position - aimPart.Position)
end

return {
initialVelocity = initialVel,
predictionProfile = predictionProfile,
positionFrom = origin,
deltaT = life or Lifetime,
gravitationalAcceleration = gravity,
flightTime = travel,
latency = finalLatency,
impact = impact,
solver = shotMeta,
shotError = err,
solverError = err,
fitConfidence = conf,
predictionConfidence = conf,
hitChance = driftChance,
motionDriftChance = driftChance,
expectedErrorStud = expectedErr,
scenario = info and info.scenario or nil,
jukeScore = info and info.jukeScore or 0,
jukeAge = info and info.jukeAge or nil,
aimPart = aimPart,
targetVelDir = (vel.Magnitude > 0.1) and vel.Unit or nil,
targetVelocity = vel,
weaponId = weaponId,
inputLeadApplied = false,
-- v9.24 FIX: was meta (undefined) → always nil. Should be shotMeta.
hypotheses = shotMeta and shotMeta.hypotheses or nil,
}
end)

local dt = os.clock() - t0
predictProfiler.record(dt, not okRun, okRun and result == nil)

if not okRun or result == nil then return nil end

nextPredictionId = nextPredictionId + 1
local predictionId = nextPredictionId
result.predictionId = predictionId

pendingPredictions[predictionId] = {
impact = result.impact,
flight = result.flightTime,
latency = result.latency or 0,
scenario = result.scenario or "?",
shotDir = result.initialVelocity.Unit,
targetVelDir = result.targetVelDir,
targetVel = isVec(result.targetVelocity) and result.targetVelocity or ZERO,
weaponId = result.weaponId or "_default",
aimPart = result.aimPart,
solverError = result.solverError,
ts = os.clock(),
}

return result
end

local function getLastHypotheses() return lastHypotheses end

local function classifyMovement(ent)
if not (ent and ent.RootPart) then return nil end
local _, info = observe(ent, computeGravity(ent), isAirborne(ent))
return info
end

--═════════════════════════════════════════════════════
-- 7) selfTest / benchmarks (verbatim from v9.21)
--═════════════════════════════════════════════════════
local function selfTest()
local results = {}
local origin = Vector3.new(0, 5, 0)
local speed, grav = DEFAULT_PROJ_SPEED, DEFAULT_PROJ_GRAVITY

do
local tPos = Vector3.new(0, 2, -10)
local tVel = Vector3.new(14, 0, 0)
local yaw, pitch, t = Ballistics.solve(origin, tPos, tVel, speed, grav, {})
if yaw and pitch and t then
local impactAt = tPos + tVel * t
local yr, pr = math.rad(yaw), math.rad(pitch)
local cp = math.cos(pr)
local launch = Vector3.new(-math.sin(yr) * cp, math.sin(pr), -math.cos(yr) * cp) * speed
local actual = Ballistics.projectilePosition(origin, launch, grav, t)
if actual then
results.straightError = (actual - impactAt).Magnitude
results.straightTime = t
end
else
results.straightError = -1
end
end

do
local p = Ballistics.predictPosWithDampedAcceleration(
Vector3.new(10, 0, 0), Vector3.new(20, 0, 0), 2.4, 0.2)
local constant = Vector3.new(10, 0, 0) * 0.2 + Vector3.new(20, 0, 0) * 0.5 * 0.2 * 0.2
results.dampedAccelFinite = p ~= nil and isFiniteVec(p)
results.dampedAccelBounded = p ~= nil and p.Magnitude < constant.Magnitude
end

do
local est = Ballistics.newStateEstimator({ alpha = 0.5, beta = 0.3, gamma = 0.05 })
local vel = Vector3.new(14, 0, 0)
local pos = Vector3.new(0, 5, 0)
local t = 0
for i = 1, 20 do
t = t + 0.05
pos = pos + vel * 0.05
est.update(pos, t)
end
local _, finalVel = est.update(pos + vel * 0.05, t + 0.05)
results.stateVelX = finalVel and finalVel.X
results.stateVelExpected = 14
end

do
local o = Vector3.new(0, 5, 0)
local p, v = Vector3.new(80, 18, -95), Vector3.new(18, 3, -11)
local aim, t, impact = Ballistics.predictShot(o, 240, 35, p, v, {
horizontalAccel = Vector3.new(12, 0, -8), horizontalAccelDecay = 2.7, latency = 0.04,
})
local errorStud = aim and t and impact and Ballistics.shotError(o, aim, 240, 35, t, impact) or -1
results.numericError = errorStud
results.numericConverged = errorStud >= 0 and errorStud < 1e-3
end

results.version = "9.28"
results.multiModel = USE_MULTI_MODEL
return results
end

local function benchmarkTrajectory(samples, opts)
if type(samples) ~= 'table' or #samples < 2 then
return { error = "need at least 2 samples" }
end
opts = type(opts) == 'table' and opts or {}
local horizons = opts.horizons or { 0.05, 0.1, 0.2, 0.3 }
local decay = isFiniteNumber(opts.accelDecay) and opts.accelDecay > 0 and opts.accelDecay or 2.4
local buckets = {}
for _, h in ipairs(horizons) do
buckets[h] = { base = {}, damped = {}, n = 0, actualHorizon = 0 }
end
for i = 1, #samples - 1 do
local s = samples[i]
if isFiniteNumber(s.t) and isFiniteVec(s.pos) and isFiniteVec(s.vel) then
for _, h in ipairs(horizons) do
local target, bestDelta
local wanted = s.t + h
for j = i + 1, #samples do
local candidate = samples[j]
if isFiniteNumber(candidate.t) and isFiniteVec(candidate.pos) then
local delta = math.abs(candidate.t - wanted)
if not bestDelta or delta < bestDelta then
bestDelta, target = delta, candidate
end
if candidate.t > wanted and bestDelta and delta > bestDelta then break end
end
end
if target then
local dt = target.t - s.t
local tolerance = math.max(0.025, h * 0.25)
if dt > 0.001 and math.abs(dt - h) <= tolerance then
local pBase = s.pos + s.vel * dt
local pDamped = pBase
if isFiniteVec(s.accel) then
local disp = Ballistics.predictPosWithDampedAcceleration(
s.vel, s.accel, decay, dt)
if disp then pDamped = s.pos + disp end
end
local b = buckets[h]
b.n = b.n + 1
b.actualHorizon = b.actualHorizon + dt
b.base[#b.base + 1] = (pBase - target.pos).Magnitude
b.damped[#b.damped + 1] = (pDamped - target.pos).Magnitude
end
end
end
end
end
local out = {}
for _, h in ipairs(horizons) do
local b = buckets[h]
if b.n > 0 then
local function summarize(arr)
table.sort(arr)
local sum = 0
for i = 1, #arr do sum = sum + arr[i] end
local p95 = arr[math.max(1, math.ceil(#arr * 0.95))] or arr[#arr]
return { mean = sum / #arr, p95 = p95 }
end
local baseStats = summarize(b.base)
local dampedStats = summarize(b.damped)
out[h] = {
n = b.n,
meanActualHorizon = b.actualHorizon / b.n,
baseline = baseStats,
dampedAcceleration = dampedStats,
improvement = baseStats.mean > 0 and (baseStats.mean - dampedStats.mean) / baseStats.mean or 0,
delta = baseStats.mean - dampedStats.mean,
}
else
out[h] = {
n = 0,
meanActualHorizon = 0,
baseline = { mean = -1, p95 = -1 },
dampedAcceleration = { mean = -1, p95 = -1 },
improvement = 0,
delta = 0,
}
end
end
return out
end

local function benchmarkBoxHit(samples, opts)
opts = type(opts) == 'table' and opts or {}
local lag = isFinite(opts.lag) and opts.lag or 0.15
local speed = isFinite(opts.speed) and opts.speed or DEFAULT_PROJ_SPEED
local grav = isFinite(opts.gravity) and opts.gravity or DEFAULT_PROJ_GRAVITY
local origin = opts.origin or Vector3.new(-10, 5, 0)
local half = opts.half or BOX_HALF
local nFire = opts.shots or 100
local useMulti = opts.useMulti ~= false
if type(samples) ~= 'table' or #samples < 10 then
return { error = "need samples" }
end
local t0, t1 = samples[1].t, samples[#samples].t
local function sampleAt(t)
if t < t0 or t > t1 then return nil, nil, nil end
for j = 2, #samples do
local a, b = samples[j - 1], samples[j]
if b.t >= t then
local span = b.t - a.t
if span <= 1e-6 then return b.pos, b.vel or ZERO, b.mode end
local f = math.clamp((t - a.t) / span, 0, 1)
local pos = a.pos:Lerp(b.pos, f)
local vel = (a.vel and b.vel) and a.vel:Lerp(b.vel, f) or (b.vel or a.vel or ZERO)
return pos, vel, a.mode or b.mode
end
end
return samples[#samples].pos, samples[#samples].vel or ZERO, samples[#samples].mode
end
local function classifyWindow(obsT)
local win = {}
for j = 1, #samples do
local s = samples[j]
if s.t >= obsT - 0.28 and s.t <= obsT + 1e-6 then
win[#win + 1] = { t = s.t, p = s.pos, v = s.vel or ZERO }
end
end
return classifyFromSamples(win, obsT)
end
local buckets = { _all = { hits = 0, attempted = 0, valid = 0, errs = {} } }
local function getBucket(mode)
mode = mode or "unknown"
local b = buckets[mode]
if not b then
b = { hits = 0, attempted = 0, valid = 0, errs = {} }
buckets[mode] = b
end
return b
end
for i = 1, nFire do
local ft = t0 + 0.3 + (t1 - t0 - 0.7) * (i - 1) / math.max(nFire - 1, 1)
local obsT = ft - lag
local opos, ovel, mode = sampleAt(obsT)
local bAll = buckets._all
local bMode = getBucket(mode)
bAll.attempted = bAll.attempted + 1
bMode.attempted = bMode.attempted + 1
if opos then
local classInfo = classifyWindow(obsT)
local shotOpts = {
latency = lag,
airborne = math.abs((ovel and ovel.Y) or 0) > 2,
terminalFall = TERMINAL_FALL,
horizontalAccel = classInfo and classInfo.accel or nil,
horizontalAccelDecay = (classInfo and classInfo.scenario == "juke") and 3.2 or 2.4,
maxTime = DEFAULT_PRED_LIFETIME or 1.1,
}
local aim, travel, impact, meta
if useMulti then
aim, travel, impact, meta = Ballistics.predictShotMulti(
origin, speed, grav, opos, ovel or ZERO, shotOpts, classInfo)
else
aim, travel, impact, meta = Ballistics.predictShot(
origin, speed, grav, opos, ovel or ZERO, shotOpts)
end
if impact and travel then
local truePos = sampleAt(ft + travel)
if truePos then
bAll.valid = bAll.valid + 1
bMode.valid = bMode.valid + 1
local d = impact - truePos
local err = d.Magnitude
bAll.errs[#bAll.errs + 1] = err
bMode.errs[#bMode.errs + 1] = err
if math.abs(d.X) <= half.X and math.abs(d.Y) <= half.Y and math.abs(d.Z) <= half.Z then
bAll.hits = bAll.hits + 1
bMode.hits = bMode.hits + 1
end
end
end
end
end
local function summarize(b)
table.sort(b.errs)
local mean = 0
for i = 1, #b.errs do mean = mean + b.errs[i] end
if #b.errs > 0 then mean = mean / #b.errs end
return {
hitRate = b.attempted > 0 and (100 * b.hits / b.attempted) or 0,
validHitRate = b.valid > 0 and (100 * b.hits / b.valid) or 0,
meanError = mean,
p50 = b.errs[math.max(1, math.floor(#b.errs * 0.5))] or -1,
p95 = b.errs[math.max(1, math.ceil(#b.errs * 0.95))] or -1,
n = b.attempted,
attempted = b.attempted,
valid = b.valid,
invalid = b.attempted - b.valid,
hits = b.hits,
}
end
local out = { all = summarize(buckets._all), byMode = {}, useMulti = useMulti }
for k, b in pairs(buckets) do
if k ~= "_all" then out.byMode[k] = summarize(b) end
end
return out
end

--═════════════════════════════════════════════════════
-- 8) release + public API (v9.24 FIX: local forward declare)
--═════════════════════════════════════════════════════
local RepV4_Ballistics -- v9.24 FIX: forward local (was: implicit global)

local function release()
if disposed then return end
disposed = true
if heartbeatConn then
pcall(function() heartbeatConn:Disconnect() end)
heartbeatConn = nil
end
pendingPredictions = {}
if ttlTask and task and task.cancel then
pcall(task.cancel, ttlTask)
end
ttlTask = nil
if shared and shared.RepV4_Ballistics == RepV4_Ballistics then
shared.RepV4_Ballistics = nil
end
end

RepV4_Ballistics = {
Ballistics = Ballistics,
GetValues = GetValues,
ConfirmShot = ConfirmShot,
ExpectKnockback = ExpectKnockback,
reportPredictionOutcome = reportPredictionOutcome,
getCorrectionStats = getCorrectionStats,
getProfilerStats = getProfilerStats,
WarmTargets = WarmTargets,
selfTest = selfTest,
benchmarkTrajectory = benchmarkTrajectory,
benchmarkBoxHit = benchmarkBoxHit,
recordGroundTruth = recordGroundTruth,
exportGroundTruth = exportGroundTruth,
clearGroundTruth = clearGroundTruth,
getTauEstimate = getTauEstimate,
classifyMovement = classifyMovement,
getLastHypotheses = getLastHypotheses,
hitChanceFromDrift = hitChanceFromDrift,
applyBowOffset = applyBowOffset,
release = release,
version = "9.28",
config = {
USE_MULTI_MODEL = USE_MULTI_MODEL,
PREDICTION_PROFILES = { "arc", "linear" },
ALLOW_SPECULATIVE_JUKE_DEFAULT = false,
USE_STATE_ESTIMATOR = USE_STATE_ESTIMATOR,
STATE_ESTIMATOR_BLEND = STATE_ESTIMATOR_BLEND,
USE_INPUT_LEAD = USE_INPUT_LEAD,
BOX_HALF = BOX_HALF,
MAX_SHOT_ERROR = MAX_SHOT_ERROR,
DEFAULT_PROJ_SPEED = DEFAULT_PROJ_SPEED,
DEFAULT_PROJ_GRAVITY = DEFAULT_PROJ_GRAVITY,
META_CROSSBOW = META_CROSSBOW,
META_TACTICAL = META_TACTICAL,
PROJECTILE_CATALOG = PROJECTILE_CATALOG,
DEFAULT_PRED_LIFETIME = DEFAULT_PRED_LIFETIME,
PING_SOURCE = PING_SOURCE,
PING_UNIT = PING_UNIT,
LATENCY_IS_ONE_WAY = LATENCY_IS_ONE_WAY,
AUTO_CALIBRATE_LAG = AUTO_CALIBRATE_LAG,
AUTO_CALIBRATE_SCALE = false,
CONFIRM_MAX_LATE = CONFIRM_MAX_LATE,
},
}

if shared then
shared.RepV4_Ballistics = RepV4_Ballistics
end

return RepV4_Ballistics
