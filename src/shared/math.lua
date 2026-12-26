--!nonstrict
--[[
    RepV4 - Math Utilities
    src/shared/math.lua

    좌표계: Y up, -Z forward, right-handed (Roblox 기본).
    yaw 0 = -Z, yaw +90 = -X(왼쪽). pitch +90 = 위.
    AngleBetween/AngleTo/YawFromVector는 라디안. 나머지 각도는 도(degree).
    모듈 계약 대상 아님. table.freeze 상태.

    참고: aerov4/libraries/prediction.lua의 calc_q2(2차 방정식 해),
    cube_core(세제곱근), is_zero(epsilon 체크) 패턴을 수학 유틸로 흡수.
    IsTrajectoryClear 같은 레이캐스트 의존 로직은 shared/ballistics.lua에 둔다.
]]

local Math = {}

Math.PI = math.pi
Math.TAU = math.pi * 2
Math.EPSILON = 1e-6

local EPSILON = Math.EPSILON
local HUGE = math.huge

--==================================================
-- Validation
--==================================================

function Math.IsFinite(value: any): boolean
    return type(value) == "number"
        and value == value
        and value ~= HUGE
        and value ~= -HUGE
end

local isFinite = Math.IsFinite

function Math.IsFiniteVector(vector: any): boolean
    local kind = typeof(vector)
    if kind == "Vector3" then
        local x, y, z = vector.X, vector.Y, vector.Z
        return x == x and y == y and z == z
            and x ~= HUGE and x ~= -HUGE
            and y ~= HUGE and y ~= -HUGE
            and z ~= HUGE and z ~= -HUGE
    elseif kind == "Vector2" then
        local x, y = vector.X, vector.Y
        return x == x and y == y
            and x ~= HUGE and x ~= -HUGE
            and y ~= HUGE and y ~= -HUGE
    end
    return false
end

local isFiniteVector = Math.IsFiniteVector

local function zeroLike(vector)
    if typeof(vector) == "Vector2" then
        return Vector2.zero
    end
    return Vector3.zero
end

local function safeUnit3(x, y, z)
    if x ~= x or y ~= y or z ~= z
        or x == HUGE or x == -HUGE
        or y == HUGE or y == -HUGE
        or z == HUGE or z == -HUGE
    then
        return Vector3.zero
    end
    local m = math.sqrt(x * x + y * y + z * z)
    if m <= EPSILON or m ~= m then
        return Vector3.zero
    end
    return Vector3.new(x / m, y / m, z / m)
end

local function safeUnit(vector)
    local kind = typeof(vector)
    if kind == "Vector3" then
        return safeUnit3(vector.X, vector.Y, vector.Z)
    elseif kind == "Vector2" then
        local x, y = vector.X, vector.Y
        if x ~= x or y ~= y or x == HUGE or x == -HUGE
            or y == HUGE or y == -HUGE
        then
            return Vector2.zero
        end
        local m = math.sqrt(x * x + y * y)
        if m <= EPSILON or m ~= m then
            return Vector2.zero
        end
        return Vector2.new(x / m, y / m)
    end
    return Vector3.zero
end

function Math.IsZero(value: number, epsilon: number?): boolean
    local e = isFinite(epsilon) and math.abs(epsilon) or EPSILON
    return math.abs(value) <= e
end

--==================================================
-- Basic Math
--==================================================

function Math.Clamp(value: number, min: number, max: number): number
    if not isFinite(min) then min = -HUGE end
    if not isFinite(max) then max = HUGE end
    if min > max then min, max = max, min end
    if value ~= value then
        if min > -HUGE then return min end
        if max < HUGE then return max end
        return 0
    end
    return math.clamp(value, min, max)
end

function Math.Lerp(a: any, b: any, alpha: number): any
    if not isFinite(alpha) then return a end
    if alpha == 1 then return b end
    return a + (b - a) * alpha
end

function Math.InverseLerp(a: number, b: number, value: number): number
    if a == b then return 0 end
    return (value - a) / (b - a)
end

function Math.Map(value: number, inMin: number, inMax: number,
    outMin: number, outMax: number): number
    return Math.Lerp(outMin, outMax, Math.InverseLerp(inMin, inMax, value))
end

function Math.Round(value: number, decimals: number?): number
    if not isFinite(value) then return 0 end
    local multiplier = 10 ^ (decimals or 0)
    return math.floor(value * multiplier + 0.5) / multiplier
end

function Math.Sign(value: number): number
    return value > 0 and 1 or value < 0 and -1 or 0
end

function Math.Approach(current: number, target: number, amount: number): number
    if not isFinite(target) or not isFinite(amount) then return current end
    if not isFinite(current) then return target end
    amount = math.abs(amount)
    if current < target then
        return math.min(current + amount, target)
    end
    return math.max(current - amount, target)
end

function Math.ExpDecay(current: number, target: number,
    speed: number, dt: number): number
    if not isFinite(target) then return current end
    if not isFinite(current) then return target end
    if not isFinite(speed) or not isFinite(dt) then return current end
    return target + (current - target)
        * math.exp(-math.max(speed, 0) * math.max(dt, 0))
end

function Math.Average(values: {any}): number?
    local sum, count = 0, 0
    for i = 1, #values do
        local n = values[i]
        if isFinite(n) then
            sum += n
            count += 1
        end
    end
    if count == 0 then return nil end
    return sum / count
end

-- 세제곱근. 음수 처리 포함 (aerov4 cube_core 패턴).
function Math.Cbrt(value: number): number
    if not isFinite(value) then return 0 end
    if value > 0 then
        return value ^ (1 / 3)
    elseif value < 0 then
        return -((-value) ^ (1 / 3))
    end
    return 0
end

-- 2차 방정식 c2*x^2 + c1*x + c0 = 0의 실근.
-- 반환: x1, x2. 실근이 없으면 nil.
-- c2가 0에 가까우면 1차식으로 폴백 (aerov4 calc_q2 패턴).
function Math.SolveQuadratic(c2: number, c1: number, c0: number): (number?, number?)
    if not isFinite(c2) or not isFinite(c1) or not isFinite(c0) then
        return nil
    end
    if Math.IsZero(c2) then
        if Math.IsZero(c1) then
            return nil
        end
        return -c0 / c1, nil
    end
    local p = c1 / (2 * c2)
    local q = c0 / c2
    local d = p * p - q
    if d < 0 then
        return nil
    end
    local sqrtD = math.sqrt(d)
    return sqrtD - p, -sqrtD - p
end

--==================================================
-- Angles
--==================================================

function Math.ToRadians(degrees: number): number
    return math.rad(degrees)
end

function Math.ToDegrees(radians: number): number
    return math.deg(radians)
end

function Math.NormalizeAngle(degrees: number): number
    if not isFinite(degrees) then return 0 end
    return (degrees + 180) % 360 - 180
end

function Math.DeltaAngle(current: number, target: number): number
    return Math.NormalizeAngle(target - current)
end

function Math.LerpAngle(current: number, target: number, alpha: number): number
    if not isFinite(alpha) then return current end
    return Math.NormalizeAngle(
        current + Math.DeltaAngle(current, target) * alpha)
end

function Math.ApproachAngle(current: number, target: number, maxStep: number): number
    if not isFinite(target) or maxStep ~= maxStep then return current end
    if not isFinite(current) then return Math.NormalizeAngle(target) end
    maxStep = math.abs(maxStep)
    local delta = Math.DeltaAngle(current, target)
    return Math.NormalizeAngle(current + math.clamp(delta, -maxStep, maxStep))
end

function Math.ExpDecayAngle(current: number, target: number,
    speed: number, dt: number): number
    if not isFinite(target) then return current end
    if not isFinite(current) then return Math.NormalizeAngle(target) end
    local goal = current + Math.DeltaAngle(current, target)
    return Math.NormalizeAngle(Math.ExpDecay(current, goal, speed, dt))
end

--==================================================
-- Vector2
--==================================================

function Math.Distance2D(a: Vector2, b: Vector2): number
    local dx, dy = b.X - a.X, b.Y - a.Y
    return math.sqrt(dx * dx + dy * dy)
end

function Math.Direction2D(a: Vector2, b: Vector2): Vector2
    return safeUnit(Vector2.new(b.X - a.X, b.Y - a.Y))
end

function Math.Lerp2D(a: Vector2, b: Vector2, alpha: number): Vector2
    if not isFinite(alpha) then return a end
    return a:Lerp(b, alpha)
end

function Math.Normalize2D(vector: Vector2): Vector2
    return safeUnit(vector)
end

--==================================================
-- Vector3
--==================================================

function Math.Distance3D(a: Vector3, b: Vector3): number
    local dx, dy, dz = b.X - a.X, b.Y - a.Y, b.Z - a.Z
    return math.sqrt(dx * dx + dy * dy + dz * dz)
end

function Math.Direction3D(a: Vector3, b: Vector3): Vector3
    return safeUnit3(b.X - a.X, b.Y - a.Y, b.Z - a.Z)
end

function Math.Normalize3D(vector: Vector3): Vector3
    return safeUnit3(vector.X, vector.Y, vector.Z)
end

function Math.Flatten(vector: Vector3): Vector3
    return Vector3.new(vector.X, 0, vector.Z)
end

function Math.Lerp3D(a: Vector3, b: Vector3, alpha: number): Vector3
    if not isFinite(alpha) then return a end
    return a:Lerp(b, alpha)
end

function Math.Dot(a: any, b: any): number
    return a:Dot(b)
end

function Math.Cross(a: Vector3, b: Vector3): Vector3
    return a:Cross(b)
end

function Math.LimitMagnitude(vector: any, maxMagnitude: number): any
    if not isFiniteVector(vector) then
        return zeroLike(vector)
    end
    if not isFinite(maxMagnitude) then
        return vector
    end
    maxMagnitude = math.max(maxMagnitude, 0)
    if vector.Magnitude <= maxMagnitude then
        return vector
    end
    return safeUnit(vector) * maxMagnitude
end

function Math.MoveTowards(current: any, target: any, maxDistance: number): any
    if not isFiniteVector(target) then return current end
    if not isFinite(maxDistance) then return current end
    if not isFiniteVector(current) then return target end
    maxDistance = math.max(maxDistance, 0)
    local delta = target - current
    local distance = delta.Magnitude
    if distance <= maxDistance or distance <= EPSILON then
        return target
    end
    return current + delta.Unit * maxDistance
end

function Math.Snap(vector: Vector3, step: number): Vector3
    if not isFinite(step) or step <= 0 then return vector end
    return Vector3.new(
        math.floor(vector.X / step + 0.5) * step,
        math.floor(vector.Y / step + 0.5) * step,
        math.floor(vector.Z / step + 0.5) * step)
end

function Math.VectorAbs(vector: any): any
    if typeof(vector) == "Vector2" then
        return Vector2.new(math.abs(vector.X), math.abs(vector.Y))
    end
    return Vector3.new(
        math.abs(vector.X), math.abs(vector.Y), math.abs(vector.Z))
end

function Math.ProjectOnPlane(vector: Vector3, normal: Vector3): Vector3
    local unit = safeUnit3(normal.X, normal.Y, normal.Z)
    if unit == Vector3.zero then return vector end
    return vector - unit * vector:Dot(unit)
end

--==================================================
-- Vector Angles
--==================================================

function Math.AngleBetween(a: any, b: any): number
    local ua, ub = safeUnit(a), safeUnit(b)
    if ua == zeroLike(a) or ub == zeroLike(b) then
        return 0
    end
    local cross = ua:Cross(ub)
    local sine = typeof(cross) == "number"
        and math.abs(cross) or cross.Magnitude
    return math.atan2(sine, ua:Dot(ub))
end

function Math.SignedAngle(a: Vector3, b: Vector3, axis: Vector3): number
    local angle = Math.AngleBetween(a, b)
    if a:Cross(b):Dot(axis) < 0 then
        return -angle
    end
    return angle
end

function Math.AngleBetweenDegrees(a: any, b: any): number
    return math.deg(Math.AngleBetween(a, b))
end

function Math.YawFromVector(vector: Vector3): number
    local flatSq = vector.X * vector.X + vector.Z * vector.Z
    if flatSq <= EPSILON * EPSILON then
        return 0
    end
    return math.atan2(-vector.X, -vector.Z)
end

function Math.YawDegrees(vector: Vector3): number
    return math.deg(Math.YawFromVector(vector))
end

function Math.AngleTo(from: Vector3, to: Vector3): number
    return Math.YawFromVector(to - from)
end

function Math.AngleToDegrees(from: Vector3, to: Vector3): number
    return math.deg(Math.AngleTo(from, to))
end

-- 최적화: sqrt 1회, 컴포넌트 NaN/inf 체크.
function Math.AimAngles(from: Vector3, to: Vector3,
    fallbackYaw: number?): (number?, number?)
    local dx, dy, dz = to.X - from.X, to.Y - from.Y, to.Z - from.Z
    if dx ~= dx or dy ~= dy or dz ~= dz
        or dx == HUGE or dx == -HUGE
        or dy == HUGE or dy == -HUGE
        or dz == HUGE or dz == -HUGE
    then
        return nil, nil
    end
    local horizontalSq = dx * dx + dz * dz
    local magnitudeSq = horizontalSq + dy * dy
    if magnitudeSq <= EPSILON * EPSILON then
        return nil, nil
    end
    local horizontal = math.sqrt(horizontalSq)
    local yaw = fallbackYaw or 0
    if horizontalSq > magnitudeSq * EPSILON * EPSILON then
        yaw = math.deg(math.atan2(-dx, -dz))
    end
    return yaw, math.deg(math.atan2(dy, horizontal))
end

--==================================================
-- Rotation / CFrame
--==================================================

function Math.RotateY(vector: Vector3, degrees: number): Vector3
    local angle = math.rad(degrees)
    local cos, sin = math.cos(angle), math.sin(angle)
    return Vector3.new(
        vector.X * cos + vector.Z * sin,
        vector.Y,
        -vector.X * sin + vector.Z * cos)
end

function Math.DirectionFromYaw(degrees: number): Vector3
    local angle = math.rad(degrees)
    return Vector3.new(-math.sin(angle), 0, -math.cos(angle))
end

function Math.DirectionFromAngles(yaw: number, pitch: number): Vector3
    local y, p = math.rad(yaw), math.rad(pitch)
    local c = math.cos(p)
    return Vector3.new(-math.sin(y) * c, math.sin(p), -math.cos(y) * c)
end

function Math.CFrameToAngles(cframe: CFrame): (number, number)
    local look = cframe.LookVector
    local horizontalSq = look.X * look.X + look.Z * look.Z
    local horizontal = math.sqrt(horizontalSq)
    local yaw
    if horizontalSq > EPSILON * EPSILON then
        yaw = math.atan2(-look.X, -look.Z)
    else
        local right = cframe.RightVector
        yaw = math.atan2(-right.Z, right.X)
    end
    return math.deg(yaw), math.deg(math.atan2(look.Y, horizontal))
end

function Math.FromAimAngles(position: Vector3, yaw: number, pitch: number): CFrame
    return CFrame.new(position)
        * CFrame.Angles(0, math.rad(yaw), 0)
        * CFrame.Angles(math.rad(pitch), 0, 0)
end

-- from에서 to를 바라보는 CFrame.
-- AimAngles가 nil을 반환하는 경우(같은 점, NaN) FromAimAngles에 nil이
-- 들어가 math.rad(nil) 에러가 나지 않도록 명시적으로 처리.
function Math.LookAt(from: Vector3, to: Vector3, up: Vector3?): CFrame
    if not isFiniteVector(from) then
        return CFrame.new(to or Vector3.zero)
    end
    if not isFiniteVector(to) then
        return CFrame.new(from)
    end
    local dx, dy, dz = to.X - from.X, to.Y - from.Y, to.Z - from.Z
    local magSq = dx * dx + dy * dy + dz * dz
    if magSq <= EPSILON * EPSILON then
        return CFrame.new(from)
    end
    local upVec = (isFiniteVector(up) and up) or Vector3.yAxis
    local m = math.sqrt(magSq)
    local dot = (dx * upVec.X + dy * upVec.Y + dz * upVec.Z) / m
    if math.abs(dot) > 0.9999 then
        upVec = Vector3.xAxis
    end
    local ok, result = pcall(CFrame.lookAt, from, to, upVec)
    if ok and result then
        return result
    end
    local yaw, pitch = Math.AimAngles(from, to)
    if not yaw then
        return CFrame.new(from)
    end
    return Math.FromAimAngles(from, yaw, pitch)
end

function Math.LerpCFrame(a: CFrame, b: CFrame, alpha: number): CFrame
    return a:Lerp(b, Math.Clamp(alpha, 0, 1))
end

-- axis를 중심으로 vector를 degrees만큼 회전. Rodrigues 공식.
function Math.RotateAround(vector: Vector3, axis: Vector3, degrees: number): Vector3
    local unitAxis = safeUnit3(axis.X, axis.Y, axis.Z)
    if unitAxis == Vector3.zero or not isFinite(degrees) then
        return vector
    end
    local angle = math.rad(degrees)
    local cos, sin = math.cos(angle), math.sin(angle)
    local dot = vector:Dot(unitAxis)
    return vector * cos
        + unitAxis:Cross(vector) * sin
        + unitAxis * dot * (1 - cos)
end

function Math.Perpendicular(vector: Vector3): Vector3
    local ax, ay, az = math.abs(vector.X), math.abs(vector.Y), math.abs(vector.Z)
    local axis
    if ax <= ay and ax <= az then
        axis = Vector3.xAxis
    elseif ay <= az then
        axis = Vector3.yAxis
    else
        axis = Vector3.zAxis
    end
    local perp = vector:Cross(axis)
    return safeUnit3(perp.X, perp.Y, perp.Z)
end

function Math.Reflect(direction: Vector3, normal: Vector3): Vector3
    local unitNormal = safeUnit3(normal.X, normal.Y, normal.Z)
    if unitNormal == Vector3.zero then return direction end
    return direction - unitNormal * (2 * direction:Dot(unitNormal))
end

--==================================================
-- Interpolation
--==================================================

local function stepAlpha(edge0, edge1, value)
    if edge0 == edge1 then
        return value < edge0 and 0 or 1
    end
    return Math.Clamp(Math.InverseLerp(edge0, edge1, value), 0, 1)
end

function Math.SmoothStep(edge0: number, edge1: number, value: number): number
    local t = stepAlpha(edge0, edge1, value)
    return t * t * (3 - 2 * t)
end

function Math.SmootherStep(edge0: number, edge1: number, value: number): number
    local t = stepAlpha(edge0, edge1, value)
    return t * t * t * (t * (t * 6 - 15) + 10)
end

--==================================================
-- Distance Helpers
--==================================================

function Math.DistanceSquared(a: any, b: any): number
    local delta = b - a
    return delta:Dot(delta)
end

function Math.WithinDistance(a: any, b: any, distance: number): boolean
    return distance >= 0 and Math.DistanceSquared(a, b) <= distance * distance
end

function Math.ClosestPointOnSegment(point: Vector3,
    a: Vector3, b: Vector3): Vector3
    local abx, aby, abz = b.X - a.X, b.Y - a.Y, b.Z - a.Z
    local lenSq = abx * abx + aby * aby + abz * abz
    if lenSq <= EPSILON * EPSILON then
        return a
    end
    local t = ((point.X - a.X) * abx
        + (point.Y - a.Y) * aby
        + (point.Z - a.Z) * abz) / lenSq
    t = math.clamp(t, 0, 1)
    return Vector3.new(
        a.X + abx * t, a.Y + aby * t, a.Z + abz * t)
end

function Math.ClosestPointOnLine(point: Vector3,
    a: Vector3, b: Vector3): Vector3
    local abx, aby, abz = b.X - a.X, b.Y - a.Y, b.Z - a.Z
    local lenSq = abx * abx + aby * aby + abz * abz
    if lenSq <= EPSILON * EPSILON then
        return a
    end
    local t = ((point.X - a.X) * abx
        + (point.Y - a.Y) * aby
        + (point.Z - a.Z) * abz) / lenSq
    return Vector3.new(
        a.X + abx * t, a.Y + aby * t, a.Z + abz * t)
end

function Math.DistanceToSegment(point: any, a: any, b: any): number
    local ab = b - a
    local lengthSquared = ab:Dot(ab)
    if lengthSquared <= EPSILON * EPSILON then
        return (point - a).Magnitude
    end
    local t = math.clamp((point - a):Dot(ab) / lengthSquared, 0, 1)
    return (point - (a + ab * t)).Magnitude
end

function Math.DistanceToLine(point: any, a: any, b: any): number
    local ab = b - a
    local lengthSquared = ab:Dot(ab)
    if lengthSquared <= EPSILON * EPSILON then
        return (point - a).Magnitude
    end
    local t = (point - a):Dot(ab) / lengthSquared
    return (point - (a + ab * t)).Magnitude
end

--==================================================
-- Screen / Camera
--==================================================

-- world 좌표를 화면 좌표로.
-- 반환: (Vector2?, onScreen, depth).
-- depth <= 0이면 카메라 뒤. 호출자는 onScreen을 반드시 확인해야 한다.
function Math.ProjectToScreen(worldPos: Vector3,
    camera: any?): (Vector2?, boolean, number?)
    camera = camera or workspace.CurrentCamera
    if not camera then return nil, false, nil end
    local screenPos, onScreen = camera:WorldToViewportPoint(worldPos)
    if screenPos.Z <= 0 then
        return nil, false, screenPos.Z
    end
    return Vector2.new(screenPos.X, screenPos.Y), onScreen, screenPos.Z
end

-- 화면 중앙에서 point까지의 각도(도). 180 = 카메라 뒤.
function Math.ScreenFovAngle(worldPos: Vector3, camera: any?): number
    camera = camera or workspace.CurrentCamera
    if not camera then return 180 end
    local screenPos = camera:WorldToViewportPoint(worldPos)
    if screenPos.Z <= 0 then return 180 end
    local center = camera.ViewportSize / 2
    local dx = screenPos.X - center.X
    local dy = screenPos.Y - center.Y
    local pixelDist = math.sqrt(dx * dx + dy * dy)
    local fovRad = math.rad(camera.FieldOfView)
    local focalLength = (camera.ViewportSize.Y / 2) / math.tan(fovRad / 2)
    return math.deg(math.atan(pixelDist / focalLength))
end

--==================================================
-- Random
--==================================================

function Math.RandomUnit(): Vector3
    local z = 2 * math.random() - 1
    local theta = 2 * math.pi * math.random()
    local r = math.sqrt(math.max(0, 1 - z * z))
    return Vector3.new(r * math.cos(theta), z, r * math.sin(theta))
end

function Math.RandomInSphere(radius: number): Vector3
    if not isFinite(radius) or radius <= 0 then
        return Vector3.zero
    end
    local u = math.random()
    local r = radius * (u ^ (1 / 3))
    return Math.RandomUnit() * r
end

function Math.Jitter(vector: Vector3, amount: number): Vector3
    if not isFinite(amount) or amount <= 0 then
        return vector
    end
    return vector + Math.RandomInSphere(amount)
end

--==================================================
-- Debug
--==================================================

function Math.FormatVector(vector: any, places: number?): string
    places = math.floor(Math.Clamp(places or 2, 0, 10))
    local f = "%." .. places .. "f"
    if typeof(vector) == "Vector2" then
        return string.format("(" .. f .. ", " .. f .. ")", vector.X, vector.Y)
    end
    return string.format("(" .. f .. ", " .. f .. ", " .. f .. ")",
        vector.X, vector.Y, vector.Z)
end

return table.freeze(Math)