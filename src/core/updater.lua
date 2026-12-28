--!nocheck
-- RepV4 core/updater.lua
-- 원격 소스의 SHA-256 무결성 검증.
-- 모바일 포함 모든 executor에서 동작하도록 해시 API 탐지를 다중화한다.
--   - crypt.hash / syn.crypt.hash: 여러 시그니처 시도
--   - 반환값이 hex 64자 또는 raw 32바이트 모두 허용
--   - bit32가 있으면 순수 Lua SHA-256 fallback
--   - 검증 못 하면 fail closed

local Updater = {}

local bit = bit32

local K = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
    0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
    0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
    0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
    0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
    0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
    0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
    0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
}

local function toBytes4(n)
    return string.char(
        bit.band(bit.rshift(n, 24), 0xff),
        bit.band(bit.rshift(n, 16), 0xff),
        bit.band(bit.rshift(n, 8), 0xff),
        bit.band(n, 0xff)
    )
end

local function formatHex8(n)
    local digits = "0123456789abcdef"
    local out = {}
    for i = 8, 1, -1 do
        local d = math.floor(n % 16)
        out[i] = digits:sub(d + 1, d + 1)
        n = math.floor(n / 16)
    end
    return table.concat(out)
end

local function sha256(msg)
    if not bit then
        error("SHA256: bit32 library unavailable", 2)
    end

    local len = #msg
    local bitLen = len * 8
    local hi = math.floor(bitLen / 0x100000000)
    local lo = bitLen % 0x100000000

    local paddingLen = (56 - (len + 1)) % 64
    msg = msg .. "\128" .. string.rep("\0", paddingLen)
        .. toBytes4(hi) .. toBytes4(lo)

    local state = {
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    }

    for blockStart = 1, #msg, 64 do
        local w = {}
        for i = 1, 16 do
            local base = blockStart + (i - 1) * 4
            local b1, b2, b3, b4 = msg:byte(base, base + 3)
            w[i] = (b1 * 0x1000000) + (b2 * 0x10000) + (b3 * 0x100) + b4
        end
        for i = 17, 64 do
            local s0 = bit.bxor(
                bit.rrotate(w[i-15], 7),
                bit.rrotate(w[i-15], 18),
                bit.rshift(w[i-15], 3))
            local s1 = bit.bxor(
                bit.rrotate(w[i-2], 17),
                bit.rrotate(w[i-2], 19),
                bit.rshift(w[i-2], 10))
            w[i] = (w[i-16] + s0 + w[i-7] + s1) % 0x100000000
        end

        local a, b, c, d, e, f, g, h =
            state[1], state[2], state[3], state[4],
            state[5], state[6], state[7], state[8]

        for i = 1, 64 do
            local S1 = bit.bxor(
                bit.rrotate(e, 6),
                bit.rrotate(e, 11),
                bit.rrotate(e, 25))
            local ch = bit.bxor(
                bit.band(e, f),
                bit.band(bit.bnot(e), g))
            local temp1 = (h + S1 + ch + K[i] + w[i]) % 0x100000000

            local S0 = bit.bxor(
                bit.rrotate(a, 2),
                bit.rrotate(a, 13),
                bit.rrotate(a, 22))
            local maj = bit.bxor(
                bit.band(a, b),
                bit.band(a, c),
                bit.band(b, c))
            local temp2 = (S0 + maj) % 0x100000000

            h = g
            g = f
            f = e
            e = (d + temp1) % 0x100000000
            d = c
            c = b
            b = a
            a = (temp1 + temp2) % 0x100000000
        end

        state[1] = (state[1] + a) % 0x100000000
        state[2] = (state[2] + b) % 0x100000000
        state[3] = (state[3] + c) % 0x100000000
        state[4] = (state[4] + d) % 0x100000000
        state[5] = (state[5] + e) % 0x100000000
        state[6] = (state[6] + f) % 0x100000000
        state[7] = (state[7] + g) % 0x100000000
        state[8] = (state[8] + h) % 0x100000000
    end

    local out = {}
    for i = 1, 8 do
        out[i] = formatHex8(state[i])
    end
    return table.concat(out)
end

-- ── 네이티브 해시 탐지 (시그니처 다중 시도) ─────────────────────
local function normalizeDigest(result)
    if type(result) ~= "string" then
        return nil
    end
    if #result == 64 and result:match("^[0-9a-fA-F]+$") then
        return result:lower()
    end
    if #result == 32 then
        return (result:gsub(".", function(c)
            return string.format("%02x", c:byte())
        end))
    end
    return nil
end

local function tryHashLib(lib, s)
    if type(lib) ~= "table" or type(lib.hash) ~= "function" then
        return nil
    end

    local attempts = {
        function() return lib.hash(s, "sha256") end,
        function() return lib.hash("sha256", s) end,
        function() return lib.hash(s) end,
    }
    for _, fn in ipairs(attempts) do
        local ok, result = pcall(fn)
        if ok then
            local digest = normalizeDigest(result)
            if digest then
                return digest
            end
        end
    end
    return nil
end

local function tryNativeHash(s)
    if crypt then
        local d = tryHashLib(crypt, s)
        if d then return d end
        if type(crypt.sha256) == "function" then
            local ok, result = pcall(crypt.sha256, s)
            if ok then
                local d2 = normalizeDigest(result)
                if d2 then return d2 end
            end
        end
    end

    if syn and syn.crypt then
        local d = tryHashLib(syn.crypt, s)
        if d then return d end
    end

    if hash and type(hash.sha256) == "function" then
        local ok, result = pcall(hash.sha256, s)
        if ok then
            local d = normalizeDigest(result)
            if d then return d end
        end
    end

    return nil
end

-- ── 공개 API ────────────────────────────────────────────────────
function Updater.sha256(data)
    if type(data) ~= "string" then
        return nil, "sha256: data must be a string"
    end

    local native = tryNativeHash(data)
    if native then
        return native
    end

    if not bit then
        return nil, "sha256: no hash implementation (crypt.hash unavailable, bit32 missing)"
    end

    local ok, result = pcall(sha256, data)
    if not ok then
        return nil, tostring(result)
    end
    return result:lower()
end

function Updater.verify(data, expected)
    if type(data) ~= "string" then
        return false, "verify: data must be a string"
    end
    if type(expected) ~= "string" then
        return false, "verify: expected digest must be a string"
    end
    expected = expected:lower()
    if #expected ~= 64 then
        return false, "verify: expected digest must be 64 hex chars"
    end

    local actual, err = Updater.sha256(data)
    if not actual then
        return false, err or "verify: hash computation failed"
    end
    if actual ~= expected then
        return false, string.format(
            "verify: digest mismatch (expected %s, got %s)",
            expected, actual)
    end
    return true
end

function Updater.available()
    if crypt and type(crypt.hash) == "function" then return true end
    if syn and syn.crypt and type(syn.crypt.hash) == "function" then return true end
    if hash and type(hash.sha256) == "function" then return true end
    return bit ~= nil
end

function Updater.hasNative()
    return (crypt and type(crypt.hash) == "function")
        or (syn and syn.crypt and type(syn.crypt.hash) == "function")
        or (hash and type(hash.sha256) == "function")
end

return Updater