--!nocheck
-- RepV4 core/compat.lua
-- executor/runtime API 감지 및 fallback.
-- 모바일(iOS/Android) 포함 모든 executor에서 동작하도록
-- 각 API를 존재 여부 확인 후 안전한 wrapper로 노출한다.
--
-- 사용법:
--   local compat = require("src.core.compat")
--   compat.isfile(path)   -- API 없으면 false 반환
--   compat.loadstring(src, chunkname) -- loadstring 없으면 load 시도
--   compat.cloneref(inst) -- 없으면 그대로 반환

local Compat = {}

-- ── 유틸 ────────────────────────────────────────────────────────
local function safeCall(fn, ...)
    local ok, result = pcall(fn, ...)
    if ok then return result end
    return nil
end

-- ── 파일시스템 ──────────────────────────────────────────────────
Compat.hasReadfile = type(readfile) == "function"
Compat.hasWritefile = type(writefile) == "function"
Compat.hasIsfile = type(isfile) == "function"
Compat.hasIsfolder = type(isfolder) == "function"
Compat.hasListfiles = type(listfiles) == "function"
Compat.hasMakefolder = type(makefolder) == "function"
Compat.hasDelfile = type(delfile) == "function"
Compat.hasDelfolder = type(delfolder) == "function"

function Compat.isfile(path)
    if Compat.hasIsfile then
        return safeCall(isfile, path) == true
    end
    if Compat.hasReadfile then
        local content = safeCall(readfile, path)
        return content ~= nil and content ~= ""
    end
    return false
end

function Compat.isfolder(path)
    if Compat.hasIsfolder then
        return safeCall(isfolder, path) == true
    end
    -- isfolder 없으면 listfiles로 추정 시도
    if Compat.hasListfiles then
        return safeCall(listfiles, path) ~= nil
    end
    return false
end

function Compat.listfiles(path)
    if Compat.hasListfiles then
        local result = safeCall(listfiles, path)
        if type(result) == "table" then return result end
    end
    return nil
end

function Compat.makefolder(path)
    if Compat.hasMakefolder then
        return safeCall(makefolder, path) ~= nil
    end
    return false
end

function Compat.readfile(path)
    if Compat.hasReadfile then
        return safeCall(readfile, path)
    end
    return nil
end

function Compat.writefile(path, content)
    if Compat.hasWritefile then
        return safeCall(writefile, path, content) ~= nil
    end
    return false
end

-- ── loadstring / load ───────────────────────────────────────────
Compat.hasLoadstring = type(loadstring) == "function"
Compat.hasLoad = type(load) == "function"

function Compat.loadstring(source, chunkname)
    if Compat.hasLoadstring then
        return loadstring(source, chunkname)
    end
    if Compat.hasLoad then
        return load(source, chunkname or "=chunk")
    end
    return nil, "no loadstring/load available"
end

function Compat.compile(source, chunkname)
    return Compat.loadstring(source, chunkname)
end

-- ── cloneref ────────────────────────────────────────────────────
Compat.hasCloneref = type(cloneref) == "function"

function Compat.cloneref(ref)
    if Compat.hasCloneref then
        return cloneref(ref)
    end
    return ref
end

-- ── wait / task.wait ────────────────────────────────────────────
Compat.hasTaskWait = type(task) == "table" and type(task.wait) == "function"
Compat.hasWait = type(wait) == "function"

function Compat.wait(seconds)
    if Compat.hasTaskWait then
        return task.wait(seconds)
    end
    if Compat.hasWait then
        return wait(seconds)
    end
    -- 바쁜 대기 (yield 불가 환경)
    local start = os.clock()
    local target = seconds or 0
    while os.clock() - start < target do end
end

Compat.spawn = function(fn, ...)
    if type(task) == "table" and type(task.spawn) == "function" then
        return task.spawn(fn, ...)
    end
    if type(coroutine) == "table" and type(coroutine.create) == "function" then
        local co = coroutine.create(fn)
        coroutine.resume(co, ...)
        return co
    end
    return fn(...)
end

Compat.delay = function(seconds, fn, ...)
    if type(task) == "table" and type(task.delay) == "function" then
        return task.delay(seconds, fn, ...)
    end
    return Compat.spawn(function()
        Compat.wait(seconds)
        fn(...)
    end)
end

-- ── 환경 ────────────────────────────────────────────────────────
Compat.hasGetgenv = type(getgenv) == "function"
Compat.hasGetrenv = type(getrenv) == "function"

function Compat.getgenv()
    if Compat.hasGetgenv then
        return getgenv()
    end
    return shared
end

function Compat.getrenv()
    if Compat.hasGetrenv then
        return getrenv()
    end
    return _G
end

-- ── 해시 ────────────────────────────────────────────────────────
Compat.hasCryptHash = (type(crypt) == "table" and type(crypt.hash) == "function")
    or (type(syn) == "table" and type(syn.crypt) == "table"
        and type(syn.crypt.hash) == "function")
    or (type(hash) == "table" and type(hash.sha256) == "function")

-- ── 렌더링 ──────────────────────────────────────────────────────
Compat.hasDrawing = type(Drawing) == "table"
Compat.hasRenderStep = type(game) == "userdata"
    and type(game.GetService) == "function"
    and pcall(function()
        return game:GetService("RunService").RenderStepped
    end)

-- ── 입력 ────────────────────────────────────────────────────────
Compat.hasSetclipboard = type(setclipboard) == "function"
Compat.hasHookfunction = type(hookfunction) == "function"
Compat.hasHookmetamethod = type(hookmetamethod) == "function"

-- ── 텔레포트 재주입 ─────────────────────────────────────────────
Compat.hasQueueOnTeleport = type(queue_on_teleport) == "function"
    or (type(syn) == "table" and type(syn.queue_on_teleport) == "function")

function Compat.queueOnTeleport(code)
    if type(queue_on_teleport) == "function" then
        queue_on_teleport(code)
        return true
    end
    if type(syn) == "table" and type(syn.queue_on_teleport) == "function" then
        syn.queue_on_teleport(code)
        return true
    end
    return false
end

-- ── 요약 ────────────────────────────────────────────────────────
function Compat.summary()
    return {
        filesystem = Compat.hasReadfile and Compat.hasWritefile,
        listfiles = Compat.hasListfiles,
        loadstring = Compat.hasLoadstring or Compat.hasLoad,
        cloneref = Compat.hasCloneref,
        taskwait = Compat.hasTaskWait or Compat.hasWait,
        drawing = Compat.hasDrawing,
        crypt = Compat.hasCryptHash,
        hook = Compat.hasHookfunction or Compat.hasHookmetamethod,
        teleport = Compat.hasQueueOnTeleport,
    }
end

return Compat