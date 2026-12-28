--!nocheck
-- RepV4 diagnostics/logger.lua
-- ctx.log로 노출되는 로거. debug/info/warn/error를 레벨 필터와 함께
-- warn()으로 흘려보낸다. 선택적으로 파일 로그를 지원한다.

local Logger = {}

local LEVELS = { debug = 1, info = 2, warn = 3, error = 4 }

local state = {
    level = LEVELS.info,
    sink = nil,       -- function(levelName, message)
    history = {},
    historyMax = 200,
}

local function emit(levelName, ...)
    if (LEVELS[levelName] or 0) < state.level then
        return
    end

    local parts = {}
    for i = 1, select("#", ...) do
        parts[i] = tostring(select(i, ...))
    end
    local message = table.concat(parts, " ")
    local line = string.format("[RepV4][%s] %s", levelName:upper(), message)

    if state.sink then
        local ok, err = pcall(state.sink, levelName, message)
        if not ok then
            warn("[RepV4][logger] sink failed: " .. tostring(err))
        end
    end

    state.history[#state.history + 1] = { level = levelName, message = message }
    if #state.history > state.historyMax then
        table.remove(state.history, 1)
    end

    if levelName == "debug" then
        -- 조용히. sink가 있으면 위에서 이미 처리됨.
    else
        warn(line)
    end
end

function Logger.setLevel(name)
    if LEVELS[name] then
        state.level = LEVELS[name]
    end
end

function Logger.setSink(sink)
    state.sink = type(sink) == "function" and sink or nil
end

function Logger.history()
    return state.history
end

function Logger.debug(...) emit("debug", ...) end
function Logger.info(...)  emit("info", ...) end
function Logger.warn(...)  emit("warn", ...) end
function Logger.error(...) emit("error", ...) end

-- ctx.log로 꽂을 수 있는 facade. 모듈은 이걸 통해 로그를 남긴다.
function Logger.facade()
    return {
        debug = Logger.debug,
        info = Logger.info,
        warn = Logger.warn,
        error = Logger.error,
        setLevel = Logger.setLevel,
        setSink = Logger.setSink,
    }
end

return Logger