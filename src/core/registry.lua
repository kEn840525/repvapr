--!nocheck
-- RepV4 core/registry.lua
-- 게임 adapter가 넘긴 modules(경로 문자열 또는 테이블)를 읽어
-- 모듈 계약(id/name/category/settings)을 검증하고 배열로 반환한다.

local Registry = {}

local ALLOWED_CATEGORIES = {
    combat = true, blatant = true, utility = true, inventory = true,
    render = true, world = true, legit = true, kits = true,
}

local function warnf(fmt, ...)
    warn("[RepV4] registry: " .. string.format(fmt, ...))
end

local function isLuaFile(path)
    return type(path) == "string" and path:sub(-4) == ".lua"
end

local function collectLuaFiles(dir, out)
    if type(dir) ~= "string" then return end
    if type(listfiles) ~= "function" then return end
    local ok, entries = pcall(listfiles, dir)
    if not ok or type(entries) ~= "table" then return end
    for _, path in ipairs(entries) do
        if type(path) == "string" then
            local isDir
            if type(isfolder) == "function" then
                local okDir, result = pcall(isfolder, path)
                if okDir then isDir = result == true end
            end
            if isDir == nil then
                isDir = not isLuaFile(path)
            end
            if isDir then
                collectLuaFiles(path, out)
            elseif isLuaFile(path) then
                out[#out + 1] = path
            end
        end
    end
end

local function moduleNameFromPath(path, Directory)
    local p = path:gsub("\\", "/")
    local prefix = (Directory:gsub("\\", "/")) .. "/"
    local rel
    if p:sub(1, #prefix) == prefix then
        rel = p:sub(#prefix + 1)
    else
        local idx = p:find("/src/", 1, true)
        rel = idx and p:sub(idx + 1) or p
    end
    rel = rel:gsub("%.lua$", "")
    return (rel:gsub("/", "."))
end

local Directory = shared.repv4dev and "RepV4Dev" or "RepV4"

local function validate(mod, source, seen, result)
    if type(mod) ~= "table" then
        warnf("%s: module did not return a table", tostring(source))
        return
    end
    if type(mod.id) ~= "string" or mod.id == "" then
        warnf("%s: missing or invalid id", tostring(source))
        return
    end
    if seen[mod.id] then
        warnf("duplicate module id '%s' at %s", mod.id, tostring(source))
        return
    end
    if type(mod.name) ~= "string" or mod.name == "" then
        warnf("%s: missing name", tostring(source))
        return
    end
    if type(mod.category) ~= "string" then
        warnf("%s: missing category", tostring(source))
        return
    end
    if not ALLOWED_CATEGORIES[mod.category] then
        warnf("%s: unknown category '%s'", tostring(source), tostring(mod.category))
    end
    if type(mod.settings) ~= "table" then
        warnf("%s: missing settings table", tostring(source))
        return
    end
    for key, schema in pairs(mod.settings) do
        if type(schema) ~= "table" or type(schema.type) ~= "string" then
            warnf("%s: setting '%s' is not a schema table", tostring(source), tostring(key))
        end
    end
    seen[mod.id] = true
    result[#result + 1] = mod
end

function Registry.loadAll(modules, ctx)
    local result = {}
    local seen = {}

    if type(ctx) ~= "table" or type(ctx.require) ~= "function" then
        warnf("loadAll requires ctx.require")
        return result
    end

    if type(modules) == "string" then
        local files = {}
        collectLuaFiles(modules, files)
        table.sort(files)
        for _, path in ipairs(files) do
            local name = moduleNameFromPath(path, Directory)
            local ok, mod = pcall(ctx.require, name)
            if ok then
                validate(mod, path, seen, result)
            else
                warnf("require failed for %s: %s", name, tostring(mod))
            end
        end
    elseif type(modules) == "table" then
        for _, entry in ipairs(modules) do
            if type(entry) == "table" then
                validate(entry, "table entry", seen, result)
            elseif type(entry) == "string" then
                local ok, mod = pcall(ctx.require, entry)
                if ok then
                    validate(mod, entry, seen, result)
                else
                    warnf("require failed for %s: %s", entry, tostring(mod))
                end
            end
        end
    end

    return result
end

return Registry