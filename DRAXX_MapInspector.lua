--[[
	DRAXX MAP INSPECTOR v5  (read-only)  -  dasar v4 + modul v5 di bagian bawah
	- Hanya MEMBACA objek yang tereplikasi ke client. Tidak mengubah game,
	  tidak memanggil remote, tidak menjalankan script apa pun.
	- AUTO nyala otomatis: scan awal sekali, lalu semua objek baru yang muncul
	  saat kamu main langsung dicatat. Yang sudah tercatat tidak dibaca ulang.
	- Database 1 file per game: DRAXX_Inspector/game_<GameId>.jsonl
	  (format sama dengan v3, jadi data lama tetap kepakai).

	Shortcut PC:  RightCtrl = buka/minimize   F6 = scan   F7 = auto on/off
]]

local Players = game:GetService("Players")
local HttpService = game:GetService("HttpService")
local UIS = game:GetService("UserInputService")
local CollectionService = game:GetService("CollectionService")
local RunService = game:GetService("RunService")
local lastDt = 0.016
local hbConn = RunService.Heartbeat:Connect(function(dt) lastDt = dt end)
local LP = Players.LocalPlayer
local PlayerGui = LP:WaitForChild("PlayerGui")

local VERSION = "5.0"
local FOLDER = "DRAXX_Inspector"
local GAME_KEY = tostring((game.GameId ~= 0) and game.GameId or game.PlaceId)
local DB_FILE = FOLDER .. "/game_" .. GAME_KEY .. ".jsonl"
local PER_PAGE = 40
local SEP, DUP = "\1", "\2"
local SWEEP_EVERY = 60 -- detik: pengecekan ringan berkala (objek lama dilewati, hanya yang baru dicatat)

------------------------------------------------------------------ util
local function safe(fn, default)
	local ok, v = pcall(fn)
	if ok then return v end
	return default
end

local function esc(s)
	return (tostring(s):gsub("&", "&amp;"):gsub("<", "&lt;"):gsub(">", "&gt;"))
end

-- string yang bukan UTF-8 valid bikin JSONEncode error -> inilah penyebab utama gagal simpan
local function safeStr(s)
	if utf8.len(s) then return s end
	return (string.gsub(s, "[\128-\255]", "?"))
end

local function clean(v)
	local t = typeof(v)
	if t == "number" then
		if v ~= v or v == math.huge or v == -math.huge then return tostring(v) end
		return v
	elseif t == "string" then
		return safeStr(v)
	elseif t == "boolean" then
		return v
	end
	return safeStr(tostring(v))
end

local function sanitize(v, depth)
	local t = type(v)
	if t == "string" then return safeStr(v)
	elseif t == "number" then
		if v ~= v or v == math.huge or v == -math.huge then return tostring(v) end
		return v
	elseif t == "boolean" then return v
	elseif t == "table" and depth < 6 then
		local o = {}
		for k, x in pairs(v) do
			local kt = type(k)
			if kt == "string" then o[safeStr(k)] = sanitize(x, depth + 1)
			elseif kt == "number" then o[k] = sanitize(x, depth + 1) end
		end
		return o
	end
	return nil
end

local encodeFail = 0
local function encodeLine(x)
	if type(x) == "string" then return x end
	local ok, s = pcall(HttpService.JSONEncode, HttpService, x)
	if ok then return s end
	ok, s = pcall(HttpService.JSONEncode, HttpService, sanitize(x, 0))
	if ok then return s end
	encodeFail = encodeFail + 1
	return nil
end

local function fmtV3(v) return string.format("%.2f, %.2f, %.2f", v.X, v.Y, v.Z) end
local function fmtColor(c)
	return string.format("#%02X%02X%02X", math.floor(c.R * 255 + 0.5), math.floor(c.G * 255 + 0.5), math.floor(c.B * 255 + 0.5))
end
local function fmtNum(n)
	local s = tostring(math.floor(n))
	local r = s:reverse():gsub("(%d%d%d)", "%1,"):reverse()
	return (r:gsub("^,", ""))
end
local function clip(text)
	local f = setclipboard or toclipboard
	if f then return (pcall(f, text)) end
	return false
end

------------------------------------------------------------------ data model
local SPECIAL = { PlayerGui = true, Backpack = true, PlayerScripts = true, StarterGear = true }
local ROOTS = { "Workspace", "ReplicatedStorage", "ReplicatedFirst", "Lighting", "StarterGui",
	"StarterPack", "StarterPlayer", "SoundService", "Teams", "MaterialService", "Chat", "TextChatService",
	"LocalizationService", "TestService", "Players", "CoreGui",
	"PlayerGui", "Backpack", "PlayerScripts", "Character", "StarterGear" }

local CATS = {
	{ "map", "MAP", Color3.fromRGB(80, 170, 255) },
	{ "npc", "NPC", Color3.fromRGB(255, 140, 90) },
	{ "remote", "REMOTE", Color3.fromRGB(255, 95, 130) },
	{ "script", "SCRIPT", Color3.fromRGB(190, 140, 255) },
	{ "interaksi", "INTERAKSI", Color3.fromRGB(80, 220, 160) },
	{ "item", "ITEM", Color3.fromRGB(255, 205, 80) },
	{ "gui", "GUI", Color3.fromRGB(120, 200, 255) },
	{ "audio", "AUDIO", Color3.fromRGB(255, 120, 210) },
	{ "anim", "ANIM", Color3.fromRGB(160, 230, 90) },
	{ "value", "VALUE", Color3.fromRGB(150, 160, 255) },
	{ "fx", "FX", Color3.fromRGB(255, 170, 120) },
	{ "kunci", "KUNCI", Color3.fromRGB(255, 235, 120) },
}
local CAT_COLOR = {}
for _, c in ipairs(CATS) do CAT_COLOR[c[1]] = c[3] end

local KEYWORDS = { "rhythm", "note", "beat", "lane", "song", "chart", "music", "patrol", "quest",
	"shop", "spawn", "boss", "enemy", "mob", "checkpoint", "coin", "reward", "portal", "drop", "hitbox", "zone" }

-- state
local records, index = {}, {}
local counts, tagCounts, environment = {}, {}, {}
local activeTag, page, filtered = nil, 1, {}
local scanning, loading, autoOn, includeNil = false, false, false, true
local uiDirty = false
local scanNo, session, sessionNew, miniAdded, lastAdded = 0, 1, 0, 0, 0
local LIVE = { on = true, key = setmetatable({}, { __mode = "k" }), hook = function() end, stop = function() end,
	sync = function() end, full = false, kw = {}, dv = 2 }
local scanCount = 0
local lastScanInfo = "-"
local fileBytes, dbMsg = 0, ""

-- forward declarations (diisi setelah UI dibuat)
local gui
local setStatus, setProgress, toast, refresh, updateHeader, updateMini

LIVE.extra = {
	Decal = { "Texture", "Face", "Transparency" }, Texture = { "Texture", "Face", "StudsPerTileU", "StudsPerTileV" },
	Attachment = { "Position", "Visible" }, Weld = { "Part0", "Part1" }, WeldConstraint = { "Part0", "Part1", "Enabled" },
	Motor6D = { "Part0", "Part1" }, HingeConstraint = { "Attachment0", "Attachment1" },
	PointLight = { "Brightness", "Range", "Color", "Enabled" }, SpotLight = { "Brightness", "Range", "Angle", "Enabled" },
	SurfaceLight = { "Brightness", "Range", "Enabled" }, SpecialMesh = { "MeshId", "TextureId", "Scale" },
	ParticleEmitter = { "Texture", "Rate", "Lifetime", "Enabled" }, Beam = { "Texture", "Enabled" }, Trail = { "Texture", "Enabled" },
	Sky = { "SkyboxBk", "SkyboxFt", "SkyboxLf", "SkyboxRt", "SkyboxUp", "SkyboxDn" },
	Atmosphere = { "Density", "Offset", "Color", "Decay", "Glare", "Haze" }, Camera = { "FieldOfView", "CameraType" },
	Seat = { "Disabled" }, VehicleSeat = { "MaxSpeed", "Disabled" },
	SpawnLocation = { "Neutral", "TeamColor", "Duration", "Enabled" }, Team = { "TeamColor", "AutoAssignable" },
	BillboardGui = { "Adornee", "Enabled", "Size" }, SurfaceGui = { "Adornee", "Face", "Enabled" },
	ScreenGui = { "Enabled", "DisplayOrder", "ResetOnSpawn" }, SurfaceAppearance = { "ColorMap", "NormalMap" },
	Shirt = { "ShirtTemplate" }, Pants = { "PantsTemplate" }, Accessory = { "AccessoryType" },
	Fire = { "Heat", "Size", "Enabled" }, Smoke = { "Size", "Enabled" }, Highlight = { "Enabled", "FillColor" },
	ForceField = { "Visible" }, SoundGroup = { "Volume" }, Script = { "Disabled", "RunContext" },
	LocalScript = { "Disabled" }, ModuleScript = {}, Folder = {}, Humanoid = { "JumpPower", "JumpHeight", "HipHeight" },
	Tool = { "Grip" }, BloomEffect = { "Intensity", "Size" }, ColorCorrectionEffect = { "Brightness", "Contrast", "Saturation" },
	DepthOfFieldEffect = { "FocusDistance", "InFocusRadius" }, SunRaysEffect = { "Intensity", "Spread" },
}
LIVE.getprop = function(o, n) return o[n] end

local function pathOf(r)
	local p = string.gsub(r.key or "", SEP, ".")
	p = string.gsub(p, DUP .. "(%d+)", "#%1")
	return p
end

local function luaPath(r)
	local segs = {}
	for seg in string.gmatch(r.key or "", "[^" .. SEP .. "]+") do
		local base, idx = string.match(seg, "^(.-)" .. DUP .. "(%d+)$")
		segs[#segs + 1] = { base or seg, idx }
	end
	if #segs == 0 then return "" end
	local root, expr = segs[1][1], nil
	local LPX = 'game:GetService("Players").LocalPlayer'
	if root == "Workspace" then expr = "workspace"
	elseif root == "PlayerGui" or root == "Backpack" or root == "PlayerScripts" or root == "StarterGear"
		or root == "Character" then expr = LPX .. "." .. root
	elseif root == "NilInstances" then return "-- instance tanpa parent (nil): " .. pathOf(r)
	else expr = 'game:GetService("' .. root .. '")' end
	local dup = false
	for i = 2, #segs do
		local nm = segs[i][1]
		if string.match(nm, "^[%a_][%w_]*$") then expr = expr .. "." .. nm
		else expr = expr .. string.format("[%q]", nm) end
		if segs[i][2] then dup = true end
	end
	if dup then expr = expr .. "  -- ada nama kembar di path ini (lihat #nomor)" end
	return expr
end

------------------------------------------------------------------ scan
local function lessInst(a, b)
	local an, bn = a.Name, b.Name
	if an ~= bn then return an < bn end
	local ac, bc = a.ClassName, b.ClassName
	if ac ~= bc then return ac < bc end
	if a:IsA("BasePart") and b:IsA("BasePart") then
		local pa, pb = a.Position, b.Position
		if pa.X ~= pb.X then return pa.X < pb.X end
		if pa.Y ~= pb.Y then return pa.Y < pb.Y end
		return pa.Z < pb.Z
	end
	return false
end

local function getRoot(name)
	if name == "PlayerGui" then return PlayerGui end
	if name == "Backpack" then return LP:FindFirstChildOfClass("Backpack") end
	if name == "PlayerScripts" then return LP:FindFirstChild("PlayerScripts") end
	if name == "StarterGear" then return LP:FindFirstChild("StarterGear") end
	if name == "Character" then return LP.Character end
	return safe(function() return game:GetService(name) end)
end

local function fill(obj, rec, source)
	local tags, props, class = rec.tags, {}, rec.class

	local attrs = obj:GetAttributes()
	if next(attrs) then
		local a = {}
		for k, v in pairs(attrs) do a[safeStr(tostring(k))] = clean(v) end
		rec.attributes = a
	end
	local ctags = CollectionService:GetTags(obj)
	if #ctags > 0 then rec.cstags = ctags end

	local isPart = obj:IsA("BasePart")
	local isModel = obj:IsA("Model")
	local hum = isModel and obj:FindFirstChildOfClass("Humanoid") or nil

	if hum or class == "Humanoid" then
		tags[#tags + 1] = "npc"
		if hum then props.HasRootPart = obj:FindFirstChild("HumanoidRootPart") ~= nil end
	end
	if isPart or class == "Folder" or class == "Terrain" or (isModel and not hum)
		or class == "Atmosphere" or class == "Sky" or source == "Lighting" then
		tags[#tags + 1] = "map"
	end
	if class == "RemoteEvent" or class == "RemoteFunction" or class == "UnreliableRemoteEvent"
		or class == "BindableEvent" or class == "BindableFunction" then
		tags[#tags + 1] = "remote"
	end
	if obj:IsA("LuaSourceContainer") then
		tags[#tags + 1] = "script"
		if obj:IsA("BaseScript") then props.Disabled = obj.Disabled end
	end
	if class == "ProximityPrompt" or class == "ClickDetector" or class == "DragDetector"
		or class == "Seat" or class == "VehicleSeat" or class == "TouchTransmitter" then
		tags[#tags + 1] = "interaksi"
	end
	if class == "Tool" or class == "Accessory" or class == "HopperBin" then tags[#tags + 1] = "item" end
	if obj:IsA("GuiObject") or obj:IsA("LayerCollector") then tags[#tags + 1] = "gui" end
	if obj:IsA("Sound") or class == "SoundGroup" then tags[#tags + 1] = "audio" end
	if obj:IsA("Animation") or class == "Animator" or class == "AnimationController" then tags[#tags + 1] = "anim" end
	if obj:IsA("ValueBase") or class == "Configuration" then tags[#tags + 1] = "value" end
	if obj:IsA("ParticleEmitter") or obj:IsA("Beam") or obj:IsA("Trail") or obj:IsA("Light")
		or obj:IsA("PostEffect") or class == "Fire" or class == "Smoke" or class == "Sparkles"
		or class == "Highlight" or class == "Explosion" then
		tags[#tags + 1] = "fx"
	end
	local kw = LIVE.kw[rec.name]
	if kw == nil then
		kw = false
		local lname = string.lower(rec.name)
		for _, k in ipairs(KEYWORDS) do
			if string.find(lname, k, 1, true) then kw = k; break end
		end
		LIVE.kw[rec.name] = kw
	end
	if kw then
		tags[#tags + 1] = "kunci"
		props.Keyword = kw
	end

	if isPart then
		props.Size = fmtV3(obj.Size)
		props.Position = fmtV3(obj.Position)
		props.Anchored = obj.Anchored
		props.CanCollide = obj.CanCollide
		props.Transparency = clean(obj.Transparency)
		props.Material = obj.Material.Name
		props.Color = fmtColor(obj.Color)
		if obj:IsA("MeshPart") then props.MeshId = clean(obj.MeshId) end
	elseif isModel then
		props.PrimaryPart = obj.PrimaryPart and obj.PrimaryPart.Name or nil
	end
	if class == "Humanoid" then
		props.Health, props.MaxHealth = clean(obj.Health), clean(obj.MaxHealth)
		props.WalkSpeed = clean(obj.WalkSpeed)
		props.RigType = obj.RigType.Name
	elseif obj:IsA("Animation") then
		props.AnimationId = clean(obj.AnimationId)
	elseif obj:IsA("Sound") then
		props.SoundId, props.Volume, props.Looped = clean(obj.SoundId), clean(obj.Volume), obj.Looped
		props.TimeLength = clean(obj.TimeLength)
	elseif class == "ObjectValue" then
		props.Value = obj.Value and clean(obj.Value:GetFullName()) or "nil"
	elseif obj:IsA("ValueBase") then
		props.Value = clean(obj.Value)
	elseif class == "ProximityPrompt" then
		props.ActionText, props.ObjectText = clean(obj.ActionText), clean(obj.ObjectText)
		props.HoldDuration, props.MaxActivationDistance = clean(obj.HoldDuration), clean(obj.MaxActivationDistance)
		props.Enabled = obj.Enabled
	elseif class == "ClickDetector" then
		props.MaxActivationDistance = clean(obj.MaxActivationDistance)
	elseif class == "Tool" then
		props.ToolTip, props.CanBeDropped, props.RequiresHandle = clean(obj.ToolTip), obj.CanBeDropped, obj.RequiresHandle
	elseif obj:IsA("TextLabel") or obj:IsA("TextButton") or obj:IsA("TextBox") then
		-- dipotong lalu dibersihkan: memotong di tengah karakter UTF-8 dulu bikin JSON error
		props.Text = safeStr(string.sub(obj.Text, 1, 120))
		props.Visible = obj.Visible
	elseif obj:IsA("GuiObject") then
		props.Visible = obj.Visible
	end

	if isModel then
		local okp, pv = pcall(obj.GetPivot, obj)
		if okp then props.Pivot = fmtV3(pv.Position) end
	end
	local extra = LIVE.extra[class]
	if extra then
		for _, pn in ipairs(extra) do
			local okv, v = pcall(LIVE.getprop, obj, pn)
			if okv and v ~= nil then
				if typeof(v) == "Instance" then props[pn] = clean(v:GetFullName()) else props[pn] = clean(v) end
			end
		end
	end
	if next(props) then rec.props = props end
end

local function describe(obj, key, source, depth, nKids)
	local rec = { name = obj.Name, class = obj.ClassName, key = key, source = source,
		depth = depth, kids = nKids, tags = {}, v = LIVE.dv }
	pcall(fill, obj, rec, source)
	return rec
end

local function collectEnvironment()
	local env = {}
	local L = game:GetService("Lighting")
	for _, p in ipairs({ "ClockTime", "Brightness", "Ambient", "OutdoorAmbient", "FogStart", "FogEnd",
		"FogColor", "GlobalShadows", "Technology" }) do
		env["Lighting." .. p] = safe(function() return clean(L[p]) end)
	end
	local T = workspace:FindFirstChildOfClass("Terrain")
	if T then
		for _, p in ipairs({ "WaterColor", "WaterTransparency", "WaterWaveSize", "MaxExtents" }) do
			env["Terrain." .. p] = safe(function() return clean(T[p]) end)
		end
	end
	env["Workspace.Gravity"] = safe(function() return clean(workspace.Gravity) end)
	env["Workspace.StreamingEnabled"] = safe(function() return workspace.StreamingEnabled end)
	env["Game.PlaceId"] = game.PlaceId
	env["Game.GameId"] = game.GameId
	return env
end

local function runScan(onProgress, budget)
	local out, n = {}, 0
	local upgraded = {}
	local lastYield = os.clock()
	local walkKids

	local function walk(obj, key, source, depth)
		if obj == gui then return end
		if source == "Players" and SPECIAL[obj.Name] and obj.Parent == LP then return end -- sudah punya root sendiri
		local cn = obj.ClassName
		if cn == "Model" or cn == "Actor" then
			local pl = Players:GetPlayerFromCharacter(obj)
			if pl and pl ~= LP then return end -- privasi pemain lain
		end
		local ok, kids = pcall(obj.GetChildren, obj)
		if not ok then kids = {} end
		-- objek yang sudah ada di database TIDAK dibaca ulang (hemat CPU)
		local known = index[key]
		if not known then
			out[#out + 1] = describe(obj, key, source, depth, #kids)
		elseif known.v ~= LIVE.dv then
			local nr = describe(obj, key, source, depth, #kids)
			known.name, known.class, known.kids, known.tags = nr.name, nr.class, nr.kids, nr.tags
			known.props, known.attributes, known.cstags, known.v = nr.props, nr.attributes, nr.cstags, nr.v
			upgraded[#upgraded + 1] = known
		end
		n = n + 1
		if n % 500 == 0 then onProgress(n) end
		local b = budget
		if lastDt > 0.07 then b = budget * 0.5 end -- FPS rendah -> kerja lebih pelan
		if os.clock() - lastYield > b then
			task.wait()
			lastYield = os.clock()
		end
		if depth < 200 and #kids > 0 then walkKids(kids, key, source, depth + 1) end
	end

	function walkKids(kids, parentKey, source, depth)
		local names, dup = {}, false
		for i = 1, #kids do
			local nm = kids[i].Name
			if names[nm] then dup = true; break end
			names[nm] = true
		end
		local seen
		if dup then
			pcall(table.sort, kids, lessInst)
			seen = {}
		end
		for i = 1, #kids do
			local ch = kids[i]
			local nm = ch.Name
			local seg = nm
			if dup then
				local c = (seen[nm] or 0) + 1
				seen[nm] = c
				if c > 1 then seg = nm .. DUP .. c end
			end
			walk(ch, parentKey .. SEP .. seg, source, depth)
		end
	end

	local list = {}
	for _, r in ipairs(ROOTS) do table.insert(list, r) end
	if includeNil then table.insert(list, "NilInstances") end

	for _, rootName in ipairs(list) do
		local kids, cls
		if rootName == "NilInstances" then
			kids = {}
			for _, i in ipairs(safe(function() return getnilinstances() end, {})) do
				if typeof(i) == "Instance" then kids[#kids + 1] = i end
			end
			cls = "NilInstances"
		else
			local root = getRoot(rootName)
			if root then
				kids = safe(function() return root:GetChildren() end, {})
				cls = root.ClassName
			end
		end
		if kids then
			if not index[rootName] then
				out[#out + 1] = { name = rootName, class = cls, key = rootName, source = rootName,
					depth = 0, kids = #kids, tags = {} }
			end
			walkKids(kids, rootName, rootName, 1)
		end
	end
	return out, collectEnvironment(), upgraded
end

------------------------------------------------------------------ database per game (append-only, JSON per baris)
local canPersist = (type(writefile) == "function") and (type(readfile) == "function") and (type(isfile) == "function")
local hasAppend = type(appendfile) == "function"
local pending, dbBusy, fullDirty = {}, false, false

local function metaLine()
	return HttpService:JSONEncode({ _meta = true, session = session, game = GAME_KEY, name = safeStr(game.Name),
		ver = VERSION, t = os.time() })
end

-- pilih lokasi file yang benar-benar bisa ditulis (beberapa executor tidak mendukung folder)
local function initPath()
	if not canPersist then return end
	if type(makefolder) == "function" then
		local exists = false
		if type(isfolder) == "function" then exists = safe(function() return isfolder(FOLDER) end, false) end
		if not exists then pcall(makefolder, FOLDER) end
	end
	local function usable(path)
		local ok, exists = pcall(isfile, path)
		if not ok then return false end
		if exists then return true end
		return (pcall(writefile, path, metaLine() .. "\n"))
	end
	if usable(DB_FILE) then return end
	DB_FILE = "DRAXX_game_" .. GAME_KEY .. ".jsonl"
	if usable(DB_FILE) then
		dbMsg = "Folder tidak bisa dibuat, file disimpan di workspace: " .. DB_FILE
		return
	end
	canPersist = false
	dbMsg = "Executor tidak bisa menulis file. Data hanya hidup selama sesi ini."
end
initPath()

local function flushDB()
	if not canPersist or dbBusy then return end
	if not hasAppend then
		if #pending > 0 then fullDirty = true; pending = {} end
		return
	end
	if #pending == 0 then return end
	dbBusy = true
	task.spawn(function()
		local ok, err = pcall(function()
			while #pending > 0 do
				local batch = pending
				pending = {}
				for i = 1, #batch, 100 do
					local parts = {}
					for j = i, math.min(i + 99, #batch) do
						local s = encodeLine(batch[j]) -- satu record rusak dilewati, tidak menggagalkan yang lain
						if s then parts[#parts + 1] = s end
					end
					if #parts > 0 then
						local s = table.concat(parts, "\n") .. "\n"
						appendfile(DB_FILE, s)
						fileBytes = fileBytes + #s
					end
					task.wait()
				end
			end
		end)
		dbBusy = false
		if ok then
			if string.find(dbMsg, "^Simpan") then dbMsg = "" end
		else
			dbMsg = "Simpan gagal (akan dicoba ulang): " .. tostring(err)
			fullDirty = true -- compaction menulis ulang SEMUA dari memori
			if setStatus then setStatus(dbMsg, "bad") end
		end
		if ok and #pending > 0 then flushDB() end
	end)
end

local function compactDB(done)
	if not canPersist then
		if done then done(false, "Executor tidak punya file API") end
		return
	end
	if dbBusy then
		if done then done(false, "DB sedang sibuk, coba lagi") end
		return
	end
	dbBusy = true
	task.spawn(function()
		local ok, err = pcall(function()
			local snapshot = table.move(records, 1, #records, 1, {})
			pending = {}
			local head = metaLine() .. "\n"
			local chunks, bytes = { head }, #head
			for i = 1, #snapshot, 200 do
				local parts = {}
				for j = i, math.min(i + 199, #snapshot) do
					local s = encodeLine(snapshot[j])
					if s then parts[#parts + 1] = s end
				end
				if #parts > 0 then
					local s = table.concat(parts, "\n") .. "\n"
					chunks[#chunks + 1] = s
					bytes = bytes + #s
				end
				setProgress(i / math.max(1, #snapshot))
				task.wait()
			end
			writefile(DB_FILE, table.concat(chunks)) -- satu kali tulis: file tidak pernah setengah jadi
			fileBytes = bytes
			fullDirty = false
		end)
		dbBusy = false
		setProgress(0)
		if ok then
			if string.find(dbMsg, "^Simpan") then dbMsg = "" end
		else
			dbMsg = "Simpan penuh gagal: " .. tostring(err)
		end
		if done then done(ok, err) end
		flushDB()
	end)
end

local function appendMeta()
	if not canPersist then return end
	pending[#pending + 1] = metaLine()
	flushDB()
end

-- return: jumlah record yang dimuat
local function loadDB(onProgress)
	if not canPersist then return 0 end
	local okr, content = pcall(readfile, DB_FILE)
	if not okr or type(content) ~= "string" then
		pcall(writefile, DB_FILE, metaLine() .. "\n")
		fileBytes = 0
		return 0
	end
	fileBytes = #content
	local map, lines, bad, meta = {}, 0, 0, nil
	local tSlice = os.clock()
	for line in string.gmatch(content, "[^\n]+") do
		lines = lines + 1
		local ok, obj = pcall(HttpService.JSONDecode, HttpService, line)
		if ok and type(obj) == "table" then
			if obj._meta then
				meta = obj
			elseif obj.key and obj.name and obj.class then
				obj.tags = obj.tags or {}
				map[obj.key] = obj
			else
				bad = bad + 1
			end
		else
			bad = bad + 1
		end
		if os.clock() - tSlice > 0.008 then
			onProgress(lines)
			task.wait()
			tSlice = os.clock()
		end
	end
	content = nil
	local arr = {}
	for _, r in pairs(map) do arr[#arr + 1] = r end
	table.sort(arr, function(a, b) return a.key < b.key end)
	records, index = arr, map
	if meta then session = (tonumber(meta.session) or 0) + 1 end
	if lines > #arr * 1.5 + 2000 or bad > 0 then fullDirty = true end
	return #arr
end

------------------------------------------------------------------ merge hasil scan ke database
local function reindex()
	counts, tagCounts = {}, {}
	for _, r in ipairs(records) do
		counts[r.class] = (counts[r.class] or 0) + 1
		for _, t in ipairs(r.tags or {}) do tagCounts[t] = (tagCounts[t] or 0) + 1 end
		if r.s == session then tagCounts.new = (tagCounts.new or 0) + 1 end
	end
end

local function applyScan(newRecs, env, live, upgraded)
	local adds = {}
	for _, nr in ipairs(newRecs) do
		if not index[nr.key] then
			nr.s, nr.t = session, os.time()
			index[nr.key] = nr
			adds[#adds + 1] = nr
		end
	end
	if #adds > 0 then
		table.sort(adds, function(a, b) return a.key < b.key end)
		if #adds <= 300 then
			for _, r in ipairs(adds) do -- sisip kecil: binary search
				local lo, hi = 1, #records + 1
				while lo < hi do
					local mid = math.floor((lo + hi) / 2)
					if records[mid].key < r.key then lo = mid + 1 else hi = mid end
				end
				table.insert(records, lo, r)
			end
		else
			local merged, i, j = {}, 1, 1
			local ra, rb = #records, #adds
			while i <= ra and j <= rb do
				if records[i].key <= adds[j].key then
					merged[#merged + 1] = records[i]; i = i + 1
				else
					merged[#merged + 1] = adds[j]; j = j + 1
				end
			end
			while i <= ra do merged[#merged + 1] = records[i]; i = i + 1 end
			while j <= rb do merged[#merged + 1] = adds[j]; j = j + 1 end
			records = merged
		end
		for _, r in ipairs(adds) do
			counts[r.class] = (counts[r.class] or 0) + 1
			for _, t in ipairs(r.tags or {}) do tagCounts[t] = (tagCounts[t] or 0) + 1 end
			tagCounts.new = (tagCounts.new or 0) + 1
			pending[#pending + 1] = r
		end
		flushDB()
	end
	if upgraded and #upgraded > 0 then
		for _, r in ipairs(upgraded) do pending[#pending + 1] = r end
		flushDB()
		reindex()
	end
	if not live then
		environment = env
		scanNo = scanNo + 1
		lastAdded = #adds
	end
	sessionNew = sessionNew + #adds
	return #adds
end

------------------------------------------------------------------ LIVE: catat objek baru saat muncul (tanpa scan ulang)
do -- BLOCK
	local ROOT_SET = {}
	for _, r in ipairs(ROOTS) do
		if r ~= "CoreGui" and r ~= "Character" and not SPECIAL[r] then ROOT_SET[r] = true end
	end
	local qi, qt, qh = {}, {}, 1
	local conns, slots = {}, {}

	local function isOtherChar(inst)
		local m = inst
		while m and m ~= game do
			if m:IsA("Model") then
				local pl = Players:GetPlayerFromCharacter(m)
				if pl and pl ~= LP then return true end
			end
			m = m.Parent
		end
		return false
	end

	local function knownSlots(cand, batchKeys)
		local k = slots[cand]
		if k then return k end
		k = 0
		if index[cand] or batchKeys[cand] then
			k = 1
			while index[cand .. DUP .. (k + 1)] do k = k + 1 end
		end
		slots[cand] = k
		return k
	end

	local function sibCount(parent, name, sibCache)
		local c = sibCache[parent]
		if c == nil then
			local ch = parent:GetChildren()
			if #ch > 4000 then
				c = false -- terlalu besar: biar SCAN berkala yang menangani
			else
				c = {}
				for i = 1, #ch do
					local nm = ch[i].Name
					c[nm] = (c[nm] or 0) + 1
				end
			end
			sibCache[parent] = c
		end
		if c then return c[name] or 0 end
		return nil
	end

	local function addOne(inst, out, batchKeys, sibCache)
		if LIVE.key[inst] then return end
		if gui and (inst == gui or inst:IsDescendantOf(gui)) then return end
		local chain, cur, rootName, rootIdx = {}, inst, nil, nil
		while cur and cur ~= game do
			chain[#chain + 1] = cur
			if not rootName and cur.Parent == LP and SPECIAL[cur.Name] then
				rootName, rootIdx = cur.Name, #chain -- PlayerGui / Backpack / PlayerScripts / StarterGear
			end
			cur = cur.Parent
		end
		if cur ~= game then return end
		local svc = chain[#chain]
		if not ROOT_SET[svc.Name] then return end
		if isOtherChar(inst) then return end

		local top, source, key, baseInst = #chain, svc.Name, svc.Name, svc
		if rootName then top, source, key, baseInst = rootIdx, rootName, rootName, chain[rootIdx] end
		if not LIVE.key[baseInst] then
			LIVE.key[baseInst] = key
			if not index[key] and not batchKeys[key] then
				batchKeys[key] = true
				out[#out + 1] = { name = key, class = baseInst.ClassName, key = key, source = source, depth = 0,
					kids = safe(function() return #baseInst:GetChildren() end, 0), tags = {} }
			end
		end
		for i = top - 1, 1, -1 do
			local o = chain[i]
			local pre = LIVE.key[o]
			if pre then
				key = pre
			else
				local cand = key .. SEP .. o.Name
				local isNew = false
				if o == inst then
					local k = knownSlots(cand, batchKeys)
					if k == 0 then
						isNew = true
						slots[cand] = 1
					else
						local n = sibCount(o.Parent, o.Name, sibCache)
						if n and n > k then
							slots[cand] = k + 1
							cand = cand .. DUP .. (k + 1)
							isNew = true
						else
							return -- sudah tercatat
						end
					end
				else
					isNew = not (index[cand] or batchKeys[cand])
				end
				key = cand
				if isNew then
					batchKeys[key] = true
					out[#out + 1] = describe(o, key, source, top - i,
						safe(function() return #o:GetChildren() end, 0))
				end
				LIVE.key[o] = key
			end
		end
	end

	local function step()
		local out, batchKeys, sibCache = {}, {}, {}
		local t0 = os.clock()
		while qh <= #qi do
			if os.clock() - qt[qh] < 1.0 then break end -- tunggu 1 dtk: buang objek sekejap (peluru, efek)
			local inst = qi[qh]
			qi[qh], qt[qh] = false, false
			qh = qh + 1
			if inst then pcall(addOne, inst, out, batchKeys, sibCache) end
			if os.clock() - t0 > 0.003 then break end
		end
		if qh > 2000 and qh > #qi / 2 then
			qi = table.move(qi, qh, #qi, 1, {})
			qt = table.move(qt, qh, #qt, 1, {})
			qh = 1
		end
		if #out > 0 then
			LIVE.hook(applyScan(out, environment, true))
		end
	end

	for name in pairs(ROOT_SET) do
		local svc = getRoot(name)
		if svc then
			table.insert(conns, svc.DescendantAdded:Connect(function(d)
				if not LIVE.on then return end
				if #qi - qh > 30000 then return end
				if gui and (d == gui or d:IsDescendantOf(gui)) then return end
				qi[#qi + 1] = d
				qt[#qt + 1] = os.clock()
			end))
		end
	end
	LIVE.stop = function()
		for _, c in ipairs(conns) do c:Disconnect() end
		conns = {}
	end
	task.spawn(function()
		while true do
			local backlog = #qi - qh > 200
			task.wait(backlog and 0 or 0.5)
			if gui and not gui.Parent then break end
			if LIVE.on and not loading then pcall(step) end
		end
	end)
end -- BLOCK

------------------------------------------------------------------ UI base
local BG = Color3.fromRGB(11, 14, 23)
local PANEL = Color3.fromRGB(19, 25, 40)
local PANEL2 = Color3.fromRGB(30, 39, 60)
local LINE = Color3.fromRGB(48, 62, 92)
local ACCENT = Color3.fromRGB(0, 140, 255)
local ACCENT2 = Color3.fromRGB(0, 215, 190)
local TEXT = Color3.fromRGB(232, 240, 255)
local MUTED = Color3.fromRGB(125, 140, 170)
local OK = Color3.fromRGB(90, 225, 150)
local WARN = Color3.fromRGB(255, 195, 80)
local BAD = Color3.fromRGB(255, 100, 110)

local CHIP_COLOR = { all = ACCENT, new = OK }
for k, v in pairs(CAT_COLOR) do CHIP_COLOR[k] = v end

do
	local hui = safe(function() return gethui and gethui() end)
	for _, p in ipairs({ PlayerGui, hui }) do
		local old = p and p:FindFirstChild("DRAXX_Inspector")
		if old then old:Destroy() end
	end
end

gui = Instance.new("ScreenGui")
gui.Name = "DRAXX_Inspector"
gui.ResetOnSpawn = false
gui.ZIndexBehavior = Enum.ZIndexBehavior.Sibling
gui.DisplayOrder = 50
gui.Parent = PlayerGui

local function make(class, props, parent, radius)
	local o = Instance.new(class)
	for k, v in pairs(props) do o[k] = v end
	if o:IsA("GuiObject") then
		o.BorderSizePixel = 0
		if radius ~= 0 then
			local c = Instance.new("UICorner")
			c.CornerRadius = UDim.new(0, radius or 8)
			c.Parent = o
		end
	end
	o.Parent = parent
	return o
end

local function card(props, parent, radius)
	local f = make("Frame", props, parent, radius or 10)
	make("UIStroke", { Color = LINE, Thickness = 1, Transparency = 0.45, ApplyStrokeMode = Enum.ApplyStrokeMode.Border }, f)
	return f
end

local function button(text, pos, size, parent, primary)
	local b = make("TextButton", { Text = text, Position = pos, Size = size,
		BackgroundColor3 = primary and Color3.new(1, 1, 1) or PANEL2, TextColor3 = TEXT,
		Font = Enum.Font.GothamBold, TextSize = 11, AutoButtonColor = true }, parent)
	if primary then
		make("UIGradient", { Color = ColorSequence.new(ACCENT, Color3.fromRGB(0, 190, 215)), Rotation = 0 }, b)
	else
		make("UIStroke", { Color = LINE, Thickness = 1, Transparency = 0.6, ApplyStrokeMode = Enum.ApplyStrokeMode.Border }, b)
	end
	return b
end

local function label(text, pos, size, parent, color, font, tsize)
	return make("TextLabel", { Text = text, Position = pos, Size = size, BackgroundTransparency = 1,
		TextColor3 = color or TEXT, Font = font or Enum.Font.Gotham, TextSize = tsize or 11,
		TextXAlignment = Enum.TextXAlignment.Left, RichText = true }, parent, 0)
end

local function styleToggle(btn, on, text)
	btn.Text = text
	btn.BackgroundColor3 = on and ACCENT2 or PANEL2
	btn.TextColor3 = on and BG or TEXT
end

local function makeDraggable(handle, target)
	local drag, dragStart, startPos
	handle.InputBegan:Connect(function(i)
		if i.UserInputType == Enum.UserInputType.Touch or i.UserInputType == Enum.UserInputType.MouseButton1 then
			drag, dragStart, startPos = i, i.Position, target.Position
		end
	end)
	local c1 = UIS.InputChanged:Connect(function(i)
		if drag and (i == drag or i.UserInputType == Enum.UserInputType.MouseMovement
			or i.UserInputType == Enum.UserInputType.Touch) then
			local d = i.Position - dragStart
			target.Position = UDim2.new(startPos.X.Scale, startPos.X.Offset + d.X, startPos.Y.Scale, startPos.Y.Offset + d.Y)
		end
	end)
	local c2 = UIS.InputEnded:Connect(function(i)
		if drag and (i == drag or i.UserInputType == Enum.UserInputType.MouseButton1
			or i.UserInputType == Enum.UserInputType.Touch) then drag = nil end
	end)
	gui.Destroying:Connect(function() c1:Disconnect(); c2:Disconnect() end)
end

local W, H = 560, 364
local main = make("Frame", { AnchorPoint = Vector2.new(0.5, 0.5), Position = UDim2.fromScale(0.5, 0.5),
	Size = UDim2.fromOffset(W, H), BackgroundColor3 = BG }, gui, 14)
make("UIStroke", { Color = ACCENT, Thickness = 1.5, Transparency = 0.3 }, main)
do
	local scale = make("UIScale", {}, main)
	local cam = workspace.CurrentCamera
	local view = cam and cam.ViewportSize or Vector2.new(1280, 720)
	if view.X < 200 or view.Y < 200 then view = Vector2.new(1280, 720) end
	scale.Scale = math.clamp(math.min(1, (view.X - 16) / W, (view.Y - 24) / H), 0.45, 1)
end

-- header
local header = make("Frame", { Size = UDim2.new(1, 0, 0, 42), BackgroundColor3 = PANEL, Active = true }, main, 14)
make("Frame", { Size = UDim2.new(1, 0, 0, 14), Position = UDim2.new(0, 0, 1, -14), BackgroundColor3 = PANEL }, header, 0)
do
	local accentLine = make("Frame", { Size = UDim2.new(1, 0, 0, 2), Position = UDim2.new(0, 0, 1, -2),
		BackgroundColor3 = Color3.new(1, 1, 1) }, header, 0)
	make("UIGradient", { Color = ColorSequence.new(ACCENT, ACCENT2) }, accentLine)
	local badge = make("TextLabel", { Text = "D", Position = UDim2.fromOffset(8, 6), Size = UDim2.fromOffset(30, 30),
		BackgroundColor3 = Color3.new(1, 1, 1), TextColor3 = Color3.new(1, 1, 1), Font = Enum.Font.GothamBlack,
		TextSize = 18 }, header, 8)
	make("UIGradient", { Color = ColorSequence.new(ACCENT, ACCENT2), Rotation = 45 }, badge)
	label('<b>DRAXX</b> <font color="#7f8fb0">MAP INSPECTOR v' .. VERSION .. "</font>",
		UDim2.fromOffset(46, 3), UDim2.fromOffset(300, 18), header, TEXT, Enum.Font.GothamBold, 13)
end
local subLbl = label("", UDim2.fromOffset(46, 21), UDim2.fromOffset(330, 16), header, MUTED, Enum.Font.Gotham, 10)
subLbl.TextTruncate = Enum.TextTruncate.AtEnd
local autoPill = button("AUTO: OFF", UDim2.new(1, -176, 0, 8), UDim2.fromOffset(84, 26), header)
local minimize = button("-", UDim2.new(1, -86, 0, 8), UDim2.fromOffset(36, 26), header)
local closeX = button("X", UDim2.new(1, -46, 0, 8), UDim2.fromOffset(36, 26), header)
closeX.BackgroundColor3 = Color3.fromRGB(150, 45, 60)
makeDraggable(header, main)

-- footer
local progFill
do
	local progBg = make("Frame", { Position = UDim2.new(0, 8, 0, 332), Size = UDim2.new(1, -16, 0, 3),
		BackgroundColor3 = PANEL2 }, main, 2)
	progFill = make("Frame", { Size = UDim2.fromScale(0, 1), BackgroundColor3 = ACCENT2 }, progBg, 2)
end
local status = label("Memuat...", UDim2.fromOffset(10, 337), UDim2.new(1, -20, 0, 22), main, MUTED)
status.TextTruncate = Enum.TextTruncate.AtEnd

setStatus = function(text, kind)
	status.Text = text
	status.TextColor3 = (kind == "bad" and BAD) or (kind == "ok" and OK) or (kind == "warn" and WARN) or MUTED
end
setProgress = function(r) progFill.Size = UDim2.fromScale(math.clamp(r, 0, 1), 1) end

local toastLbl = make("TextLabel", { AnchorPoint = Vector2.new(0.5, 1), Position = UDim2.new(0.5, 0, 1, -42),
	Size = UDim2.fromOffset(300, 26), BackgroundColor3 = PANEL2, TextColor3 = TEXT, Font = Enum.Font.GothamBold,
	TextSize = 11, Visible = false, ZIndex = 60, RichText = true }, main, 13)
make("UIStroke", { Color = ACCENT2, Thickness = 1, Transparency = 0.3 }, toastLbl)
local toastToken = 0
toast = function(text, color)
	toastToken = toastToken + 1
	local mine = toastToken
	toastLbl.Text = text
	toastLbl.TextColor3 = color or TEXT
	toastLbl.Visible = main.Visible
	task.delay(2.4, function() if mine == toastToken then toastLbl.Visible = false end end)
end

-- nav
local navBox = card({ Position = UDim2.fromOffset(8, 47), Size = UDim2.fromOffset(544, 26), BackgroundColor3 = PANEL }, main, 8)
local content = make("Frame", { Position = UDim2.fromOffset(8, 76), Size = UDim2.fromOffset(544, 252),
	BackgroundTransparency = 1 }, main, 0)
local explore = make("Frame", { Size = UDim2.fromScale(1, 1), BackgroundTransparency = 1 }, content, 0)
local scriptPage = make("Frame", { Size = UDim2.fromScale(1, 1), BackgroundTransparency = 1, Visible = false }, content, 0)
local dataPage = make("Frame", { Size = UDim2.fromScale(1, 1), BackgroundTransparency = 1, Visible = false }, content, 0)
local pages = { explore, scriptPage, dataPage }
local navNames = { "OBJEK", "SCRIPT VIEWER", "DATA & FILE" }
local navBtns = {}
local function showPage(idx)
	for i, p in ipairs(pages) do
		p.Visible = (i == idx)
		navBtns[i].BackgroundTransparency = (i == idx) and 0 or 1
		navBtns[i].BackgroundColor3 = ACCENT
		navBtns[i].TextColor3 = (i == idx) and TEXT or MUTED
	end
end
for i, nm in ipairs(navNames) do
	navBtns[i] = make("TextButton", { Text = nm, Position = UDim2.fromOffset(2 + (i - 1) * 180, 2),
		Size = UDim2.fromOffset(178, 22), BackgroundColor3 = ACCENT, BackgroundTransparency = 1, TextColor3 = MUTED,
		Font = Enum.Font.GothamBold, TextSize = 11, AutoButtonColor = false }, navBox, 6)
	navBtns[i].Activated:Connect(function() showPage(i) end)
end

do -- BLOCK
------------------------------------------------------------------ SCRIPT VIEWER (statis, tidak menjalankan apa pun)
local CODE_PAGE = 150
local MAX_FETCH = 1500000
local urlBox = make("TextBox", { PlaceholderText = "Tempel link script (raw / github / pastebin)...", Text = "",
	ClearTextOnFocus = false, Position = UDim2.fromOffset(0, 0), Size = UDim2.fromOffset(336, 28),
	BackgroundColor3 = PANEL, PlaceholderColor3 = MUTED, TextColor3 = TEXT, Font = Enum.Font.Code, TextSize = 11,
	TextXAlignment = Enum.TextXAlignment.Left, TextTruncate = Enum.TextTruncate.AtEnd }, scriptPage)
make("UIPadding", { PaddingLeft = UDim.new(0, 10) }, urlBox)
make("UIStroke", { Color = LINE, Thickness = 1, Transparency = 0.5 }, urlBox)
local fetchBtn = button("AMBIL", UDim2.fromOffset(340, 0), UDim2.fromOffset(96, 28), scriptPage, true)
local pasteBtn = button("TEMPEL CLIPBOARD", UDim2.fromOffset(440, 0), UDim2.fromOffset(104, 28), scriptPage)
pasteBtn.TextSize = 9
local modeAnalisis = button("ANALISIS", UDim2.fromOffset(0, 32), UDim2.fromOffset(78, 26), scriptPage)
local modeKode = button("KODE", UDim2.fromOffset(82, 32), UDim2.fromOffset(60, 26), scriptPage)
local copyRep = button("LAPORAN", UDim2.fromOffset(146, 32), UDim2.fromOffset(66, 26), scriptPage)
local copyCode = button("SALIN KODE", UDim2.fromOffset(216, 32), UDim2.fromOffset(78, 26), scriptPage)
local findBox = make("TextBox", { PlaceholderText = "cari di kode (Enter)", Text = "", ClearTextOnFocus = false,
	Position = UDim2.fromOffset(298, 32), Size = UDim2.fromOffset(140, 26), BackgroundColor3 = PANEL,
	PlaceholderColor3 = MUTED, TextColor3 = TEXT, Font = Enum.Font.Code, TextSize = 10,
	TextXAlignment = Enum.TextXAlignment.Left }, scriptPage)
make("UIPadding", { PaddingLeft = UDim.new(0, 8) }, findBox)
make("UIStroke", { Color = LINE, Thickness = 1, Transparency = 0.5 }, findBox)
local prevCode = button("<", UDim2.fromOffset(442, 32), UDim2.fromOffset(48, 26), scriptPage)
local nextCode = button(">", UDim2.fromOffset(494, 32), UDim2.fromOffset(50, 26), scriptPage)

local viewer = card({ Position = UDim2.fromOffset(0, 62), Size = UDim2.fromOffset(544, 190), BackgroundColor3 = PANEL }, scriptPage, 10)
local codeScroll = make("ScrollingFrame", { Size = UDim2.fromScale(1, 1), BackgroundTransparency = 1, ScrollBarThickness = 4,
	ScrollBarImageColor3 = ACCENT, Visible = false, AutomaticCanvasSize = Enum.AutomaticSize.Y, CanvasSize = UDim2.new() }, viewer, 10)
local codeLabel = make("TextLabel", { Size = UDim2.new(1, -10, 0, 0), Position = UDim2.fromOffset(6, 4),
	AutomaticSize = Enum.AutomaticSize.Y, BackgroundTransparency = 1, TextColor3 = TEXT, Font = Enum.Font.Code,
	TextSize = 11, TextWrapped = true, Text = "", TextXAlignment = Enum.TextXAlignment.Left,
	TextYAlignment = Enum.TextYAlignment.Top }, codeScroll, 0)
local reportScroll = make("ScrollingFrame", { Size = UDim2.fromScale(1, 1), BackgroundTransparency = 1, ScrollBarThickness = 4,
	ScrollBarImageColor3 = ACCENT, AutomaticCanvasSize = Enum.AutomaticSize.Y, CanvasSize = UDim2.new() }, viewer, 10)
make("UIListLayout", { Padding = UDim.new(0, 3), SortOrder = Enum.SortOrder.LayoutOrder }, reportScroll)
make("UIPadding", { PaddingLeft = UDim.new(0, 5), PaddingTop = UDim.new(0, 5), PaddingBottom = UDim.new(0, 5) }, reportScroll)

local S = { src = nil, lines = {}, mode = "analisis", page = 1, hl = nil, report = nil, busy = false }

local function splitLines(s)
	s = string.gsub(string.gsub(s, "\r\n", "\n"), "\r", "\n")
	local out = {}
	for l in string.gmatch(s .. "\n", "(.-)\n") do out[#out + 1] = l end
	return out
end

-- hapus komentar tanpa menggeser nomor baris
local function stripComments(src)
	local out, i, n = {}, 1, #src
	while i <= n do
		local s = string.find(src, "[\"'%-%[]", i)
		if not s then out[#out + 1] = string.sub(src, i); break end
		if s > i then out[#out + 1] = string.sub(src, i, s - 1) end
		i = s
		local c = string.sub(src, i, i)
		if c == '"' or c == "'" then
			local j = i + 1
			while j <= n do
				local d = string.sub(src, j, j)
				if d == "\\" then j = j + 2
				elseif d == c or d == "\n" then break
				else j = j + 1 end
			end
			out[#out + 1] = string.sub(src, i, j)
			i = j + 1
		elseif c == "-" then
			if string.sub(src, i, i + 1) == "--" then
				local eq = string.match(src, "^%-%-%[(=*)%[", i)
				if eq then
					local _, e = string.find(src, "]" .. eq .. "]", i, true)
					e = e or n
					out[#out + 1] = (string.gsub(string.sub(src, i, e), "[^\n]", " "))
					i = e + 1
				else
					i = string.find(src, "\n", i, true) or (n + 1)
				end
			else
				out[#out + 1] = "-"
				i = i + 1
			end
		else
			local eq = string.match(src, "^%[(=*)%[", i)
			if eq then
				local _, e = string.find(src, "]" .. eq .. "]", i, true)
				e = e or n
				out[#out + 1] = string.sub(src, i, e)
				i = e + 1
			else
				out[#out + 1] = "["
				i = i + 1
			end
		end
	end
	return table.concat(out)
end

local SEC_ORDER = { "ringkas", "risiko", "url", "fungsi", "event", "remote", "layanan", "akses", "input", "global", "ui" }
local SEC_TITLE = {
	ringkas = "RINGKASAN CARA KERJA", risiko = "YANG PERLU DIWASPADAI", url = "URL (ketuk untuk buka)",
	fungsi = "PETA FUNGSI (ketuk = lompat ke kode)", event = "PEMICU / EVENT / LOOP", remote = "KOMUNIKASI KE SERVER (REMOTE)",
	layanan = "SERVICE YANG DIPAKAI", akses = "OBJEK YANG DIAKSES / DIBUAT", input = "INPUT / TOMBOL",
	global = "VARIABEL GLOBAL / SETTING", ui = "PUSTAKA UI",
}
local SEV_RANK = { TINGGI = 1, SEDANG = 2, INFO = 3 }
local SEV_COLOR = { TINGGI = "#ff6470", SEDANG = "#ffc350", INFO = "#6fb8ff" }

local RISKS = {
	{ "loadstring", "SEDANG", "Menjalankan kode dari string/URL (loadstring) - cek sumbernya" },
	{ "webhooks", "TINGGI", "Mengirim ke Discord webhook - bisa dipakai membocorkan data" },
	{ "roblosecurity", "TINGGI", "Menyentuh cookie sesi Roblox" },
	{ "queue_on_teleport", "SEDANG", "Menjalankan kode lagi setelah pindah server" },
	{ "writefile", "SEDANG", "Menulis file di executor" }, { "appendfile", "SEDANG", "Menulis file di executor" },
	{ "delfile", "SEDANG", "Menghapus file di executor" }, { "delfolder", "SEDANG", "Menghapus folder di executor" },
	{ "http_request", "SEDANG", "Request HTTP keluar" }, { "syn.request", "SEDANG", "Request HTTP keluar" },
	{ "postasync", "SEDANG", "Mengirim data lewat HTTP POST" }, { "httppost", "SEDANG", "Mengirim data lewat HTTP POST" },
	{ "requestasync", "SEDANG", "Request HTTP keluar" },
	{ "teleportservice", "SEDANG", "Memindahkan ke place/server lain" },
	{ ":kick(", "SEDANG", "Memanggil Kick" },
	{ "promptpurchase", "SEDANG", "Memunculkan dialog pembelian" }, { "promptgamepasspurchase", "SEDANG", "Memunculkan dialog pembelian" },
	{ "httpget", "INFO", "Mengunduh data dari internet" },
	{ "readfile", "INFO", "Membaca file executor" },
	{ "setclipboard", "INFO", "Menulis ke clipboard" }, { "toclipboard", "INFO", "Menulis ke clipboard" },
	{ "hookfunction", "INFO", "Hook fungsi (teknik tingkat rendah)" }, { "hookmetamethod", "INFO", "Hook metamethod" },
	{ "getrawmetatable", "INFO", "Akses metatable mentah" }, { "setreadonly", "INFO", "Mengubah readonly" },
	{ "newcclosure", "INFO", "Membungkus fungsi sebagai C closure" }, { "getnamecallmethod", "INFO", "Membaca namecall (hook remote)" },
	{ "getgc", "INFO", "Memindai garbage collector" }, { "getconnections", "INFO", "Membaca koneksi event" },
	{ "fireclickdetector", "INFO", "Memicu ClickDetector dari client" }, { "fireproximityprompt", "INFO", "Memicu ProximityPrompt dari client" },
	{ "firetouchinterest", "INFO", "Memicu sentuhan dari client" }, { "firesignal", "INFO", "Memicu signal event" },
	{ "identifyexecutor", "INFO", "Mengecek jenis executor" }, { "getfenv", "INFO", "Akses environment fungsi" },
	{ "setfenv", "INFO", "Ubah environment fungsi" },
}
local UI_LIBS = { "rayfield", "orion", "fluent", "linoria", "kavo", "windui", "venyx", "redzlib", "wally" }
local OBF_MARKS = { "luraph", "moonsec", "ironbrew", "prometheus" }

local function analyze(src, lines)
	local secs = {}
	for _, id in ipairs(SEC_ORDER) do secs[id] = { items = {}, seen = {}, more = 0 } end
	local function add(id, text, ln, url, sev)
		local s = secs[id]
		if s.seen[text] then return end
		s.seen[text] = true
		if #s.items >= 40 then s.more = s.more + 1; return end
		s.items[#s.items + 1] = { text = text, line = ln, url = url, sev = sev }
	end

	local cleaned = stripComments(src)
	local clines = splitLines(cleaned)
	local st = { code = 0, funcs = 0, conns = 0, loops = 0, sends = 0, recvs = 0, frame = false,
		loadstring = false, keys = 0, high = 0, med = 0, info = 0 }
	local ruleCount = {}

	for ln, L in ipairs(clines) do
		if ln % 600 == 0 then task.wait() end
		if string.find(L, "%S") then
			st.code = st.code + 1
			local LL = string.lower(L)

			for _ in string.gmatch(L, "%f[%w_]function%f[^%w_]") do st.funcs = st.funcs + 1 end
			local fname, fargs = string.match(L, "function%s+([%w_%.:]+)%s*(%b())")
			if not fname then fname, fargs = string.match(L, "([%w_%.]+)%s*=%s*function%s*(%b())") end
			if fname then add("fungsi", fname .. string.sub(fargs, 1, 40), ln) end

			for obj in string.gmatch(L, "([%w_%.]+):Connect%s*%(") do
				st.conns = st.conns + 1
				if string.find(obj, "Heartbeat") or string.find(obj, "RenderStepped") or string.find(obj, "Stepped") then
					st.frame = true
				end
				add("event", obj .. ":Connect(...)", ln)
			end
			if string.find(L, "while%s+true%s+do") or string.find(L, "while%s+task%.wait") or string.find(L, "%f[%w_]repeat%f[^%w_]") then
				st.loops = st.loops + 1
				add("event", "LOOP berulang: " .. string.sub(string.gsub(L, "^%s+", ""), 1, 50), ln)
			end

			for obj, args in string.gmatch(L, "([%w_%.%[%]\"']+):FireServer%s*(%b())") do
				st.sends = st.sends + 1
				add("remote", "KIRIM   " .. obj .. string.sub(args, 1, 50), ln)
			end
			for obj, args in string.gmatch(L, "([%w_%.%[%]\"']+):InvokeServer%s*(%b())") do
				st.sends = st.sends + 1
				add("remote", "MINTA   " .. obj .. string.sub(args, 1, 50), ln)
			end
			for obj in string.gmatch(L, "([%w_%.%[%]\"']+)%.OnClientEvent") do
				st.recvs = st.recvs + 1
				add("remote", "TERIMA  " .. obj, ln)
			end

			for s in string.gmatch(L, "GetService%s*%(%s*[\"']([%w_]+)[\"']") do add("layanan", s, ln) end
			for s in string.gmatch(L, "Instance%.new%s*%(%s*[\"']([%w_]+)[\"']") do add("akses", "Membuat Instance: " .. s, ln) end
			for s in string.gmatch(L, "WaitForChild%s*%(%s*[\"']([^\"']+)[\"']") do add("akses", '"' .. s .. '"', ln) end
			for s in string.gmatch(L, "FindFirstChild%a*%s*%(%s*[\"']([^\"']+)[\"']") do add("akses", '"' .. s .. '"', ln) end
			for s in string.gmatch(L, "[Ww]orkspace%.([%a_][%w_]*)") do add("akses", "Workspace." .. s, ln) end
			for s in string.gmatch(L, "ReplicatedStorage[%.:]([%a_][%w_]*)") do
				if not (string.find(s, "^WaitFor") or string.find(s, "^FindFirst") or string.find(s, "^Get")) then
					add("akses", "ReplicatedStorage." .. s, ln)
				end
			end

			for k in string.gmatch(L, "Enum%.KeyCode%.([%w_]+)") do st.keys = st.keys + 1; add("input", "Tombol: " .. k, ln) end
			for k in string.gmatch(L, "Enum%.UserInputType%.([%w_]+)") do add("input", "Input: " .. k, ln) end

			for k in string.gmatch(L, "getgenv%(%)%.([%a_][%w_]*)") do add("global", "getgenv()." .. k, ln) end
			for k in string.gmatch(L, "_G%.([%a_][%w_]*)") do add("global", "_G." .. k, ln) end
			for k in string.gmatch(L, "shared%.([%a_][%w_]*)") do add("global", "shared." .. k, ln) end

			for u in string.gmatch(L, "https?://[^%s\"'%)%]]+") do add("url", u, ln, u) end

			if string.find(LL, "loadstring", 1, true) then st.loadstring = true end
			for _, rule in ipairs(RISKS) do
				if string.find(LL, rule[1], 1, true) then
					local c = (ruleCount[rule[3]] or 0) + 1
					ruleCount[rule[3]] = c
					if c <= 3 then
						add("risiko", rule[3] .. "  ->  " .. string.sub(string.gsub(L, "^%s+", ""), 1, 60), ln, nil, rule[2])
					end
					if c == 1 then
						if rule[2] == "TINGGI" then st.high = st.high + 1
						elseif rule[2] == "SEDANG" then st.med = st.med + 1
						else st.info = st.info + 1 end
					end
				end
			end
		end
	end

	local low = string.lower(cleaned)
	local uiLib
	for _, name in ipairs(UI_LIBS) do
		if string.find(low, name, 1, true) then uiLib = name; add("ui", "Terdeteksi: " .. name) end
	end

	local longest = 0
	for _, l in ipairs(lines) do if #l > longest then longest = #l end end
	local _, escN = string.gsub(src, "\\%d%d?%d?", "")
	local ils = 0
	string.gsub(src, "%f[%w_][Il1O0]+%f[^%w_]", function(w) if #w >= 6 then ils = ils + 1 end end)
	local obf = longest > 3000 or escN > 200 or ils > 30
	local lowSrc = string.lower(src)
	for _, m in ipairs(OBF_MARKS) do
		if string.find(lowSrc, m, 1, true) then obf = true end
	end

	add("ringkas", string.format("Ukuran: %d baris (%.1f KB), kode aktif ~%d baris", #lines, #src / 1024, st.code))
	add("ringkas", string.format("Fungsi: %d | Event: %d | Loop: %d | Kirim ke server: %d | Terima: %d",
		st.funcs, st.conns, st.loops, st.sends, st.recvs))
	if obf then
		add("ringkas", "Terlihat OBFUSCATED (nama acak/escape banyak/baris sangat panjang): alur asli sulit dibaca. Fokus ke bagian URL & RISIKO.")
	elseif st.loadstring and #lines <= 25 then
		add("ringkas", "Jenis: LOADER - script pendek yang memuat script lain (lihat daftar URL, ketuk untuk membukanya).")
	elseif uiLib then
		add("ringkas", "Jenis: script ber-GUI memakai " .. uiLib .. ". Pola umum: buat window/tab -> toggle/tombol mengubah variabel setting -> loop/event membaca setting itu.")
	end
	if st.frame then add("ringkas", "Ada kode yang jalan tiap frame (Heartbeat/RenderStepped/Stepped) - cek bagian PEMICU/EVENT untuk isinya.") end
	if st.loops > 0 and not st.frame then add("ringkas", "Ada loop berulang (while/repeat) - tugas yang diulang terus-menerus.") end
	if st.sends > 0 then add("ringkas", "Memanggil server lewat Remote - lihat bagian KOMUNIKASI KE SERVER untuk nama & argumennya.") end
	if st.keys > 0 then add("ringkas", "Merespons tombol keyboard - lihat bagian INPUT.") end
	if st.high + st.med + st.info > 0 then
		add("ringkas", string.format("Penanda: %d tinggi, %d sedang, %d info (lihat YANG PERLU DIWASPADAI).", st.high, st.med, st.info))
	end
	add("ringkas", "Saran baca: PETA FUNGSI -> PEMICU -> KOMUNIKASI KE SERVER. Ketuk baris yang ada nomor L untuk lompat ke kodenya.")

	table.sort(secs.risiko.items, function(a, b)
		local ra, rb = SEV_RANK[a.sev] or 9, SEV_RANK[b.sev] or 9
		if ra ~= rb then return ra < rb end
		return (a.line or 0) < (b.line or 0)
	end)
	return secs
end

local function reportToText()
	if not S.report then return "" end
	local out = { "DRAXX Script Report", "" }
	for _, id in ipairs(SEC_ORDER) do
		local s = S.report[id]
		if s and #s.items > 0 then
			out[#out + 1] = "== " .. SEC_TITLE[id] .. " =="
			for _, it in ipairs(s.items) do
				out[#out + 1] = (it.line and ("L" .. it.line .. "  ") or "") .. (it.sev and ("[" .. it.sev .. "] ") or "") .. it.text
			end
			if s.more > 0 then out[#out + 1] = "... +" .. s.more .. " lainnya" end
			out[#out + 1] = ""
		end
	end
	return table.concat(out, "\n")
end

local function renderCode()
	local total = #S.lines
	local pageCount = math.max(1, math.ceil(total / CODE_PAGE))
	S.page = math.clamp(S.page, 1, pageCount)
	local out = {}
	for i = (S.page - 1) * CODE_PAGE + 1, math.min(total, S.page * CODE_PAGE) do
		local l = string.gsub(S.lines[i], "\t", "  ")
		if #l > 400 then l = string.sub(l, 1, 400) .. " ...[+" .. (#l - 400) .. "]" end
		out[#out + 1] = string.format("%5d%s%s", i, (S.hl == i) and " >> " or " | ", l)
	end
	codeLabel.Text = table.concat(out, "\n")
	codeScroll.CanvasPosition = Vector2.new()
	if S.src then setStatus(string.format("Kode: %d baris | %.1f KB | hal %d/%d", total, #S.src / 1024, S.page, pageCount)) end
end

local function setMode(m)
	S.mode = m
	codeScroll.Visible = m == "kode"
	reportScroll.Visible = m == "analisis"
	modeAnalisis.BackgroundColor3 = m == "analisis" and ACCENT or PANEL2
	modeKode.BackgroundColor3 = m == "kode" and ACCENT or PANEL2
end

local function jumpTo(ln)
	S.hl = ln
	S.page = math.ceil(ln / CODE_PAGE)
	setMode("kode")
	renderCode()
	local first = (S.page - 1) * CODE_PAGE
	codeScroll.CanvasPosition = Vector2.new(0, math.max(0, (ln - first - 3) * 13))
end

local fetchUrl -- forward

local function renderReport()
	for _, c in ipairs(reportScroll:GetChildren()) do
		if c:IsA("GuiObject") then c:Destroy() end
	end
	local order = 0
	local function row(text, color, onClick)
		order = order + 1
		local b = make("TextButton", { Text = text, RichText = true, Size = UDim2.new(1, -12, 0, 18),
			AutomaticSize = Enum.AutomaticSize.Y, BackgroundColor3 = PANEL2, BackgroundTransparency = onClick and 0.2 or 0.6,
			TextColor3 = color or TEXT, Font = Enum.Font.Gotham, TextSize = 11, TextWrapped = true,
			TextXAlignment = Enum.TextXAlignment.Left, TextYAlignment = Enum.TextYAlignment.Top,
			AutoButtonColor = onClick ~= nil, LayoutOrder = order }, reportScroll, 6)
		make("UIPadding", { PaddingLeft = UDim.new(0, 8), PaddingRight = UDim.new(0, 8), PaddingTop = UDim.new(0, 4),
			PaddingBottom = UDim.new(0, 4) }, b)
		if onClick then b.Activated:Connect(onClick) end
		return b
	end
	if not S.report then
		row("Tempel link script lalu tekan AMBIL (atau salin kodenya lalu tekan TEMPEL CLIPBOARD).\nScript hanya dibaca & dianalisis, tidak pernah dijalankan.", MUTED)
		return
	end
	for _, id in ipairs(SEC_ORDER) do
		local s = S.report[id]
		if s and #s.items > 0 then
			order = order + 1
			make("TextLabel", { Text = SEC_TITLE[id], Size = UDim2.new(1, -12, 0, 22), BackgroundTransparency = 1,
				TextColor3 = ACCENT2, Font = Enum.Font.GothamBold, TextSize = 11, TextXAlignment = Enum.TextXAlignment.Left,
				LayoutOrder = order }, reportScroll, 0)
			for _, it in ipairs(s.items) do
				local txt = ""
				if it.line then txt = '<font color="#6f8fb8">L' .. it.line .. "</font>  " end
				if it.sev then txt = txt .. '<font color="' .. SEV_COLOR[it.sev] .. '"><b>[' .. it.sev .. "]</b></font> " end
				txt = txt .. esc(it.text)
				local click
				if it.url then
					click = function() urlBox.Text = it.url; fetchUrl(it.url) end
				elseif it.line then
					click = function() jumpTo(it.line) end
				end
				row(txt, TEXT, click)
			end
			if s.more > 0 then row("... +" .. s.more .. " lainnya (lihat KODE / cari manual)", MUTED) end
		end
	end
end

local function normalizeUrl(u)
	u = string.gsub(string.gsub(u, "^%s+", ""), "%s+$", "")
	local user, repo, rest = string.match(u, "^https?://github%.com/([^/]+)/([^/]+)/blob/(.+)$")
	if user then return string.format("https://raw.githubusercontent.com/%s/%s/%s", user, repo, rest) end
	local id = string.match(u, "^https?://pastebin%.com/(%w+)$")
	if id then return "https://pastebin.com/raw/" .. id end
	local gu, gid = string.match(u, "^https?://gist%.github%.com/([^/]+)/(%w+)$")
	if gu then return string.format("https://gist.githubusercontent.com/%s/%s/raw", gu, gid) end
	return u
end

local function httpFetch(url)
	local ok, res = pcall(function() return game:HttpGet(url, true) end)
	if ok and type(res) == "string" and #res > 0 then return res end
	local req = (syn and syn.request) or http_request or request or (http and http.request)
	if req then
		local ok2, r = pcall(req, { Url = url, Method = "GET" })
		if ok2 and type(r) == "table" and type(r.Body) == "string" then
			if r.StatusCode and r.StatusCode >= 400 then return nil, "Server membalas status " .. tostring(r.StatusCode) end
			return r.Body
		end
		return nil, "Request gagal: " .. tostring(r)
	end
	return nil, "Executor tidak mendukung HttpGet/request. Pakai TEMPEL CLIPBOARD (salin kodenya dulu)."
end

local function loadSource(src, origin)
	if S.busy then return end
	S.busy = true
	if #src > MAX_FETCH then
		src = string.sub(src, 1, MAX_FETCH)
		setStatus("Script sangat besar, dipotong ke 1.5 MB.", "warn")
	end
	S.src, S.lines, S.hl, S.page, S.report = src, splitLines(src), nil, 1, nil
	setStatus("Menganalisis " .. origin .. "...", "warn")
	local ok, res = pcall(analyze, S.src, S.lines)
	S.busy = false
	if ok then
		S.report = res
		renderReport()
		renderCode()
		setMode("analisis")
		reportScroll.CanvasPosition = Vector2.new()
		local head = string.lower(string.sub(src, 1, 200))
		if string.find(head, "<!doctype", 1, true) or string.find(head, "<html", 1, true) then
			setStatus("Hasil tampak HTML, bukan script mentah. Pakai link RAW.", "warn")
		else
			setStatus("Siap: " .. origin .. " (" .. #S.lines .. " baris). Tidak dijalankan.", "ok")
		end
	else
		setStatus("Analisis gagal: " .. tostring(res), "bad")
	end
end

function fetchUrl(raw)
	if S.busy then return end
	local url = normalizeUrl(raw or urlBox.Text)
	if not string.match(url, "^https?://") then
		setStatus("Link harus diawali http:// atau https://", "bad")
		return
	end
	setStatus("Mengambil " .. url .. " ...", "warn")
	task.spawn(function()
		local src, err = httpFetch(url)
		if not src then setStatus(tostring(err or "Gagal mengambil script."), "bad"); return end
		loadSource(src, (string.match(url, "^https?://([^/]+)") or url))
	end)
end

fetchBtn.Activated:Connect(function() fetchUrl() end)
urlBox.FocusLost:Connect(function(enter) if enter then fetchUrl() end end)
pasteBtn.Activated:Connect(function()
	local text = safe(function() return getclipboard and getclipboard() end)
	if type(text) ~= "string" or text == "" then
		setStatus("Clipboard kosong / executor tidak mendukung getclipboard.", "warn")
		return
	end
	if string.match(text, "^%s*https?://%S+%s*$") then
		urlBox.Text = string.gsub(text, "%s", "")
		fetchUrl()
	else
		task.spawn(function() loadSource(text, "clipboard") end)
	end
end)
modeAnalisis.Activated:Connect(function() setMode("analisis") end)
modeKode.Activated:Connect(function() setMode("kode"); renderCode() end)
prevCode.Activated:Connect(function() S.page = S.page - 1; renderCode() end)
nextCode.Activated:Connect(function() S.page = S.page + 1; renderCode() end)
copyRep.Activated:Connect(function()
	if not S.report then setStatus("Belum ada laporan.", "warn"); return end
	if clip(reportToText()) then
		setStatus("Laporan disalin. Tempel ke chat AI untuk penjelasan lebih detail.", "ok")
	else
		setStatus("Executor tidak mendukung clipboard.", "bad")
	end
end)
copyCode.Activated:Connect(function()
	if not S.src then setStatus("Belum ada script.", "warn"); return end
	if clip(S.src) then setStatus("Kode disalin.", "ok") else setStatus("Executor tidak mendukung clipboard.", "bad") end
end)
local function findNext(term)
	if not S.src or term == "" then return end
	term = string.lower(term)
	local n = #S.lines
	local start = (S.hl or 0) + 1
	for off = 0, n - 1 do
		local i = ((start - 1 + off) % n) + 1
		if string.find(string.lower(S.lines[i]), term, 1, true) then
			jumpTo(i)
			setStatus("Ketemu di baris " .. i .. " (Enter lagi = berikutnya)", "ok")
			return
		end
	end
	setStatus("Tidak ketemu: " .. term, "warn")
end
findBox.FocusLost:Connect(function(enter) if enter then findNext(findBox.Text) end end)

setMode("analisis")
renderReport()
end -- BLOCK

------------------------------------------------------------------ OBJEK page (sederhana: cari, kategori, daftar, SCAN, AUTO)
local search = make("TextBox", { PlaceholderText = "cari objek... (contoh: door   c:Part   t:npc   -tree)", Text = "",
	ClearTextOnFocus = false, Position = UDim2.fromOffset(0, 0), Size = UDim2.fromOffset(544, 28),
	BackgroundColor3 = PANEL, PlaceholderColor3 = MUTED, TextColor3 = TEXT, Font = Enum.Font.Gotham, TextSize = 11,
	TextXAlignment = Enum.TextXAlignment.Left }, explore)
make("UIPadding", { PaddingLeft = UDim.new(0, 10) }, search)
make("UIStroke", { Color = LINE, Thickness = 1, Transparency = 0.5 }, search)

local chips = make("ScrollingFrame", { Position = UDim2.fromOffset(0, 32), Size = UDim2.fromOffset(544, 26),
	BackgroundTransparency = 1, ScrollBarThickness = 0, ScrollingDirection = Enum.ScrollingDirection.X,
	AutomaticCanvasSize = Enum.AutomaticSize.X, CanvasSize = UDim2.new() }, explore, 0)
make("UIListLayout", { FillDirection = Enum.FillDirection.Horizontal, Padding = UDim.new(0, 4),
	VerticalAlignment = Enum.VerticalAlignment.Center, SortOrder = Enum.SortOrder.LayoutOrder }, chips)
local chipDefs = { { "all", "SEMUA" }, { "new", "BARU" } }
for _, c in ipairs(CATS) do table.insert(chipDefs, { c[1], c[2] }) end
local chipBtns = {}
for i, d in ipairs(chipDefs) do
	chipBtns[d[1]] = make("TextButton", { Text = d[2], Size = UDim2.fromOffset(94, 22), BackgroundColor3 = PANEL2,
		TextColor3 = TEXT, Font = Enum.Font.GothamBold, TextSize = 10, LayoutOrder = i }, chips, 11)
end

local list = card({ Position = UDim2.fromOffset(0, 62), Size = UDim2.fromOffset(544, 152), BackgroundColor3 = PANEL },
	explore, 10)
local listScroll = make("ScrollingFrame", { Size = UDim2.fromScale(1, 1), BackgroundTransparency = 1,
	ScrollBarThickness = 4, ScrollBarImageColor3 = ACCENT, AutomaticCanvasSize = Enum.AutomaticSize.Y,
	CanvasSize = UDim2.new() }, list, 10)
make("UIListLayout", { Padding = UDim.new(0, 3), SortOrder = Enum.SortOrder.LayoutOrder }, listScroll)
make("UIPadding", { PaddingLeft = UDim.new(0, 4), PaddingTop = UDim.new(0, 4), PaddingBottom = UDim.new(0, 4) }, listScroll)

local scanBtn = button("SCAN SEKARANG", UDim2.fromOffset(0, 220), UDim2.fromOffset(150, 32), explore, true)
local autoBtn = button("AUTO: OFF", UDim2.fromOffset(154, 220), UDim2.fromOffset(120, 32), explore)
local prevBtn = button("<", UDim2.fromOffset(278, 220), UDim2.fromOffset(34, 32), explore)
local pageLbl = label("1/1", UDim2.fromOffset(312, 220), UDim2.fromOffset(90, 32), explore, MUTED)
pageLbl.TextXAlignment = Enum.TextXAlignment.Center
local nextBtn = button(">", UDim2.fromOffset(406, 220), UDim2.fromOffset(34, 32), explore)
local sumBtn = button("RINGKASAN", UDim2.fromOffset(444, 220), UDim2.fromOffset(100, 32), explore)

------------------------------------------------------------------ DATA page
local infoLbl = label("", UDim2.fromOffset(10, 6), UDim2.fromOffset(524, 116),
	card({ Position = UDim2.fromOffset(0, 0), Size = UDim2.fromOffset(544, 128), BackgroundColor3 = PANEL }, dataPage, 10), TEXT, Enum.Font.Gotham, 10)
infoLbl.TextWrapped = true
infoLbl.TextYAlignment = Enum.TextYAlignment.Top

------------------------------------------------------------------ detail overlay
local detail = card({ Position = UDim2.fromOffset(8, 76), Size = UDim2.fromOffset(544, 252),
	BackgroundColor3 = PANEL, Visible = false, Active = true, ZIndex = 30 }, main, 12)
local detailTitle = label("", UDim2.fromOffset(10, 4), UDim2.fromOffset(300, 24), detail, ACCENT2, Enum.Font.GothamBold, 12)
detailTitle.TextTruncate = Enum.TextTruncate.AtEnd
local copyTxt = button("SALIN", UDim2.fromOffset(316, 4), UDim2.fromOffset(72, 24), detail)
local copyPath = button("PATH LUA", UDim2.fromOffset(392, 4), UDim2.fromOffset(78, 24), detail)
local closeDetail = button("TUTUP", UDim2.fromOffset(474, 4), UDim2.fromOffset(62, 24), detail, true)
local detailScroll = make("ScrollingFrame", { Position = UDim2.fromOffset(4, 32), Size = UDim2.fromOffset(536, 216),
	BackgroundColor3 = BG, ScrollBarThickness = 4, ScrollBarImageColor3 = ACCENT,
	AutomaticCanvasSize = Enum.AutomaticSize.Y, CanvasSize = UDim2.new() }, detail, 8)
local detailText = make("TextBox", { Size = UDim2.new(1, -8, 0, 0), Position = UDim2.fromOffset(4, 2),
	AutomaticSize = Enum.AutomaticSize.Y, BackgroundTransparency = 1, TextColor3 = TEXT, Font = Enum.Font.Code,
	TextSize = 11, TextWrapped = true, TextEditable = false, ClearTextOnFocus = false, MultiLine = true, Text = "",
	TextXAlignment = Enum.TextXAlignment.Left, TextYAlignment = Enum.TextYAlignment.Top }, detailScroll, 0)
for _, o in ipairs(detail:GetDescendants()) do
	if o:IsA("GuiObject") then o.ZIndex = 31 end
end

local function pretty(v, indent)
	indent = indent or ""
	if type(v) ~= "table" then
		local ok, s = pcall(HttpService.JSONEncode, HttpService, sanitize(v, 0))
		return ok and s or "null"
	end
	local inner, out = indent .. "  ", {}
	if #v > 0 then
		for _, x in ipairs(v) do table.insert(out, inner .. pretty(x, inner)) end
		return "[\n" .. table.concat(out, ",\n") .. "\n" .. indent .. "]"
	end
	local keys = {}
	for k in pairs(v) do table.insert(keys, k) end
	if #keys == 0 then return "{}" end
	table.sort(keys, function(a, b) return tostring(a) < tostring(b) end)
	for _, k in ipairs(keys) do
		table.insert(out, inner .. HttpService:JSONEncode(safeStr(tostring(k))) .. ": " .. pretty(v[k], inner))
	end
	return "{\n" .. table.concat(out, ",\n") .. "\n" .. indent .. "}"
end

local fullText, currentPath = "", nil
local function showDetail(titleText, text, pathText)
	fullText, currentPath = text, pathText
	detailTitle.Text = esc(titleText)
	detailText.Text = #text > 12000 and (string.sub(text, 1, 12000) .. "\n... (dipotong, tekan SALIN)") or text
	detailScroll.CanvasPosition = Vector2.new()
	copyPath.Visible = pathText ~= nil
	detail.Visible = true
end
local function viewRec(r)
	return { name = r.name, class = r.class, path = pathOf(r), lua = luaPath(r), source = r.source,
		tags = r.tags, children = r.kids, attributes = r.attributes, collectionTags = r.cstags, props = r.props,
		firstSeenSession = r.s }
end
local function showRec(r)
	local ok, text = pcall(pretty, viewRec(r))
	showDetail(r.name, ok and text or ("Gagal menampilkan: " .. tostring(text)), luaPath(r))
end
closeDetail.Activated:Connect(function() detail.Visible = false end)
copyTxt.Activated:Connect(function()
	if clip(fullText) then setStatus("Disalin ke clipboard.", "ok") else setStatus("Executor tidak mendukung clipboard.", "bad") end
end)
copyPath.Activated:Connect(function()
	if currentPath then
		if clip(currentPath) then setStatus("Path Lua disalin.", "ok") else setStatus("Executor tidak mendukung clipboard.", "bad") end
	end
end)

------------------------------------------------------------------ filter & render
local function parseTerms(text)
	local terms = {}
	for w in string.gmatch(string.lower(text), "%S+") do
		local neg = false
		if #w > 1 and string.sub(w, 1, 1) == "-" then neg = true; w = string.sub(w, 2) end
		local kind, val = "text", w
		if string.sub(w, 1, 2) == "c:" then kind, val = "class", string.sub(w, 3)
		elseif string.sub(w, 1, 2) == "t:" then kind, val = "tag", string.sub(w, 3) end
		terms[#terms + 1] = { neg = neg, kind = kind, val = val, alt = string.gsub(val, "%.", SEP) }
	end
	return terms
end

local function matches(r, terms)
	if activeTag == "new" then
		if r.s ~= session then return false end
	elseif activeTag and not table.find(r.tags, activeTag) then
		return false
	end
	if #terms > 0 then
		local lc = string.lower(r.class)
		local hay = string.lower(r.key or "") .. " " .. lc
		for _, t in ipairs(terms) do
			local found
			if t.kind == "class" then found = string.find(lc, t.val, 1, true) ~= nil
			elseif t.kind == "tag" then found = table.find(r.tags, t.val) ~= nil
			else found = (string.find(hay, t.val, 1, true) or string.find(hay, t.alt, 1, true)) ~= nil end
			if t.neg then
				if found then return false end
			elseif not found then
				return false
			end
		end
	end
	return true
end

local function updateChips()
	for _, d in ipairs(chipDefs) do
		local id, name = d[1], d[2]
		local b = chipBtns[id]
		local n = (id == "all") and #records or (tagCounts[id] or 0)
		b.Text = name .. "  " .. fmtNum(n)
		local active = (id == "all" and activeTag == nil) or id == activeTag
		b.BackgroundColor3 = active and CHIP_COLOR[id] or PANEL2
		b.TextColor3 = active and BG or TEXT
	end
end

local function render(keepScroll)
	local scroll = listScroll.CanvasPosition
	for _, c in ipairs(listScroll:GetChildren()) do
		if c:IsA("TextButton") then c:Destroy() end
	end
	local pageCount = math.max(1, math.ceil(#filtered / PER_PAGE))
	page = math.clamp(page, 1, pageCount)
	if #filtered == 0 then
		make("TextButton", { Text = #records == 0 and "Belum ada objek. Tunggu AUTO atau tekan SCAN SEKARANG."
			or "Tidak ada yang cocok dengan pencarian / filter.", Size = UDim2.new(1, -10, 0, 36),
			BackgroundTransparency = 1, TextColor3 = MUTED, Font = Enum.Font.Gotham, TextSize = 11,
			AutoButtonColor = false }, listScroll, 0)
	end
	for i = (page - 1) * PER_PAGE + 1, math.min(page * PER_PAGE, #filtered) do
		local rec = filtered[i]
		local tag1 = (rec.tags or {})[1]
		local row = make("TextButton", { Text = "", Size = UDim2.new(1, -10, 0, 36),
			BackgroundColor3 = PANEL2, BackgroundTransparency = 0.35, Font = Enum.Font.Gotham, TextSize = 11, RichText = true,
			TextColor3 = TEXT, TextXAlignment = Enum.TextXAlignment.Left, TextTruncate = Enum.TextTruncate.AtEnd,
			LayoutOrder = i }, listScroll, 7)
		make("UIPadding", { PaddingLeft = UDim.new(0, 12), PaddingRight = UDim.new(0, 6) }, row)
		make("Frame", { Size = UDim2.new(0, 3, 1, -10), Position = UDim2.new(0, -9, 0, 5),
			BackgroundColor3 = CAT_COLOR[tag1] or MUTED }, row, 2)
		local p = pathOf(rec)
		p = string.match(p, "^(.*)%.[^%.]*$") or p
		local badgeTxt = tag1 and ('<font color="' .. fmtColor(CAT_COLOR[tag1]) .. '"><b>' .. string.upper(tag1) .. "</b></font>  ") or ""
		row.Text = badgeTxt .. "<b>" .. esc(rec.name) .. '</b>  <font color="#7f8fb0">' .. esc(rec.class)
			.. '</font>\n<font color="#5f6f90">' .. esc(p) .. "</font>"
		row.Activated:Connect(function() showRec(rec) end)
	end
	listScroll.CanvasPosition = keepScroll and scroll or Vector2.new()
	pageLbl.Text = string.format("%d / %d", page, pageCount)
	setStatus(string.format("Hasil %s  |  total %s objek tersimpan", fmtNum(#filtered), fmtNum(#records)))
end

local function yn(v) return v and "ya" or "TIDAK" end

local function infoText()
	local classCount = 0
	for _ in pairs(counts) do classCount = classCount + 1 end
	local streaming = environment["Workspace.StreamingEnabled"]
	local parts = {
		string.format("<b>Game</b> %s  <font color=\"#7f8fb0\">(id %s)</font>", esc(game.Name), GAME_KEY),
		string.format("<b>File database</b> %s  <font color=\"#7f8fb0\">%.1f KB</font>",
			canPersist and esc(DB_FILE) or "TIDAK AKTIF", fileBytes / 1024),
		string.format("<b>Objek</b> %s   <b>Class</b> %d   <b>Sesi</b> #%d (+%s baru)   <b>Scan</b> #%d",
			fmtNum(#records), classCount, session, fmtNum(sessionNew), scanNo),
		"<b>Scan terakhir</b> " .. lastScanInfo,
		string.format("<b>File API</b> tulis: %s | baca: %s | append: %s%s", yn(type(writefile) == "function"),
			yn(type(readfile) == "function"), yn(hasAppend), hasAppend and "" or "  (simpan penuh tiap 30 dtk)"),
		"<b>AUTO</b> " .. (autoOn and "ON: objek baru langsung dicatat + pengecekan ringan tiap " .. SWEEP_EVERY .. " dtk. Yang sudah tercatat dilewati." or "OFF."),
	}
	if encodeFail > 0 then parts[#parts + 1] = "Record dilewati karena tidak bisa di-JSON: " .. encodeFail end
	if dbMsg ~= "" then parts[#parts + 1] = '<font color="#ff6470">' .. esc(dbMsg) .. "</font>" end
	if streaming == true then
		parts[#parts + 1] = '<font color="#ffc350">StreamingEnabled AKTIF</font>: hanya objek dekat karaktermu yang ada di client. Keliling map, hasil tersimpan kumulatif.'
	end
	return table.concat(parts, "\n")
end

refresh = function(keep)
	if loading then return end
	local terms = parseTerms(search.Text)
	filtered = {}
	for _, r in ipairs(records) do
		if matches(r, terms) then filtered[#filtered + 1] = r end
	end
	if not keep then page = 1; detail.Visible = false end
	updateChips()
	infoLbl.Text = infoText()
	updateHeader()
	render(keep)
	uiDirty = false
end

updateHeader = function()
	subLbl.Text = string.format('%s  •  <b>%s</b> objek  •  <font color="#5AE196">+%s</font> baru  •  %s',
		esc(string.sub(game.Name, 1, 24)), fmtNum(#records), fmtNum(sessionNew),
		autoOn and '<font color="#00D7BE">AUTO ON</font>' or "AUTO OFF")
end

for _, d in ipairs(chipDefs) do
	chipBtns[d[1]].Activated:Connect(function()
		activeTag = (d[1] ~= "all") and d[1] or nil
		refresh()
	end)
end
local searchToken = 0
search:GetPropertyChangedSignal("Text"):Connect(function()
	searchToken = searchToken + 1
	local mine = searchToken
	task.delay(0.4, function()
		if mine == searchToken then refresh() end
	end)
end)
prevBtn.Activated:Connect(function() page = page - 1; render() end)
nextBtn.Activated:Connect(function() page = page + 1; render() end)

------------------------------------------------------------------ mini bar (saat di-minimize)
local mini = card({ AnchorPoint = Vector2.new(0.5, 0), Position = UDim2.new(0.5, 0, 0, 10), Size = UDim2.fromOffset(292, 44),
	BackgroundColor3 = BG, Visible = false }, gui, 12)
make("UIStroke", { Color = ACCENT, Thickness = 1.5, Transparency = 0.25 }, mini)
local miniLogo = make("TextButton", { Text = "D", Position = UDim2.fromOffset(6, 6), Size = UDim2.fromOffset(32, 32),
	BackgroundColor3 = Color3.new(1, 1, 1), TextColor3 = Color3.new(1, 1, 1), Font = Enum.Font.GothamBlack, TextSize = 18 }, mini, 8)
make("UIGradient", { Color = ColorSequence.new(ACCENT, ACCENT2), Rotation = 45 }, miniLogo)
local miniInfo = label("", UDim2.fromOffset(44, 3), UDim2.fromOffset(136, 36), mini, TEXT, Enum.Font.Gotham, 11)
miniInfo.Active = true
miniInfo.TextWrapped = true
local miniScan = button("SCAN", UDim2.fromOffset(182, 7), UDim2.fromOffset(52, 30), mini, true)
local miniAuto = button("AUTO", UDim2.fromOffset(238, 7), UDim2.fromOffset(48, 30), mini)
local miniProg = make("Frame", { Size = UDim2.fromScale(0, 1), BackgroundColor3 = ACCENT2 },
	make("Frame", { Position = UDim2.new(0, 8, 1, -4), Size = UDim2.new(1, -16, 0, 2), BackgroundColor3 = PANEL2 }, mini, 1), 1)
makeDraggable(miniInfo, mini)

updateMini = function()
	if scanning then
		miniInfo.Text = '<b><font color="#FFC350">Memindai...</font></b>\n' .. fmtNum(scanCount) .. " objek dibaca"
	else
		miniInfo.Text = string.format('<b><font color="#5AE196">+%s</font></b> baru <font color="#7f8fb0">(terakhir +%s)</font>\n%s objek  <font color="#7f8fb0">#%d</font>',
			fmtNum(miniAdded), fmtNum(lastAdded), fmtNum(#records), scanNo)
	end
	styleToggle(miniAuto, autoOn, "AUTO")
end

local function minimizeWin()
	miniAdded = 0
	main.Visible = false
	mini.Visible = true
	updateMini()
end
local function restoreWin()
	main.Visible = true
	mini.Visible = false
	if uiDirty then refresh(true) end
end
minimize.Activated:Connect(minimizeWin)
miniLogo.Activated:Connect(restoreWin)
closeX.Activated:Connect(function() gui:Destroy() end)

------------------------------------------------------------------ scan, auto-scan
local function syncAuto()
	styleToggle(autoBtn, autoOn, autoOn and "AUTO: ON" or "AUTO: OFF")
	styleToggle(autoPill, autoOn, autoOn and "AUTO: ON" or "AUTO: OFF")
	updateHeader()
	updateMini()
end

local function doScan()
	if scanning or loading then return end
	scanning = true
	scanBtn.Text = "MEMINDAI..."
	miniScan.Text = "..."
	local t0 = os.clock()
	local estimate = math.max(#records, 15000)
	local ok, recs, env, upg = pcall(runScan, function(n)
		scanCount = n
		setStatus("Memindai... " .. fmtNum(n) .. " objek dibaca", "warn")
		setProgress(n / estimate)
		miniProg.Size = UDim2.fromScale(math.clamp(n / estimate, 0, 1), 1)
		if mini.Visible then updateMini() end
	end, 0.012)
	scanning = false
	scanBtn.Text = "SCAN SEKARANG"
	miniScan.Text = "SCAN"
	setProgress(0)
	miniProg.Size = UDim2.fromScale(0, 1)
	if ok then
		local added = applyScan(recs, env, false, upg)
		LIVE.full = true
		lastScanInfo = string.format("#%d  %s  (%.1f dtk, +%d baru)", scanNo, os.date("%H:%M:%S"), os.clock() - t0, added)
		if mini.Visible then
			miniAdded = miniAdded + added
			uiDirty = true
			updateHeader()
			updateMini()
		else
			updateHeader()
			if added > 0 then refresh(true) end
		end
		if added > 0 then toast("+" .. fmtNum(added) .. " objek baru", OK) end
		setStatus(string.format("Scan #%d selesai: %s objek total, +%s baru", scanNo, fmtNum(#records), fmtNum(added)), "ok")
	else
		setStatus("Scan gagal: " .. tostring(recs), "bad")
		updateMini()
	end
end

LIVE.hook = function(added)
	if added <= 0 then return end
	if mini.Visible then
		miniAdded = miniAdded + added
		updateMini()
	end
	uiDirty = true
	updateHeader()
end

local autoRunning = false
local function startAuto()
	if autoRunning then return end
	autoRunning = true
	task.spawn(function()
		local lastSweep = os.clock()
		while autoOn and gui.Parent do
			if not scanning and not loading then
				-- scan awal sekali, lalu pengecekan ringan berkala; objek yang sudah tercatat tidak dibaca ulang
				if not LIVE.full or os.clock() - lastSweep >= SWEEP_EVERY then
					doScan()
					lastSweep = os.clock()
				end
			end
			task.wait(1)
		end
		autoRunning = false
	end)
end

local function toggleAuto()
	autoOn = not autoOn
	if autoOn then LIVE.on = true; LIVE.sync() end
	syncAuto()
	if autoOn then
		startAuto()
		toast("AUTO ON: semua objek baru dicatat otomatis", OK)
	else
		toast("AUTO OFF", MUTED)
	end
end

local function triggerScan()
	if scanning or loading then return end
	task.spawn(doScan)
end

scanBtn.Activated:Connect(triggerScan)
miniScan.Activated:Connect(triggerScan)
autoBtn.Activated:Connect(toggleAuto)
autoPill.Activated:Connect(toggleAuto)
miniAuto.Activated:Connect(toggleAuto)

local function summaryText()
	local out = { string.format("%s  (id %s)", game.Name, GAME_KEY),
		string.format("TOTAL %s objek | sesi #%d (+%s baru) | scan #%d", fmtNum(#records), session, fmtNum(sessionNew), scanNo), "",
		"KATEGORI" }
	local maxC = 1
	for _, c in ipairs(CATS) do maxC = math.max(maxC, tagCounts[c[1]] or 0) end
	for _, c in ipairs(CATS) do
		local n = tagCounts[c[1]] or 0
		out[#out + 1] = string.format("  %-10s %8s  %s", c[2], fmtNum(n), string.rep("#", math.floor(n / maxC * 20)))
	end
	out[#out + 1] = ""
	out[#out + 1] = "TOP CLASS"
	local arr = {}
	for c, n in pairs(counts) do arr[#arr + 1] = { c, n } end
	table.sort(arr, function(a, b) return a[2] > b[2] end)
	for i = 1, math.min(12, #arr) do out[#out + 1] = string.format("  %-22s %s", arr[i][1], fmtNum(arr[i][2])) end
	out[#out + 1] = ""
	out[#out + 1] = "LINGKUNGAN"
	local keys = {}
	for k in pairs(environment) do keys[#keys + 1] = k end
	table.sort(keys)
	for _, k in ipairs(keys) do out[#out + 1] = "  " .. k .. " = " .. tostring(environment[k]) end
	return table.concat(out, "\n")
end
sumBtn.Activated:Connect(function() showDetail("Ringkasan", summaryText(), nil) end)

------------------------------------------------------------------ DATA & FILE actions
do -- BLOCK
local saveBtn = button("SIMPAN SEKARANG", UDim2.fromOffset(0, 134), UDim2.fromOffset(270, 34), dataPage, true)
local copyListBtn = button("SALIN PATH HASIL FILTER", UDim2.fromOffset(274, 134), UDim2.fromOffset(270, 34), dataPage)
local exportFil = button("EXPORT HASIL FILTER (FILE)", UDim2.fromOffset(0, 172), UDim2.fromOffset(270, 34), dataPage)
local liveBtn = button("", UDim2.fromOffset(274, 172), UDim2.fromOffset(270, 34), dataPage)
local nilBtn = button("", UDim2.fromOffset(0, 210), UDim2.fromOffset(270, 34), dataPage)
local resetBtn = button("RESET DATABASE GAME INI", UDim2.fromOffset(274, 210), UDim2.fromOffset(270, 34), dataPage)
resetBtn.BackgroundColor3 = Color3.fromRGB(95, 38, 52)

local function syncLive()
	styleToggle(liveBtn, LIVE.on, "CATAT OBJEK BARU OTOMATIS: " .. (LIVE.on and "ON" or "OFF"))
	updateHeader()
end
syncLive()
LIVE.sync = syncLive
styleToggle(nilBtn, includeNil, "SCAN OBJEK TANPA PARENT: " .. (includeNil and "ON" or "OFF"))
liveBtn.Activated:Connect(function()
	LIVE.on = not LIVE.on
	syncLive()
	toast(LIVE.on and "Catat otomatis ON" or "Catat otomatis OFF", LIVE.on and OK or MUTED)
end)
nilBtn.Activated:Connect(function()
	includeNil = not includeNil
	styleToggle(nilBtn, includeNil, "SCAN OBJEK TANPA PARENT: " .. (includeNil and "ON" or "OFF"))
end)

saveBtn.Activated:Connect(function()
	if not canPersist then setStatus(dbMsg ~= "" and dbMsg or "Executor tidak mendukung file API.", "bad"); return end
	setStatus("Menyimpan penuh...", "warn")
	compactDB(function(ok, err)
		if ok then
			setStatus("Database tersimpan: " .. DB_FILE .. string.format(" (%.1f KB)", fileBytes / 1024), "ok")
			toast("Database tersimpan", OK)
		else
			setStatus("Gagal simpan: " .. tostring(err), "bad")
		end
		infoLbl.Text = infoText()
	end)
end)

copyListBtn.Activated:Connect(function()
	if #filtered == 0 then setStatus("Hasil filter kosong.", "warn"); return end
	local out = {}
	for i = 1, math.min(#filtered, 3000) do
		out[#out + 1] = pathOf(filtered[i]) .. "  [" .. filtered[i].class .. "]"
	end
	if clip(table.concat(out, "\n")) then
		setStatus("Disalin " .. #out .. " baris" .. (#filtered > 3000 and " (dibatasi 3000)" or "") .. ".", "ok")
	else
		setStatus("Executor tidak mendukung clipboard.", "bad")
	end
end)

exportFil.Activated:Connect(function()
	if #filtered == 0 then setStatus("Hasil filter kosong.", "warn"); return end
	if type(writefile) ~= "function" then setStatus("Executor tidak mendukung writefile.", "bad"); return end
	task.spawn(function()
		local ok, err = pcall(function()
			local file = FOLDER .. "/export_" .. GAME_KEY .. "_" .. os.date("%Y%m%d_%H%M%S") .. ".json"
			if string.find(DB_FILE, "^DRAXX_game_") then file = "DRAXX_export_" .. GAME_KEY .. "_" .. os.date("%Y%m%d_%H%M%S") .. ".json" end
			local parts = {}
			for i, r in ipairs(filtered) do
				local s = encodeLine(viewRec(r))
				if s then parts[#parts + 1] = s end
				if i % 1500 == 0 then task.wait() end
			end
			writefile(file, '{"game":"' .. GAME_KEY .. '","count":' .. #parts .. ',"objects":[' .. table.concat(parts, ",") .. "]}")
			setStatus("Export: " .. file, "ok")
		end)
		if not ok then setStatus("Export gagal: " .. tostring(err), "bad") end
	end)
end)

local resetArmed = false
resetBtn.Activated:Connect(function()
	if scanning or loading then return end
	if not resetArmed then
		resetArmed = true
		resetBtn.Text = "TAP LAGI UNTUK MENGHAPUS SEMUA"
		task.delay(4, function() resetArmed = false; resetBtn.Text = "RESET DATABASE GAME INI" end)
		return
	end
	resetArmed = false
	resetBtn.Text = "RESET DATABASE GAME INI"
	records, index, pending = {}, {}, {}
	sessionNew, scanNo, lastAdded, lastScanInfo = 0, 0, 0, "-"
	LIVE.full = false -- scan awal diulang agar database terisi lagi
	if canPersist then pcall(writefile, DB_FILE, metaLine() .. "\n"); fileBytes = 0 end
	reindex()
	refresh()
	toast("Database game ini direset", BAD)
end)
end -- BLOCK

------------------------------------------------------------------ shortcut keyboard
local kb = UIS.InputBegan:Connect(function(input, gp)
	if gp then return end
	if input.KeyCode == Enum.KeyCode.RightControl then
		if main.Visible then minimizeWin() else restoreWin() end
	elseif input.KeyCode == Enum.KeyCode.F6 then
		triggerScan()
	elseif input.KeyCode == Enum.KeyCode.F7 then
		toggleAuto()
	end
end)
gui.Destroying:Connect(function() kb:Disconnect(); hbConn:Disconnect(); LIVE.stop(); autoOn = false end)

------------------------------------------------------------------ start
showPage(1)
syncAuto()
updateHeader()
updateMini()

-- refresh daftar maksimal tiap 3 dtk bila ada data baru (hindari lag)
task.spawn(function()
	while gui.Parent do
		task.wait(3)
		if uiDirty and main.Visible and not scanning and not loading then refresh(true) end
	end
end)

-- simpan penuh berkala bila executor tanpa appendfile / ada penyimpanan yang gagal
task.spawn(function()
	while gui.Parent do
		task.wait(30)
		if fullDirty and not dbBusy and not loading and canPersist then compactDB() end
	end
end)

task.spawn(function()
	loading = true
	scanBtn.Text = "MEMUAT DB..."
	if not canPersist then
		setStatus(dbMsg ~= "" and dbMsg or "Executor tanpa file API: data hanya hidup selama sesi ini.", "warn")
	else
		setStatus("Memuat database game ini...", "warn")
	end
	local ok, n = pcall(loadDB, function(lines)
		setStatus("Memuat database... " .. fmtNum(lines) .. " baris", "warn")
	end)
	loading = false
	scanBtn.Text = "SCAN SEKARANG"
	if not ok then
		dbMsg = "Gagal memuat DB: " .. tostring(n)
		setStatus(dbMsg, "bad")
		n = 0
	end
	reindex()
	if canPersist then appendMeta() end
	refresh()
	if n > 0 then
		setStatus("Database dilanjutkan: " .. fmtNum(n) .. " objek dari sesi sebelumnya. AUTO ON.", "ok")
		toast("Lanjut: " .. fmtNum(n) .. " objek dimuat", OK)
	elseif ok then
		setStatus("Database baru untuk game ini. AUTO ON: memindai otomatis.", "ok")
	end
	-- AUTO langsung menyala: scan awal sekali, lalu objek baru dicatat terus selama kamu main
	autoOn = true
	LIVE.on = true
	syncAuto()
	startAuto()
end)

-- ================= DRAXX v5 (modul eksplorasi, peta, integritas, struktur) =================
;(function()
local V5 = { stats = {}, fails = {}, pos = {}, bad = {}, gone = 0, scanAt = nil, verified = false }
local instKey = setmetatable({}, { __mode = "k" })

local function posOf(obj)
	return safe(function()
		if obj:IsA("BasePart") then
			if obj:IsA("Terrain") then return nil end
			return obj.Position
		end
		if obj:IsA("Model") then return obj:GetPivot().Position end
		return nil
	end)
end

V5.size = 128
V5.sid = os.date("%Y%m%d%H%M%S") .. "-" .. tostring(session)
V5.dirty, V5.moves, V5.removed, V5.attr, V5.streamNew = {}, 0, 0, 0, 0
V5.cancel, V5.retry = false, {}
local instParent = setmetatable({}, { __mode = "k" })

---------------- inspeksi: catat kegagalan + properti tambahan (format JSONL tetap)
local baseFill = fill
fill = function(obj, rec, source)
	local ok, err = pcall(baseFill, obj, rec, source)
	if not ok then rec.err = safeStr(tostring(err)) end
	if safe(function() return obj:IsA("BasePart") end) then
		local o = safe(function() return fmtV3(obj.Orientation) end)
		if o then rec.props = rec.props or {}; rec.props.Orientation = o end
		local cf = safe(function() return tostring(obj.CFrame) end)
		if cf then rec.props = rec.props or {}; rec.props.CFrame = cf end
	end
	-- properti yang tidak bisa dibaca dicatat beserta alasannya
	for _, pn in ipairs(LIVE.extra[rec.class] or {}) do
		local okp, why = pcall(LIVE.getprop, obj, pn)
		if not okp then
			rec.noprop = rec.noprop or {}
			rec.noprop[pn] = safeStr(string.sub(tostring(why), 1, 80))
		end
	end
	rec.insp, rec.sid, rec.seen, rec.status = os.time(), V5.sid, os.time(), "ada"
	if source == "Workspace" then
		local p = posOf(obj)
		if p then
			rec.pos = { math.floor(p.X), math.floor(p.Y), math.floor(p.Z) }
			rec.zone = math.floor(p.X / V5.size) .. "," .. math.floor(p.Z / V5.size) .. "@" .. V5.size
		end
	end
end
local more = {
	DragDetector = { "MaxActivationDistance", "Enabled" }, RopeConstraint = { "Attachment0", "Attachment1", "Length" },
	BallSocketConstraint = { "Attachment0", "Attachment1" }, Sound = { "PlaybackSpeed" },
	ImageLabel = { "Image" }, ImageButton = { "Image" }, ScrollingFrame = { "CanvasSize" },
	Frame = { "Size", "Position" }, Animator = {}, Configuration = {}, MaterialVariant = { "BaseMaterial" },
}
for class, list in pairs(more) do LIVE.extra[class] = list end
LIVE.dv = 4 -- record lama dibaca ulang SATU kali

---------------- perubahan: pindah parent, hilang, atribut
local FIELDS = { "name", "class", "kids", "tags", "props", "attributes", "cstags", "v", "err", "noprop",
	"pos", "zone", "insp", "sid", "seen", "status" }
local function dirty(r) V5.dirty[r.key] = r end
local function moved(oldKey, newKey, newRec)
	V5.moves = V5.moves + 1
	local old = index[oldKey]
	if old then old.status, old.movedTo = "pindah", newKey; dirty(old) end
	if newRec then newRec.movedFrom = oldKey; dirty(newRec) end
end
local function reinspect(obj, key)
	local r = index[key]
	if not r then return end
	local nr = describe(obj, key, r.source, r.depth, r.kids)
	for _, f in ipairs(FIELDS) do r[f] = nr[f] end
	dirty(r)
end
local watched, watchConns, watchCount, queued = setmetatable({}, { __mode = "k" }), {}, 0, {}
local function watchAttr(obj, key)
	if watched[obj] or watchCount >= 2000 then return end
	watched[obj], watchCount = true, watchCount + 1
	local ok, conn = pcall(function()
		return obj.AttributeChanged:Connect(function()
			if queued[obj] or not LIVE.on then return end
			queued[obj] = true
			task.delay(1, function()
				queued[obj] = nil
				V5.attr = V5.attr + 1
				pcall(reinspect, obj, key)
			end)
		end)
	end)
	if ok then watchConns[#watchConns + 1] = conn end
end

---------------- scanner iteratif tanpa batas kedalaman
runScan = function(onProgress, budget)
	local out, upgraded, n = {}, {}, 0
	local stats, fails, pos, bad = {}, {}, {}, {}
	local visited = {}
	local lastYield, startedAt = os.clock(), os.time()
	local function breathe()
		local b = budget
		if lastDt > 0.07 then b = budget * 0.5 end
		if os.clock() - lastYield > b then task.wait(); lastYield = os.clock() end
	end
	local function fail(st, key, class, reason, obj)
		st.failed = st.failed + 1
		fails[#fails + 1] = { key = key, class = class, root = st.name, reason = reason }
		if st.name == "Workspace" then bad[#bad + 1] = (obj and posOf(obj)) or false end
	end

	V5.cancel = false
	local list = {}
	for _, r in ipairs(ROOTS) do list[#list + 1] = r end
	if includeNil then list[#list + 1] = "NilInstances" end

	for _, rootName in ipairs(list) do
		local t0 = os.clock()
		local st = { name = rootName, direct = 0, found = 0, inspected = 0, failed = 0, skipped = 0,
			missed = 0, pending = 0, status = "PENDING", time = os.date("%H:%M:%S") }
		stats[#stats + 1] = st
		local root, kids, cls
		if V5.cancel then
			-- dibatalkan: root ini tetap PENDING
		elseif rootName == "NilInstances" then
			local got = safe(function() return getnilinstances() end)
			if got then
				kids, cls = {}, "NilInstances"
				for _, i in ipairs(got) do if typeof(i) == "Instance" then kids[#kids + 1] = i end end
			end
		else
			root = getRoot(rootName)
			if root then
				local ok, res = pcall(function() return root:GetChildren() end)
				if ok then kids, cls = res, root.ClassName
				else st.status = "FAILED"; fail(st, rootName, "?", safeStr(tostring(res))) end
			end
		end
		if not kids then
			if st.status ~= "FAILED" and not V5.cancel then st.status = "UNKNOWN" end
		else
			st.direct = #kids
			if not index[rootName] then
				out[#out + 1] = { name = rootName, class = cls, key = rootName, source = rootName,
					depth = 0, kids = #kids, tags = {} }
			end
			local stack = {}
			local skipped = {}
			-- kunci identik dengan v4: saudara bernama kembar diurutkan lalu diberi nomor
			local function pushKids(ch, parentKey, depth)
				local names, items, dup = {}, {}, false
				for i = 1, #ch do
					local nm = safe(function() return ch[i].Name end)
					if nm then
						if names[nm] then dup = true end
						names[nm] = true
						items[#items + 1] = ch[i]
					else
						st.found = st.found + 1
						fail(st, parentKey .. SEP .. "?", "?", "Name tidak bisa dibaca")
					end
				end
				if dup then pcall(table.sort, items, lessInst) end
				local seen, batch = {}, {}
				for i = 1, #items do
					local nm = items[i].Name
					local c = (seen[nm] or 0) + 1
					seen[nm] = c
					local seg = nm
					if c > 1 then seg = nm .. DUP .. c end
					batch[i] = { items[i], parentKey .. SEP .. seg, depth }
				end
				for i = #batch, 1, -1 do stack[#stack + 1] = batch[i] end
			end

			local function visit(obj, key, depth)
				if obj == gui or (rootName == "Players" and SPECIAL[obj.Name] and obj.Parent == LP) then
					skipped[obj] = true; st.skipped = st.skipped + 1; return
				end
				local class = obj.ClassName
				if class == "Model" or class == "Actor" then
					local pl = Players:GetPlayerFromCharacter(obj)
					if pl and pl ~= LP then skipped[obj] = true; st.skipped = st.skipped + 1; return end
				end
				st.found = st.found + 1
				local prevKey, prevParent = instKey[obj], instParent[obj]
				instKey[obj], instParent[obj] = key, obj.Parent
				local ok, ch = pcall(function() return obj:GetChildren() end)
				local known = index[key]
				local rec = known
				if not known then
					rec = describe(obj, key, rootName, depth, ok and #ch or 0)
					out[#out + 1] = rec
				elseif known.v ~= LIVE.dv then
					local nr = describe(obj, key, rootName, depth, ok and #ch or 0)
					known.name, known.class, known.kids, known.tags = nr.name, nr.class, nr.kids, nr.tags
					for _, f in ipairs(FIELDS) do known[f] = nr[f] end
					upgraded[#upgraded + 1] = known
				end
				if known then
					known.seen = os.time()
					if known.status and known.status ~= "ada" then known.status = "ada"; dirty(known) end
				end
				if prevKey and prevKey ~= key and prevParent and prevParent ~= obj.Parent then moved(prevKey, key, rec) end
				if rec.attributes then watchAttr(obj, key) end
				if not ok then fail(st, key, class, "GetChildren: " .. safeStr(tostring(ch)), obj)
				elseif rec.err then fail(st, key, class, rec.err, obj)
				else st.inspected = st.inspected + 1 end
				if rootName == "Workspace" then
					local p = posOf(obj)
					if p then pos[#pos + 1] = p end
				end
				if ok and #ch > 0 then pushKids(ch, key, depth + 1) end
			end

			pushKids(kids, rootName, 1)
			while #stack > 0 do
				if V5.cancel or (gui and not gui.Parent) then break end
				local item = table.remove(stack)
				if not visited[item[1]] then
					visited[item[1]] = true
					local ok, err = pcall(visit, item[1], item[2], item[3])
					if not ok then fail(st, item[2], "?", safeStr(tostring(err)), item[1]) end
				end
				n = n + 1
				if n % 500 == 0 then onProgress(n) end
				breathe()
			end
			st.pending = #stack

			-- verifikasi: bandingkan dengan GetDescendants
			local verified = false
			if root and st.pending == 0 then
				local ok, all = pcall(function() return root:GetDescendants() end)
				if ok then
					verified = true
					for i = 1, #all do
						local d = all[i]
						if not visited[d] then
							local a = d
							while a and a ~= root and not skipped[a] do a = a.Parent end
							if not (a and skipped[a]) then
								st.missed = st.missed + 1
								if rootName == "Workspace" then bad[#bad + 1] = posOf(d) or false end
							end
						end
						if i % 500 == 0 then breathe() end
					end
				end
			end
			if V5.cancel then st.status = "PENDING"
			elseif verified and st.failed == 0 and st.missed == 0 then st.status = "COMPLETE"
			elseif st.inspected == 0 and st.failed > 0 then st.status = "FAILED"
			else st.status = "PARTIAL" end
		end
		st.duration = os.clock() - t0
	end
	V5.stats, V5.fails, V5.pos, V5.bad = stats, fails, pos, bad
	if V5.onScan then pcall(V5.onScan, startedAt) end
	return out, collectEnvironment(), upgraded
end

---------------- objek hilang / pindah (semua root yang bisa dipantau)
local function onRemoving(d)
	local key = instKey[d] or LIVE.key[d]
	if not key then return end
	local oldParent = d.Parent
	task.delay(1, function()
		local r = index[key]
		-- anak dari model yang dihapus masih punya Parent, jadi cek apakah masih di dalam game
		local inGame = safe(function() return d:IsDescendantOf(game) end, d.Parent ~= nil)
		if not inGame then
			V5.gone = V5.gone + 1
			if r then
				local streaming = r.source == "Workspace" and safe(function() return workspace.StreamingEnabled end)
				r.status = streaming and "tak_terlihat" or "hilang"
				dirty(r)
			end
		elseif d.Parent ~= oldParent then
			if r then r.status = "pindah"; dirty(r) end
			LIVE.key[d] = nil
		end
	end)
end
local rmConns = {}
for _, name in ipairs(ROOTS) do
	if name ~= "CoreGui" and name ~= "Character" then
		local ok, conn = pcall(function() return getRoot(name).DescendantRemoving:Connect(onRemoving) end)
		if ok then rmConns[#rmConns + 1] = conn end
	end
end
local baseHook = LIVE.hook
LIVE.hook = function(added) V5.streamNew = V5.streamNew + added; baseHook(added) end

-- cadangan database v4, dibuat sekali sebelum metadata v5 ditulis
if canPersist and safe(function() return isfile(DB_FILE) end) and not safe(function() return isfile(DB_FILE .. ".bak") end) then
	pcall(function() writefile(DB_FILE .. ".bak", readfile(DB_FILE)) end)
end

---------------- eksplorasi (file terpisah, per PlaceId)
local FILE = (string.find(DB_FILE, "^DRAXX_game_") and "DRAXX_" or (FOLDER .. "/"))
	.. "explore_" .. tostring(game.PlaceId) .. ".json"
local data = { size = 128, grids = {}, route = {}, sessions = {} }
local fileMsg = ""
if canPersist and safe(function() return isfile(FILE) end) then
	local raw = safe(function() return readfile(FILE) end)
	local d = raw and safe(function() return HttpService:JSONDecode(raw) end)
	if type(d) == "table" and type(d.grids) == "table" then
		data = d
		data.route, data.sessions = data.route or {}, data.sessions or {}
	else
		pcall(writefile, FILE .. ".rusak", raw or "")
		fileMsg = "File eksplorasi rusak, dicadangkan ke .rusak"
	end
end
local sess = { start = os.time(), last = os.time(), zones = 0, targets = 0, respawns = 0, list = {}, done = {} }
data.sessions[#data.sessions + 1] = sess
while #data.sessions > 10 do table.remove(data.sessions, 1) end

data.blocked = data.blocked or {}
V5.size = data.size
local me, target, skip, lastChar = nil, nil, {}, nil
local zoneBad = {}
local zoneObjs = {}

local function zones()
	local k = tostring(data.size)
	data.grids[k] = data.grids[k] or {}
	return data.grids[k]
end
local function cell(x, z) return math.floor(x / data.size), math.floor(z / data.size) end
local function zid(i, k) return i .. "," .. k end
local function center(i, k) return (i + 0.5) * data.size, (k + 0.5) * data.size end

local function blocked()
	local k = tostring(data.size)
	data.blocked[k] = data.blocked[k] or {}
	return data.blocked[k]
end

local function countObjects()
	zoneObjs, zoneBad = {}, {}
	for _, p in ipairs(V5.bad) do
		if p then
			local id = zid(cell(p.X, p.Z))
			zoneBad[id] = (zoneBad[id] or 0) + 1
		end
	end
	for _, p in ipairs(V5.pos) do
		local id = zid(cell(p.X, p.Z))
		zoneObjs[id] = (zoneObjs[id] or 0) + 1
	end
end

-- VISITED != SCANNED: butuh scan yang mulai SETELAH zona dikunjungi, tanpa objek gagal/terlewat
V5.onScan = function(startedAt)
	countObjects()
	local unknownBad = false
	for _, p in ipairs(V5.bad) do if not p then unknownBad = true end end
	data.roots = V5.stats
	local streaming = safe(function() return workspace.StreamingEnabled end)
	local ws
	for _, st in ipairs(V5.stats) do if st.name == "Workspace" then ws = st end end
	if not ws or ws.pending > 0 or ws.status == "FAILED" or ws.status == "UNKNOWN" then return end
	for id, z in pairs(zones()) do
		local i, k = string.match(id, "^(%-?%d+),(%-?%d+)$")
		i, k = tonumber(i), tonumber(k)
		local near = true
		if streaming then
			near = false
			if me then
				local a, b = cell(me.x, me.z)
				near = math.abs(a - i) <= 1 and math.abs(b - k) <= 1
			end
		end
		if z.t <= startedAt and near then
			local nb = zoneBad[id] or 0
			if nb > 0 and nb >= (zoneObjs[id] or 0) then z.st = "failed"
			elseif nb > 0 or unknownBad then z.st = "partial"
			else z.st = "scanned" end
		end
	end
end

local function track()
	local char = LP.Character
	local hrp = char and char:FindFirstChild("HumanoidRootPart")
	if not hrp then me = nil; return end
	local respawn = lastChar ~= nil and char ~= lastChar
	if respawn then sess.respawns = sess.respawns + 1 end
	lastChar = char
	local p, look = hrp.Position, hrp.CFrame.LookVector
	me = { x = p.X, y = p.Y, z = p.Z, lx = look.X, lz = look.Z }
	sess.last = os.time()
	if not sess.sx then sess.sx, sess.sz = math.floor(p.X), math.floor(p.Z) end
	sess.ex, sess.ez = math.floor(p.X), math.floor(p.Z)
	local last = data.route[#data.route]
	if not last or respawn or (p.X - last[1]) ^ 2 + (p.Z - last[2]) ^ 2 > 64 then
		-- elemen ke-3 = 1 berarti awal segmen baru (respawn / sesi baru)
		local brk = (respawn or not V5.routed) and 1 or 0
		V5.routed = true
		data.route[#data.route + 1] = { math.floor(p.X), math.floor(p.Z), brk, sess.start }
		while #data.route > 600 do table.remove(data.route, 1) end
	end
	local i, k = cell(p.X, p.Z)
	local id = zid(i, k)
	local z = zones()[id]
	if not z then
		z = { t = os.time(), st = "visited" }
		zones()[id] = z
		sess.zones = sess.zones + 1
		if #sess.list < 200 then sess.list[#sess.list + 1] = id end
	end
	z.last = os.time()
	if target == id then
		sess.targets = sess.targets + 1
		sess.done[#sess.done + 1] = id
		target = nil
		toast("Target tercapai", OK)
	end
end

-- kandidat: zona berisi objek yang diketahui + tetangga zona yang dikunjungi
local function candidates()
	local set, vis, no = {}, zones(), blocked()
	for id in pairs(zoneObjs) do if not vis[id] then set[id] = true end end
	for id in pairs(vis) do
		local i, k = string.match(id, "^(%-?%d+),(%-?%d+)$")
		i, k = tonumber(i), tonumber(k)
		for _, d in ipairs({ { 1, 0 }, { -1, 0 }, { 0, 1 }, { 0, -1 } }) do
			local n = zid(i + d[1], k + d[2])
			if not vis[n] then set[n] = true end
		end
	end
	local arr = {}
	for id in pairs(set) do
		if no[id] then set[id] = nil end
	end
	for id in pairs(set) do
		local i, k = string.match(id, "^(%-?%d+),(%-?%d+)$")
		local x, z = center(tonumber(i), tonumber(k))
		local d = me and math.sqrt((x - me.x) ^ 2 + (z - me.z) ^ 2) or 0
		arr[#arr + 1] = { id = id, x = x, z = z, d = d }
	end
	table.sort(arr, function(a, b) if a.d ~= b.d then return a.d < b.d end return a.id < b.id end)
	return arr
end

local DIRS = { "UTARA", "TIMUR LAUT", "TIMUR", "TENGGARA", "SELATAN", "BARAT DAYA", "BARAT", "BARAT LAUT" }
local REL = { "DEPAN", "DEPAN-KANAN", "KANAN", "BELAKANG-KANAN", "BELAKANG", "BELAKANG-KIRI", "KIRI", "DEPAN-KIRI" }
-- sudut searah jarum jam dari Utara (-Z)
local function bearing(dx, dz) return math.deg(math.atan(dx, -dz)) % 360 end
if math.atan2 then bearing = function(dx, dz) return math.deg(math.atan2(dx, -dz)) % 360 end end
local function sector(deg) return math.floor((deg % 360 + 22.5) / 45) % 8 + 1 end

local function targetInfo()
	if not target or not me then return nil end
	local i, k = string.match(target, "^(%-?%d+),(%-?%d+)$")
	local x, z = center(tonumber(i), tonumber(k))
	local deg = bearing(x - me.x, z - me.z)
	return { x = x, z = z, d = math.sqrt((x - me.x) ^ 2 + (z - me.z) ^ 2),
		dir = DIRS[sector(deg)], rel = REL[sector(deg - bearing(me.lx, me.lz))] }
end

local function coverage()
	local v, s, p = 0, 0, 0
	for _, z in pairs(zones()) do
		v = v + 1
		if z.st == "scanned" then s = s + 1 elseif z.st == "partial" or z.st == "failed" then p = p + 1 end
	end
	local u = #candidates()
	return v, s, p, u
end

local function save()
	if not canPersist then return end
	local ok = pcall(function() writefile(FILE, HttpService:JSONEncode(data)) end)
	if not ok then fileMsg = "Gagal menyimpan file eksplorasi" end
end

---------------- UI: dua tab baru di dalam jendela DRAXX
local mapPage = make("Frame", { Size = UDim2.fromScale(1, 1), BackgroundTransparency = 1, Visible = false }, content, 0)
local checkPage = make("Frame", { Size = UDim2.fromScale(1, 1), BackgroundTransparency = 1, Visible = false }, content, 0)
local treePage = make("Frame", { Size = UDim2.fromScale(1, 1), BackgroundTransparency = 1, Visible = false }, content, 0)
for _, e in ipairs({ { mapPage, "PETA" }, { checkPage, "INTEGRITAS" }, { treePage, "STRUKTUR" } }) do
	local idx = #pages + 1
	pages[idx] = e[1]
	navBtns[idx] = make("TextButton", { Text = e[2], BackgroundColor3 = ACCENT, BackgroundTransparency = 1,
		TextColor3 = MUTED, Font = Enum.Font.GothamBold, TextSize = 11, AutoButtonColor = false }, navBox, 6)
	navBtns[idx].Activated:Connect(function() showPage(idx) end)
end
for i, b in ipairs(navBtns) do
	b.Position, b.Size = UDim2.fromOffset(2 + (i - 1) * 90, 2), UDim2.fromOffset(88, 22)
end

local MW, MH = 336, 188
local map = make("Frame", { Size = UDim2.fromOffset(MW, MH), BackgroundColor3 = PANEL, ClipsDescendants = true }, mapPage, 6)
local side = label("", UDim2.fromOffset(342, 0), UDim2.fromOffset(202, 188), mapPage, TEXT, Enum.Font.Gotham, 10)
side.TextWrapped, side.TextYAlignment = true, Enum.TextYAlignment.Top

local view = { px = 24, ox = 0, oz = 0, grid = true, labels = false, route = true, target = true }
local pool, used = {}, 0
local function piece(x, y, w, h, color, rot, text, trans, z)
	used = used + 1
	local f = pool[used]
	if not f then
		f = make("TextLabel", { Font = Enum.Font.GothamBold, TextSize = 8, TextColor3 = TEXT,
			AnchorPoint = Vector2.new(0.5, 0.5) }, map, 0)
		pool[used] = f
	end
	f.Position, f.Size = UDim2.fromOffset(x, y), UDim2.fromOffset(w, h)
	f.BackgroundColor3, f.BackgroundTransparency = color, trans or 0
	f.Rotation, f.Text, f.ZIndex, f.Visible = rot or 0, text or "", z or 1, true
end

local COL = { visited = ACCENT, scanned = OK, partial = Color3.fromRGB(255, 140, 40), scanning = Color3.fromRGB(255, 225, 60),
	none = Color3.fromRGB(80, 85, 100), failed = BAD }

local function drawMap()
	used = 0
	local cx, cz = (me and me.x or 0) + view.ox, (me and me.z or 0) + view.oz
	local s = view.px / data.size
	local function sx(x) return (x - cx) * s + MW / 2 end
	local function sy(z) return (z - cz) * s + MH / 2 end
	local vis = zones()
	local a, b = cell(cx - MW / 2 / s, cz - MH / 2 / s)
	local c, d = cell(cx + MW / 2 / s, cz + MH / 2 / s)
	local mi, mk
	if me then mi, mk = cell(me.x, me.z) end
	for i = a, c do
		for k = b, d do
			local id = zid(i, k)
			local z = vis[id]
			if z or zoneObjs[id] then
				local st = z and z.st or "none"
				if scanning and i == mi and k == mk then st = "scanning" end
				local x, y = center(i, k)
				local size = view.px - (view.grid and 1 or 0)
				piece(sx(x), sy(y), size, size, COL[st], 0, view.labels and id or "", 0.45)
			end
		end
	end
	local function line(x1, y1, x2, y2, color)
		local dx, dy = x2 - x1, y2 - y1
		local deg = (bearing(dx, dy) - 90) % 360
		piece((x1 + x2) / 2, (y1 + y2) / 2, math.sqrt(dx * dx + dy * dy), 2, color, deg, "", 0, 2)
	end
	if view.route then
		for i = math.max(2, #data.route - 120), #data.route do
			local p, q = data.route[i - 1], data.route[i]
			if q[3] ~= 1 then line(sx(p[1]), sy(p[2]), sx(q[1]), sy(q[2]), q[4] == sess.start and TEXT or MUTED) end
		end
	end
	local t = targetInfo()
	if view.target and t then
		if view.route then line(sx(me.x), sy(me.z), sx(t.x), sy(t.z), WARN) end
		piece(sx(t.x), sy(t.z), 10, 10, BAD, 45, "", 0, 3)
	end
	if me then piece(sx(me.x), sy(me.z), 16, 16, TEXT, bearing(me.lx, me.lz), "▲", 1, 4) end
	for i = used + 1, #pool do pool[i].Visible = false end

	local v, sc, pt, un = coverage()
	local lines = {
		me and string.format("<b>Posisi</b> %.0f, %.0f, %.0f", me.x, me.y, me.z) or "<b>Posisi</b> karakter belum ada",
		me and ("<b>Zona</b> " .. zid(mi, mk) .. "  (ukuran " .. data.size .. ")") or "",
		string.format("<b>Dikunjungi</b> %d  <b>Scanned</b> %d  <b>Partial</b> %d", v, sc, pt),
		string.format("<b>Belum (kandidat)</b> %d", un),
		string.format("<b>Coverage</b> %.1f%% dari %d zona diketahui", sc / math.max(1, v + un) * 100, v + un),
	}
	if t then
		lines[#lines + 1] = string.format("\n<b>TARGET %s</b>\n%.0f, %.0f\n~%.0f stud (garis lurus)\n%s | %s",
			target, t.x, t.z, t.d, t.dir, t.rel)
	end
	if safe(function() return workspace.StreamingEnabled end) then
		lines[#lines + 1] = "\nStreaming aktif: peta hanya perkiraan"
	end
	if fileMsg ~= "" then lines[#lines + 1] = fileMsg end
	side.Text = table.concat(lines, "\n")
end

local function pick(nextOne)
	if nextOne and target then skip[target] = true end
	local arr = candidates()
	target = nil
	for _, c in ipairs(arr) do
		if not skip[c.id] then target = c.id; break end
	end
	if not target and arr[1] then skip = {}; target = arr[1].id end
	if not target then toast("Belum ada kandidat zona", WARN) end
end

local function tool(parent, col, row, w, text, fn)
	local b = button(text, UDim2.fromOffset(col, 192 + row * 31), UDim2.fromOffset(w, 28), parent)
	b.Activated:Connect(function() fn(b); drawMap() end)
	return b
end
tool(mapPage, 0, 0, 40, "+", function() view.px = math.min(64, view.px + 6) end)
tool(mapPage, 44, 0, 40, "-", function() view.px = math.max(12, view.px - 6) end)
for i, d in ipairs({ { "◀", -1, 0 }, { "▲", 0, -1 }, { "▼", 0, 1 }, { "▶", 1, 0 } }) do
	tool(mapPage, 88 + (i - 1) * 38, 0, 34, d[1], function()
		view.ox, view.oz = view.ox + d[2] * data.size * 2, view.oz + d[3] * data.size * 2
	end)
end
tool(mapPage, 240, 0, 96, "KE PEMAIN", function() view.ox, view.oz = 0, 0 end)
tool(mapPage, 342, 0, 64, "TARGET", function() pick(false) end)
tool(mapPage, 410, 0, 64, "NEXT", function() pick(true) end)
tool(mapPage, 478, 0, 66, "CLEAR", function() target = nil end)
tool(mapPage, 0, 1, 60, "GRID", function() view.grid = not view.grid end)
tool(mapPage, 64, 1, 60, "LABEL", function() view.labels = not view.labels end)
tool(mapPage, 128, 1, 60, "RUTE", function() view.route = not view.route end)
tool(mapPage, 192, 1, 78, "TANDA TGT", function() view.target = not view.target end)
local SIZES = { 64, 128, 256 }
local function setSize(n)
	data.size, V5.size, target, skip = n, n, nil, {}
	countObjects()
end
tool(mapPage, 274, 1, 62, "GRID " .. data.size, function(b)
	local n = SIZES[1]
	for i, v in ipairs(SIZES) do if v == data.size then n = SIZES[i % #SIZES + 1] end end
	setSize(n)
	b.Text = "GRID " .. n
end)
local STATUS = { visited = "VISITED", scanned = "SCANNED", partial = "PARTIAL", failed = "FAILED" }
local function zoneList()
	local rows, seen = {}, {}
	local function add(id, status)
		if seen[id] then return end
		seen[id] = true
		local i, k = string.match(id, "^(%-?%d+),(%-?%d+)$")
		i, k = tonumber(i), tonumber(k)
		local z = zones()[id]
		local x, w = center(i, k)
		local total, nb = zoneObjs[id] or 0, zoneBad[id] or 0
		rows[#rows + 1] = string.format("%s  %s  pusat %.0f,%.0f  batas X %d..%d Z %d..%d  objek %d  ok %d  gagal %d  %s  verifikasi %s",
			id, status, x, w, i * data.size, (i + 1) * data.size, k * data.size, (k + 1) * data.size, total,
			math.max(0, total - nb), nb, z and os.date("%H:%M:%S", z.last or z.t) or "-",
			status == "SCANNED" and "LULUS" or "BELUM")
	end
	local mine
	if me then mine = zid(cell(me.x, me.z)) end
	for id, z in pairs(zones()) do add(id, (scanning and id == mine) and "SCANNING" or STATUS[z.st] or "UNKNOWN") end
	for id in pairs(blocked()) do add(id, "UNKNOWN") end
	for _, c in ipairs(candidates()) do add(c.id, "UNEXPLORED") end
	table.sort(rows)
	local x1, x2, z1, z2
	for _, p in ipairs(V5.pos) do
		x1, x2 = math.min(x1 or p.X, p.X), math.max(x2 or p.X, p.X)
		z1, z2 = math.min(z1 or p.Z, p.Z), math.max(z2 or p.Z, p.Z)
	end
	if x1 then
		table.insert(rows, 1, string.format("PERKIRAAN AREA dari objek yang tersedia: X %.0f..%.0f  Z %.0f..%.0f\n", x1, x2, z1, z2))
	end
	return table.concat(rows, "\n")
end
local function history()
	local out = { "Titik rute tersimpan: " .. #data.route }
	for i, s in ipairs(data.sessions) do
		out[#out + 1] = string.format("\nSesi %d  %s  durasi %d dtk  respawn %d\n  awal %s,%s  akhir %s,%s\n  zona baru %d: %s\n  target selesai %d: %s",
			i, os.date("%d/%m %H:%M", s.start), s.last - s.start, s.respawns, tostring(s.sx), tostring(s.sz),
			tostring(s.ex), tostring(s.ez), s.zones, table.concat(s.list or {}, " "), s.targets, table.concat(s.done or {}, " "))
	end
	local done = {}
	for id, z in pairs(zones()) do if z.st == "scanned" then done[#done + 1] = id end end
	table.sort(done)
	out[#out + 1] = "\nZona SCANNED: " .. table.concat(done, " ")
	return table.concat(out, "\n")
end
tool(mapPage, 342, 1, 99, "DAFTAR ZONA", function() showDetail("Grid coverage", zoneList(), nil) end)
tool(mapPage, 445, 1, 99, "RIWAYAT", function() showDetail("Riwayat eksplorasi", history(), nil) end)

-- ukuran grid bebas + tandai target tak terjangkau
local sizeBox = make("TextBox", { PlaceholderText = "grid bebas", Text = "", ClearTextOnFocus = false,
	Position = UDim2.fromOffset(2, 2), Size = UDim2.fromOffset(62, 20), BackgroundColor3 = BG, TextColor3 = TEXT,
	Font = Enum.Font.Code, TextSize = 10, ZIndex = 8 }, map)
sizeBox.FocusLost:Connect(function()
	local n = tonumber(sizeBox.Text)
	if n then setSize(math.floor(math.clamp(n, 16, 2048))); drawMap() end
end)
local blockBtn = button("TAK TERJANGKAU", UDim2.fromOffset(238, 2), UDim2.fromOffset(96, 20), map)
blockBtn.TextSize, blockBtn.ZIndex = 9, 8
blockBtn.Activated:Connect(function()
	if target then blocked()[target] = true; target = nil; pick(false); drawMap() end
end)

-- geser peta dengan jari / mouse
map.Active = true
local drag, last
map.InputBegan:Connect(function(i)
	if i.UserInputType == Enum.UserInputType.Touch or i.UserInputType == Enum.UserInputType.MouseButton1 then
		drag, last = i, i.Position
	end
end)
local d1 = UIS.InputChanged:Connect(function(i)
	if drag and (i == drag or i.UserInputType == Enum.UserInputType.MouseMovement) then
		local sc = main:FindFirstChildOfClass("UIScale")
		local k = data.size / view.px / (sc and sc.Scale or 1)
		view.ox, view.oz = view.ox - (i.Position.X - last.X) * k, view.oz - (i.Position.Y - last.Y) * k
		last = i.Position
		drawMap()
	end
end)
local d2 = UIS.InputEnded:Connect(function(i)
	if drag and (i == drag or i.UserInputType == Enum.UserInputType.MouseButton1) then drag = nil end
end)
gui.Destroying:Connect(function() d1:Disconnect(); d2:Disconnect() end)

local function report()
	local out = { "ROOT                 STATUS    anak  temu  ok  gagal lewat luput pending  dtk" }
	for _, s in ipairs(V5.stats) do
		out[#out + 1] = string.format("%-20s %-9s %d / %d / %d / %d / %d / %d / %d / %.2f  (%s)", s.name, s.status,
			s.direct, s.found, s.inspected, s.failed, s.skipped, s.missed, s.pending, s.duration or 0, s.time)
	end
	if #V5.stats == 0 then out = { "Belum ada scan v5. Tekan SCAN ULANG." } end
	out[#out + 1] = string.format("\nSesi %s | hilang %d | pindah %d | atribut berubah %d | baru lewat LIVE %d", V5.sid,
		V5.gone, V5.moves, V5.attr, V5.streamNew)
	if safe(function() return workspace.StreamingEnabled end) then
		out[#out + 1] = "StreamingEnabled AKTIF: COMPLETE hanya berarti lengkap untuk yang sedang ada di client."
	end
	out[#out + 1] = "\nOBJEK GAGAL (" .. #V5.fails .. ")"
	for i = 1, math.min(150, #V5.fails) do
		local f = V5.fails[i]
		out[#out + 1] = pathOf(f) .. " [" .. f.class .. "] " .. f.root .. ": " .. f.reason .. "  (dicoba ulang " .. (V5.retry[f.key] or 0) .. "x)"
	end
	return table.concat(out, "\n")
end
local info = label("", UDim2.fromOffset(4, 0), UDim2.fromOffset(540, 210), checkPage, TEXT, Enum.Font.Code, 10)
info.RichText, info.TextYAlignment, info.TextTruncate = false, Enum.TextYAlignment.Top, Enum.TextTruncate.AtEnd
local function drawCheck()
	local out = {}
	for _, s in ipairs(V5.stats) do
		out[#out + 1] = string.format("%s: %s %d/%d", s.name, s.status, s.inspected, s.found)
	end
	local half = math.ceil(#out / 2)
	for i = 1, half do out[i] = string.format("%-40s %s", out[i], out[i + half] or "") end
	for i = #out, half + 1, -1 do out[i] = nil end
	out[#out + 1] = "Gagal: " .. #V5.fails .. "   Hilang: " .. V5.gone
	info.Text = table.concat(out, "\n")
end
button("LAPORAN LENGKAP", UDim2.fromOffset(0, 220), UDim2.fromOffset(180, 32), checkPage).Activated:Connect(function()
	showDetail("Integritas scan", report(), nil)
end)
button("COBA ULANG YANG GAGAL", UDim2.fromOffset(184, 220), UDim2.fromOffset(180, 32), checkPage).Activated:Connect(function()
	for _, f in ipairs(V5.fails) do
		V5.retry[f.key] = (V5.retry[f.key] or 0) + 1
		if index[f.key] then index[f.key].v = nil end
	end
	triggerScan()
end)
button("STOP SCAN", UDim2.fromOffset(368, 220), UDim2.fromOffset(86, 32), checkPage).Activated:Connect(function()
	V5.cancel = true
end)
button("SCAN ULANG", UDim2.fromOffset(458, 220), UDim2.fromOffset(86, 32), checkPage, true).Activated:Connect(function()
	triggerScan()
end)

---------------- struktur map: klasifikasi + entitas + hierarki
local WORDS = {
	Bangunan = { "building", "house", "rumah", "gedung", "shop", "tower", "wall", "roof", "door" },
	Ruangan = { "room", "ruang", "kamar", "hall", "lobby" }, Jalan = { "road", "street", "jalan", "path", "sidewalk" },
	Jembatan = { "bridge", "jembatan" }, Terrain = { "terrain", "ground", "baseplate", "mountain", "hill" },
	Vegetasi = { "tree", "bush", "grass", "plant", "flower", "pohon", "leaf", "leaves" },
	Kendaraan = { "vehicle", "car", "truck", "boat", "bike", "mobil", "motor" }, NPC = { "npc", "enemy", "mob", "boss" },
	Spawn = { "spawn" }, Checkpoint = { "checkpoint", "stage" }, Batas = { "boundary", "barrier", "border", "invisiblewall", "invisible wall", "killbrick" },
	Lingkungan = { "environment", "weather", "sky", "water" }, ["Bawah tanah"] = { "underground", "cave", "tunnel", "basement", "sewer" },
	Dekorasi = { "decor", "prop", "lamp", "chair", "table", "fence", "rock", "sign" },
}
local ORDER = { "NPC", "Kendaraan", "Spawn", "Checkpoint", "Jembatan", "Bawah tanah", "Batas", "Vegetasi", "Jalan",
	"Ruangan", "Bangunan", "Terrain", "Lingkungan", "Dekorasi" }
local STRONG = { SpawnLocation = "Spawn", Terrain = "Terrain", VehicleSeat = "Kendaraan", Humanoid = "NPC",
	Sky = "Lingkungan", Atmosphere = "Lingkungan", Clouds = "Lingkungan", ProximityPrompt = "Interaktif",
	ClickDetector = "Interaktif", DragDetector = "Interaktif", Seat = "Interaktif" }
local flags = {} -- key leluhur -> { hum = , car = , touch = }

-- kata harus utuh/awal kata: "car" tidak cocok dengan "carpet"
local function hasWord(text, word)
	text = " " .. string.lower((string.gsub(text, "(%l)(%u)", "%1 %2"))) .. " "
	return string.find(text, "[^%a]" .. word .. "s?[^%a]") ~= nil
end

local function classify(r)
	if STRONG[r.class] then return STRONG[r.class], "HIGH" end
	local f = flags[r.key]
	if f and f.hum then return "NPC", "HIGH" end
	if f and f.car then return "Kendaraan", "HIGH" end
	if r.source ~= "Workspace" and r.source ~= "Lighting" then return "Lain-lain", "HIGH" end
	local parent = string.match(r.key or "", "([^" .. SEP .. "]+)" .. SEP .. "[^" .. SEP .. "]*$") or ""
	local extra = table.concat(r.cstags or {}, " ")
	for k, v in pairs(r.attributes or {}) do extra = extra .. " " .. k .. " " .. tostring(v) end
	local best, score = nil, 0
	for _, cat in ipairs(ORDER) do
		local n = 0
		for _, text in ipairs({ r.name or "", parent, extra }) do
			for _, w in ipairs(WORDS[cat]) do
				if hasWord(text, w) then n = n + 1; break end
			end
		end
		if n > score then best, score = cat, n end
	end
	local p = r.props or {}
	if p.Transparency == 1 and p.CanCollide == true and p.Size then
		local x, y, z = string.match(p.Size, "([%d%.]+), ([%d%.]+), ([%d%.]+)")
		if x and math.max(tonumber(x), tonumber(y), tonumber(z)) > 50 then
			if best == "Batas" then score = score + 1 elseif not best then best, score = "Batas", 1 end
		end
	end
	if f and f.touch and not best then return "Interaktif", "MEDIUM" end
	if best then return best, score >= 2 and "MEDIUM" or "LOW" end
	return "UNKNOWN", "LOW"
end

local function entity(r)
	if r.class ~= "Model" then return nil end
	if r.source == "Character" or r.name == LP.Name and flags[r.key] and flags[r.key].hum then return "Karakter Pemain" end
	local f = flags[r.key]
	if f and f.car then return "Kendaraan" end
	if f and f.hum then return "NPC" end
	if f and f.part then return "Model Lingkungan" end
	return "Model Tak Dikenal"
end

local flagCount = -1
local function buildFlags()
	if flagCount == #records then return end
	flags = {}
	for i, r in ipairs(records) do
		local kind
		if r.class == "Humanoid" then kind = "hum" elseif r.class == "VehicleSeat" then kind = "car"
		elseif r.class == "ProximityPrompt" or r.class == "ClickDetector" then kind = "touch"
		elseif r.class == "Part" or r.class == "MeshPart" or r.class == "UnionOperation" then kind = "part" end
		if kind then
			local key = r.key
			-- Humanoid hanya menandai Model induk langsung; yang lain naik sampai di bawah root
			repeat
				key = string.match(key, "^(.*)" .. SEP .. "[^" .. SEP .. "]*$")
				if not key or not string.find(key, SEP, 1, true) then break end
				flags[key] = flags[key] or {}
				flags[key][kind] = true
			until kind == "hum" or kind == "touch"
		end
		if i % 3000 == 0 then task.wait() end
	end
	flagCount = #records
end

local baseView = viewRec
viewRec = function(r)
	buildFlags()
	local t = baseView(r)
	t.category, t.confidence = classify(r)
	t.entity = entity(r)
	t.status, t.zone, t.position, t.skippedProps = r.status, r.zone, r.pos, r.noprop
	t.lastSeen, t.lastInspected, t.scanSession = r.seen, r.insp, r.sid
	t.movedFrom, t.movedTo, t.verification = r.movedFrom, r.movedTo, r.err and "GAGAL: " .. r.err or "OK"
	return t
end

-- records terurut menurut key, jadi keturunan sebuah key selalu berurutan
local function childrenOf(key)
	local prefix = key .. SEP
	local lo, hi = 1, #records + 1
	while lo < hi do
		local mid = math.floor((lo + hi) / 2)
		if records[mid].key < prefix then lo = mid + 1 else hi = mid end
	end
	local out = {}
	while records[lo] and string.sub(records[lo].key, 1, #prefix) == prefix do
		if not string.find(records[lo].key, SEP, #prefix + 1, true) then out[#out + 1] = records[lo] end
		lo = lo + 1
	end
	return out
end

local T = { mode = "tree", key = nil, pick = nil, page = 1, items = {}, busy = false }
local rows = {}
local head = label("", UDim2.fromOffset(4, 30), UDim2.fromOffset(536, 18), treePage, MUTED, Enum.Font.Gotham, 10)
head.RichText = false

local function drawTree()
	local per = 6
	local pageCount = math.max(1, math.ceil(#T.items / per))
	T.page = math.clamp(T.page, 1, pageCount)
	for i = 1, per do
		local it = T.items[(T.page - 1) * per + i]
		rows[i].Visible = it ~= nil
		if it then rows[i].Text = it.text end
	end
	head.Text = (T.key and pathOf({ key = T.key }) or T.pick or "(akar)") .. "   " .. #T.items .. " item, hal " .. T.page .. "/" .. pageCount
end

local function load()
	if T.busy or loading then return end
	T.busy = true
	buildFlags()
	local items = {}
	if T.mode == "tree" then
		local list = {}
		if T.key then list = childrenOf(T.key)
		else for _, n in ipairs(ROOTS) do if index[n] then list[#list + 1] = index[n] end end end
		for _, r in ipairs(list) do
			local cat, conf = classify(r)
			items[#items + 1] = { rec = r, text = "  " .. r.name .. "  [" .. r.class .. "]  " .. cat .. " " .. conf }
		end
	else
		local group = {}
		for i, r in ipairs(records) do
			local cat, conf
			if T.mode == "cat" then
				if r.source == "Workspace" or r.source == "Lighting" then cat, conf = classify(r) end
			else
				cat, conf = entity(r), ""
			end
			if cat then
				if T.pick == cat then
					items[#items + 1] = { rec = r, text = "  " .. r.name .. "  [" .. r.class .. "] " .. conf .. "  " .. pathOf(r) }
				end
				group[cat] = (group[cat] or 0) + 1
			end
			if i % 3000 == 0 then task.wait() end
		end
		if not T.pick then
			for cat, n in pairs(group) do items[#items + 1] = { group = cat, text = "  " .. cat .. "  (" .. n .. ")" } end
			table.sort(items, function(a, b) return a.text < b.text end)
		end
	end
	T.items, T.busy = items, false
	drawTree()
end

for i = 1, 6 do
	rows[i] = button("", UDim2.fromOffset(0, 50 + (i - 1) * 28), UDim2.fromOffset(544, 26), treePage)
	rows[i].TextXAlignment, rows[i].TextTruncate = Enum.TextXAlignment.Left, Enum.TextTruncate.AtEnd
	rows[i].Visible = false
	rows[i].Activated:Connect(function()
		local it = T.items[(T.page - 1) * 6 + i]
		if not it then return end
		if it.group then T.pick, T.page = it.group, 1; load()
		elseif #childrenOf(it.rec.key) > 0 then
			-- dari kategori/entitas, masuk ke hierarki objek itu (struktur NPC dll.)
			T.mode, T.key, T.pick, T.page = "tree", it.rec.key, nil, 1
			load()
		else showRec(it.rec) end
	end)
end
for i, d in ipairs({ { "HIERARKI", "tree" }, { "KATEGORI", "cat" }, { "ENTITAS / NPC", "ent" } }) do
	button(d[1], UDim2.fromOffset((i - 1) * 182, 0), UDim2.fromOffset(180, 26), treePage).Activated:Connect(function()
		T.mode, T.key, T.pick, T.page = d[2], nil, nil, 1
		load()
	end)
end
local function foot(x, w, text, fn)
	button(text, UDim2.fromOffset(x, 222), UDim2.fromOffset(w, 30), treePage).Activated:Connect(fn)
end
foot(0, 100, "NAIK", function()
	if T.key then T.key = string.match(T.key, "^(.*)" .. SEP .. "[^" .. SEP .. "]*$") end
	T.pick, T.page = nil, 1
	load()
end)
foot(104, 100, "DETAIL", function() if T.key and index[T.key] then showRec(index[T.key]) end end)
foot(208, 60, "<", function() T.page = T.page - 1; drawTree() end)
foot(272, 60, ">", function() T.page = T.page + 1; drawTree() end)
foot(336, 208, "INSPEKSI ULANG SEMUA", function()
	for _, r in ipairs(records) do r.v = nil end
	triggerScan()
end)

local alive = true
gui.Destroying:Connect(function() alive = false; for _, c in ipairs(rmConns) do c:Disconnect() end
	for _, c in ipairs(watchConns) do c:Disconnect() end
	save() end)
task.spawn(function()
	local lastSave, idle, px, pz = os.clock(), 0, 0, 0
	while alive and gui.Parent do
		pcall(track)
		if me and math.abs(me.x - px) + math.abs(me.z - pz) < 1 then idle = idle + 1 else idle = 0 end
		if me then px, pz = me.x, me.z end
		if main.Visible and mapPage.Visible then pcall(drawMap) end
		if main.Visible and checkPage.Visible then pcall(drawCheck) end
		local wrote = false
		for key, r in pairs(V5.dirty) do
			if index[key] == r then pending[#pending + 1] = r; wrote = true end
			V5.dirty[key] = nil
		end
		if wrote then flushDB() end
		if os.clock() - lastSave > 20 then save(); lastSave = os.clock() end
		task.wait(idle > 6 and 1.5 or 0.5)
	end
end)
task.spawn(function() -- scan pertama dengan mesin v5 setelah database selesai dimuat
	while alive and (loading or scanning) do task.wait(0.5) end
	if alive then triggerScan() end
end)

V5.api = { classify = classify, entity = entity, buildFlags = buildFlags, childrenOf = childrenOf, load = load, T = T,
	setSize = setSize, zoneList = zoneList, history = history, track = track, pick = pick, draw = drawMap, check = drawCheck, report = report, data = data,
	target = function() return target, targetInfo() end, zones = zones, save = save }
end)()
