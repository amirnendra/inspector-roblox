--[[
	DRAXX MAP INSPECTOR v3.0  (read-only)
	- Hanya MEMBACA objek yang tereplikasi ke client. Tidak mengubah game,
	  tidak memanggil remote, tidak menjalankan script apa pun.
	- Data scan disimpan 1 file per game: DRAXX_Inspector/game_<PlaceId>.ndjson
	  (otomatis dimuat lagi saat kamu masuk game yang sama, scan lanjut menambah).
	- Minimize -> muncul dock melayang (info objek baru + tombol SCAN / AUTO / BUKA).
	- Shortcut keyboard: RightShift = minimize / buka.
	- Script Viewer: ambil script dari link/clipboard -> hanya ditampilkan &
	  dianalisis statis (TIDAK PERNAH dijalankan).
]]

local Players = game:GetService("Players")
local HttpService = game:GetService("HttpService")
local UIS = game:GetService("UserInputService")
local CollectionService = game:GetService("CollectionService")
local MarketplaceService = game:GetService("MarketplaceService")
local LP = Players.LocalPlayer
local PlayerGui = LP:WaitForChild("PlayerGui")

local VERSION = "3.0"
local FOLDER = "DRAXX_Inspector"
local DB_FILE = FOLDER .. "/game_" .. tostring(game.PlaceId) .. ".ndjson"
local PER_PAGE = 40
local CODE_PAGE = 150
local MAX_FETCH = 1500000
local SEP, DUP = "\1", "\2"
local DELAYS = { 1, 3, 5, 15, 30, 60 }

------------------------------------------------------------------ util
local function safe(fn, default)
	local ok, v = pcall(fn)
	if ok then return v end
	return default
end

local function esc(s)
	return (tostring(s):gsub("&", "&amp;"):gsub("<", "&lt;"):gsub(">", "&gt;"))
end

local function clean(v)
	local t = typeof(v)
	if t == "number" then
		if v ~= v or v == math.huge or v == -math.huge then return tostring(v) end
		return v
	elseif t == "string" or t == "boolean" then
		return v
	end
	return tostring(v)
end

local function fmtV3(v) return string.format("%.2f, %.2f, %.2f", v.X, v.Y, v.Z) end
local function fmtColor(c)
	return string.format("#%02X%02X%02X", math.floor(c.R * 255 + 0.5), math.floor(c.G * 255 + 0.5), math.floor(c.B * 255 + 0.5))
end

local function fmtN(n)
	local r = string.reverse(tostring(math.floor(n or 0)))
	r = string.gsub(r, "(%d%d%d)", "%1,")
	r = string.reverse(r)
	r = string.gsub(r, "^,", "")
	return r
end

local function fmtK(n)
	if n >= 1e6 then return string.format("%.1fM", n / 1e6) end
	if n >= 1e4 then return string.format("%.1fk", n / 1e3) end
	return fmtN(n)
end

local function clip(text)
	local f = setclipboard or toclipboard
	if f then
		local ok = pcall(f, text)
		return ok
	end
	return false
end

------------------------------------------------------------------ data model
local ROOTS = { "Workspace", "ReplicatedStorage", "ReplicatedFirst", "Lighting", "StarterGui",
	"StarterPack", "StarterPlayer", "SoundService", "Teams", "MaterialService", "PlayerGui", "Backpack" }
local SOURCES_ALL = { "Semua" }
for _, r in ipairs(ROOTS) do table.insert(SOURCES_ALL, r) end
table.insert(SOURCES_ALL, "NilInstances")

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
local CAT_COLOR = { baru = Color3.fromRGB(90, 225, 150) }
for _, c in ipairs(CATS) do CAT_COLOR[c[1]] = c[3] end

local KEYWORDS = { "rhythm", "note", "beat", "lane", "song", "chart", "music", "patrol", "quest",
	"shop", "spawn", "boss", "enemy", "mob", "checkpoint", "coin", "reward", "portal", "drop", "hitbox", "zone" }

local records, recMap, trees = {}, {}, {}
local counts, tagCounts, environment = {}, {}, {}
local classOpts, classIdx = { "Semua", "BasePart*" }, 1
local sourceIdx = 1
local activeTag, page = nil, 1
local filtered = {}
local viewMode = "list"
local scanning, loading, minimized = false, false, false
local mergeMode, fastMode, includeNil = true, true, false
local treeDirty, dirtyUI = true, false
local openKeys, newKeys = {}, {}
local newCount, sessionAdded, minAdded, lastAdded = 0, 0, 0, 0
local scanLiveN, scanLiveNew = 0, 0
local lastDiff, scanNo, lastScanInfo = nil, 0, "-"
local gameName = "?"
local autoOn, autoToken, delayIdx = false, 0, 3
local restoreAuto = false
-- penyimpanan
local pending, needFull, fileReady = {}, false, false
local saving, saveAgain, warnedNoFS = false, false, false
local fileLines, lastSaveInfo = 0, "-"
local gui -- diisi saat membuat UI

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
	if root == "Workspace" then expr = "workspace"
	elseif root == "PlayerGui" then expr = 'game:GetService("Players").LocalPlayer.PlayerGui'
	elseif root == "Backpack" then expr = 'game:GetService("Players").LocalPlayer.Backpack'
	elseif root == "NilInstances" then return "-- instance tanpa parent (nil): " .. pathOf(r)
	else expr = 'game:GetService("' .. root .. '")' end
	local dup = false
	for i = 2, #segs do
		local nm = segs[i][1]
		if string.match(nm, "^[%a_][%w_]*$") then
			expr = expr .. "." .. nm
		else
			expr = expr .. string.format("[%q]", nm)
		end
		if segs[i][2] then dup = true end
	end
	if dup then expr = expr .. "  -- ada nama kembar di path ini (lihat #nomor)" end
	return expr
end

local function keyLess(a, b) return a.key < b.key end

local function mergeSorted(a, b)
	local out, i, j, na, nb, n = {}, 1, 1, #a, #b, 0
	while i <= na and j <= nb do
		n = n + 1
		if a[i].key < b[j].key then
			out[n] = a[i]; i = i + 1
		else
			out[n] = b[j]; j = j + 1
		end
	end
	while i <= na do n = n + 1; out[n] = a[i]; i = i + 1 end
	while j <= nb do n = n + 1; out[n] = b[j]; j = j + 1 end
	return out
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

local function sortedChildren(obj)
	local list = safe(function() return obj:GetChildren() end, {})
	pcall(table.sort, list, lessInst)
	return list
end

local function getRoot(name)
	if name == "PlayerGui" then return PlayerGui end
	if name == "Backpack" then return LP:FindFirstChildOfClass("Backpack") end
	return safe(function() return game:GetService(name) end)
end

local function describe(obj, key, source, depth, nKids)
	local rec = { name = obj.Name, class = obj.ClassName, key = key, source = source,
		depth = depth, kids = nKids, tags = {} }
	pcall(function()
		local tags, props, class = rec.tags, {}, rec.class

		local attrs = obj:GetAttributes()
		if next(attrs) then
			local a = {}
			for k, v in pairs(attrs) do a[k] = clean(v) end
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
		local lname = string.lower(rec.name)
		for _, kw in ipairs(KEYWORDS) do
			if string.find(lname, kw, 1, true) then
				tags[#tags + 1] = "kunci"
				props.Keyword = kw
				break
			end
		end

		if isPart then
			props.Size = fmtV3(obj.Size)
			props.Position = fmtV3(obj.Position)
			props.Anchored = obj.Anchored
			props.CanCollide = obj.CanCollide
			props.Transparency = clean(obj.Transparency)
			props.Material = obj.Material.Name
			props.Color = fmtColor(obj.Color)
			if obj:IsA("MeshPart") then props.MeshId = obj.MeshId end
		elseif isModel then
			props.PrimaryPart = obj.PrimaryPart and obj.PrimaryPart.Name or nil
		end
		if class == "Humanoid" then
			props.Health, props.MaxHealth = clean(obj.Health), clean(obj.MaxHealth)
			props.WalkSpeed = clean(obj.WalkSpeed)
			props.RigType = obj.RigType.Name
		elseif obj:IsA("Animation") then
			props.AnimationId = obj.AnimationId
		elseif obj:IsA("Sound") then
			props.SoundId, props.Volume, props.Looped = obj.SoundId, clean(obj.Volume), obj.Looped
			props.TimeLength = clean(obj.TimeLength)
		elseif class == "ObjectValue" then
			props.Value = obj.Value and obj.Value:GetFullName() or "nil"
		elseif obj:IsA("ValueBase") then
			props.Value = clean(obj.Value)
		elseif class == "ProximityPrompt" then
			props.ActionText, props.ObjectText = obj.ActionText, obj.ObjectText
			props.HoldDuration, props.MaxActivationDistance = clean(obj.HoldDuration), clean(obj.MaxActivationDistance)
			props.Enabled = obj.Enabled
		elseif class == "ClickDetector" then
			props.MaxActivationDistance = clean(obj.MaxActivationDistance)
		elseif class == "Tool" then
			props.ToolTip, props.CanBeDropped, props.RequiresHandle = obj.ToolTip, obj.CanBeDropped, obj.RequiresHandle
		elseif obj:IsA("TextLabel") or obj:IsA("TextButton") or obj:IsA("TextBox") then
			props.Text = string.sub(obj.Text, 1, 120)
			props.Visible = obj.Visible
		elseif obj:IsA("GuiObject") then
			props.Visible = obj.Visible
		end

		if next(props) then rec.props = props end
	end)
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

-- known = tabel key->rec (mode gabung). fast = lewati describe untuk objek yang sudah dikenal.
local function runScan(onProgress, known, fast)
	local out, n, newN = {}, 0, 0
	local lastYield = os.clock()
	local walkKids

	local function walk(obj, key, source, depth)
		if obj == gui then return end
		if obj:IsA("Model") then
			local pl = Players:GetPlayerFromCharacter(obj)
			if pl and pl ~= LP then return end -- privasi pemain lain
		end
		local kids = sortedChildren(obj)
		local old = known and known[key]
		if old and fast then
			old.kids = #kids
		else
			local rec = describe(obj, key, source, depth, #kids)
			rec.ts = (old and old.ts) or os.time()
			out[#out + 1] = rec
			if not old then newN = newN + 1 end
		end
		n = n + 1
		if n % 250 == 0 then onProgress(n, newN) end
		if os.clock() - lastYield > 0.012 then
			task.wait()
			lastYield = os.clock()
		end
		if depth < 200 then walkKids(kids, key, source, depth + 1) end
	end

	function walkKids(kids, parentKey, source, depth)
		local seen = {}
		for _, ch in ipairs(kids) do
			local nm = ch.Name
			local c = (seen[nm] or 0) + 1
			seen[nm] = c
			walk(ch, parentKey .. SEP .. (c == 1 and nm or (nm .. DUP .. c)), source, depth)
		end
	end

	local rootList = {}
	for _, r in ipairs(ROOTS) do table.insert(rootList, r) end
	if includeNil then table.insert(rootList, "NilInstances") end

	for _, rootName in ipairs(rootList) do
		local kids, cls
		if rootName == "NilInstances" then
			kids = {}
			for _, i in ipairs(safe(function() return getnilinstances() end, {})) do
				if typeof(i) == "Instance" then kids[#kids + 1] = i end
			end
			pcall(table.sort, kids, lessInst)
			cls = "NilInstances"
		else
			local root = getRoot(rootName)
			if root then
				kids = sortedChildren(root)
				cls = root.ClassName
			end
		end
		if kids then
			local old = known and known[rootName]
			if old then
				old.kids = #kids
			else
				out[#out + 1] = { name = rootName, class = cls, key = rootName, source = rootName,
					depth = 0, kids = #kids, tags = {}, ts = os.time() }
				newN = newN + 1
			end
			walkKids(kids, rootName, rootName, 1)
		end
	end
	return out, collectEnvironment(), n, newN
end

local function rebuildTree()
	trees = {}
	local stack = {}
	for _, r in ipairs(records) do
		local node = { rec = r }
		local d = r.depth or 0
		stack[d] = node
		if d == 0 then
			table.insert(trees, node)
		else
			local p = stack[d - 1]
			if p then
				p.kids = p.kids or {}
				table.insert(p.kids, node)
			end
		end
	end
	treeDirty = false
end

local function reindex()
	local cur = classOpts[classIdx]
	counts, tagCounts = {}, {}
	for _, r in ipairs(records) do
		counts[r.class] = (counts[r.class] or 0) + 1
		local tg = r.tags
		if tg then
			for _, t in ipairs(tg) do tagCounts[t] = (tagCounts[t] or 0) + 1 end
		end
	end
	local arr = {}
	for c, c2 in pairs(counts) do arr[#arr + 1] = { c, c2 } end
	table.sort(arr, function(a, b)
		if a[2] ~= b[2] then return a[2] > b[2] end
		return a[1] < b[1]
	end)
	classOpts = { "Semua", "BasePart*" }
	for i = 1, math.min(16, #arr) do classOpts[#classOpts + 1] = arr[i][1] end
	classIdx = table.find(classOpts, cur) or 1
	treeDirty = true
	trees = {}
end

local function applyScan(newRecs, env, merge, visited)
	local added, updated, removed = 0, 0, 0
	local hadPrev = #records > 0
	if merge then
		local addedList = {}
		for _, r in ipairs(newRecs) do
			local old = recMap[r.key]
			if old then
				old.name, old.class, old.kids = r.name, r.class, r.kids
				old.tags, old.props, old.attributes, old.cstags = r.tags, r.props, r.attributes, r.cstags
				updated = updated + 1
				pending[#pending + 1] = old
			else
				recMap[r.key] = r
				addedList[#addedList + 1] = r
				newKeys[r.key] = true
				newCount = newCount + 1
				added = added + 1
				pending[#pending + 1] = r
			end
		end
		if added > 0 then
			pcall(table.sort, addedList, keyLess)
			records = mergeSorted(records, addedList)
		end
	else
		local newMap = {}
		for _, r in ipairs(newRecs) do
			newMap[r.key] = r
			if not recMap[r.key] then
				added = added + 1
				newKeys[r.key] = true
				newCount = newCount + 1
			end
		end
		for k in pairs(recMap) do
			if not newMap[k] then removed = removed + 1 end
		end
		records, recMap = newRecs, newMap
		pending = {}
		needFull = true
	end
	environment = env
	scanNo = scanNo + 1
	lastDiff = { added = added, updated = updated, removed = removed, hadPrevious = hadPrev,
		merged = merge, visited = visited }
	if added > 0 or removed > 0 or not hadPrev then reindex() end
	return lastDiff
end

------------------------------------------------------------------ UI base
local BG = Color3.fromRGB(9, 12, 19)
local PANEL = Color3.fromRGB(17, 23, 36)
local PANEL2 = Color3.fromRGB(29, 38, 59)
local ACCENT = Color3.fromRGB(62, 138, 255)
local ACCENT2 = Color3.fromRGB(0, 214, 190)
local TEXT = Color3.fromRGB(232, 240, 255)
local MUTED = Color3.fromRGB(125, 140, 170)
local OK = Color3.fromRGB(90, 225, 150)
local WARN = Color3.fromRGB(255, 195, 80)
local BAD = Color3.fromRGB(255, 100, 110)

local hostParent = safe(function() return gethui and gethui() end) or PlayerGui
for _, p in ipairs({ PlayerGui, hostParent }) do
	local old = p:FindFirstChild("DRAXX_Inspector")
	if old then old:Destroy() end
end

gui = Instance.new("ScreenGui")
gui.Name = "DRAXX_Inspector"
gui.ResetOnSpawn = false
gui.ZIndexBehavior = Enum.ZIndexBehavior.Sibling
gui.DisplayOrder = 50
gui.Parent = hostParent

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

local function button(text, pos, size, parent, accent)
	return make("TextButton", { Text = text, Position = pos, Size = size,
		BackgroundColor3 = accent and ACCENT or PANEL2, TextColor3 = TEXT,
		Font = Enum.Font.GothamBold, TextSize = 11, AutoButtonColor = true }, parent, 8)
end

local function label(text, pos, size, parent, color, font, tsize)
	return make("TextLabel", { Text = text, Position = pos, Size = size, BackgroundTransparency = 1,
		TextColor3 = color or TEXT, Font = font or Enum.Font.Gotham, TextSize = tsize or 11,
		TextXAlignment = Enum.TextXAlignment.Left, RichText = true }, parent, 0)
end

local W, H = 540, 372
local main = make("Frame", { AnchorPoint = Vector2.new(0.5, 0.5), Position = UDim2.fromScale(0.5, 0.5),
	Size = UDim2.fromOffset(W, H), BackgroundColor3 = BG }, gui, 14)
make("UIStroke", { Color = ACCENT, Thickness = 1.5, Transparency = 0.3 }, main)
local scale = make("UIScale", {}, main)
do
	local view = workspace.CurrentCamera.ViewportSize
	scale.Scale = math.min(1, (view.X - 16) / W, (view.Y - 24) / H)
end

-- header
local header = make("Frame", { Size = UDim2.new(1, 0, 0, 40), BackgroundColor3 = PANEL, Active = true }, main, 14)
local line = make("Frame", { Size = UDim2.new(1, 0, 0, 2), Position = UDim2.new(0, 0, 1, -2),
	BackgroundColor3 = Color3.new(1, 1, 1) }, header, 0)
make("UIGradient", { Color = ColorSequence.new(ACCENT, ACCENT2) }, line)
label('  <font color="#3e8aff"><b>DRAXX</b></font>  MAP INSPECTOR  <font color="#7f8fb0">v' .. VERSION .. "</font>",
	UDim2.fromOffset(0, 0), UDim2.fromOffset(280, 38), header, TEXT, Enum.Font.GothamBold, 13)
local gameLbl = label("", UDim2.fromOffset(280, 0), UDim2.new(1, -370, 0, 38), header, MUTED, Enum.Font.Gotham, 10)
gameLbl.TextXAlignment = Enum.TextXAlignment.Right
gameLbl.TextTruncate = Enum.TextTruncate.AtEnd
local minimize = button("_", UDim2.new(1, -70, 0, 7), UDim2.fromOffset(30, 26), header)
local closeX = button("X", UDim2.new(1, -36, 0, 7), UDim2.fromOffset(30, 26), header)
closeX.BackgroundColor3 = Color3.fromRGB(150, 45, 60)

-- footer
local progBg = make("Frame", { Position = UDim2.new(0, 8, 0, 336), Size = UDim2.new(1, -16, 0, 3),
	BackgroundColor3 = PANEL2 }, main, 2)
local progFill = make("Frame", { Size = UDim2.fromScale(0, 1), BackgroundColor3 = ACCENT2 }, progBg, 2)
local status = label("Siap. Tekan SCAN.", UDim2.fromOffset(10, 341), UDim2.new(1, -20, 0, 26), main, MUTED)
status.TextTruncate = Enum.TextTruncate.AtEnd

-- dock melayang (tampil saat minimize)
local dock = make("Frame", { Position = UDim2.new(0, 10, 0.4, 0), Size = UDim2.fromOffset(228, 100),
	BackgroundColor3 = BG, Visible = false, Active = true }, gui, 12)
make("UIStroke", { Color = ACCENT2, Thickness = 1.5, Transparency = 0.2 }, dock)
local dockDot = make("Frame", { Position = UDim2.fromOffset(10, 11), Size = UDim2.fromOffset(9, 9),
	BackgroundColor3 = MUTED }, dock, 5)
label('<b>DRAXX</b>  <font color="#7f8fb0">INSPECTOR</font>', UDim2.fromOffset(26, 4), UDim2.fromOffset(124, 22),
	dock, TEXT, Enum.Font.GothamBold, 12)
local dockOpen = button("BUKA", UDim2.fromOffset(154, 5), UDim2.fromOffset(66, 22), dock, true)
local dockInfo = label("", UDim2.fromOffset(10, 30), UDim2.fromOffset(210, 32), dock, TEXT, Enum.Font.Gotham, 11)
dockInfo.TextWrapped = true
dockInfo.TextYAlignment = Enum.TextYAlignment.Top
local dockScan = button("SCAN", UDim2.fromOffset(8, 66), UDim2.fromOffset(100, 24), dock)
local dockAuto = button("AUTO: OFF", UDim2.fromOffset(112, 66), UDim2.fromOffset(108, 24), dock)
local dockBarBg = make("Frame", { Position = UDim2.fromOffset(8, 94), Size = UDim2.fromOffset(212, 3),
	BackgroundColor3 = PANEL2 }, dock, 2)
local dockBar = make("Frame", { Size = UDim2.fromScale(0, 1), BackgroundColor3 = ACCENT2 }, dockBarBg, 2)

local function setStatus(text, kind)
	status.Text = text
	status.TextColor3 = (kind == "bad" and BAD) or (kind == "ok" and OK) or (kind == "warn" and WARN) or MUTED
end
local function setProgress(r)
	r = math.clamp(r, 0, 1)
	progFill.Size = UDim2.fromScale(r, 1)
	dockBar.Size = UDim2.fromScale(r, 1)
end

local function updateDock()
	dockDot.BackgroundColor3 = scanning and WARN or (autoOn and OK or MUTED)
	dockAuto.Text = autoOn and "AUTO: ON" or "AUTO: OFF"
	dockAuto.BackgroundColor3 = autoOn and ACCENT2 or PANEL2
	dockAuto.TextColor3 = autoOn and BG or TEXT
	dockScan.Text = scanning and "MEMINDAI..." or "SCAN"
	local shown = minAdded + ((scanning and mergeMode) and scanLiveNew or 0)
	local l1 = string.format('<b>%s</b> objek   <font color="#5ae196"><b>+%s</b></font> sejak minimize',
		fmtK(#records), fmtN(shown))
	local l2
	if scanning then
		l2 = string.format('<font color="#ffc350">Memindai %s  (+%s baru)</font>', fmtK(scanLiveN), fmtN(scanLiveNew))
	elseif autoOn then
		l2 = string.format("Auto scan ON | #%d | jeda %ds", scanNo, DELAYS[delayIdx])
	else
		l2 = string.format("Auto OFF | scan #%d | +%s terakhir", scanNo, fmtN(lastAdded))
	end
	dockInfo.Text = l1 .. "\n" .. l2
end

local function makeDraggable(frame, handle, scaleObj)
	local dragIn, dragStart, startPos
	handle.InputBegan:Connect(function(i)
		if i.UserInputType == Enum.UserInputType.Touch or i.UserInputType == Enum.UserInputType.MouseButton1 then
			dragIn, dragStart, startPos = i, i.Position, frame.Position
		end
	end)
	local c1 = UIS.InputChanged:Connect(function(i)
		if dragIn and (i == dragIn or i.UserInputType == Enum.UserInputType.MouseMovement
			or i.UserInputType == Enum.UserInputType.Touch) then
			local k = (scaleObj and scaleObj.Scale) or 1
			local d = i.Position - dragStart
			frame.Position = UDim2.new(startPos.X.Scale, startPos.X.Offset + d.X / k,
				startPos.Y.Scale, startPos.Y.Offset + d.Y / k)
		end
	end)
	local c2 = UIS.InputEnded:Connect(function(i)
		if dragIn and (i == dragIn or i.UserInputType == Enum.UserInputType.MouseButton1
			or i.UserInputType == Enum.UserInputType.Touch) then dragIn = nil end
	end)
	gui.Destroying:Connect(function() c1:Disconnect(); c2:Disconnect() end)
end
makeDraggable(main, header, scale)
makeDraggable(dock, dock, nil)

-- tabs & pages
local content = make("Frame", { Position = UDim2.fromOffset(8, 76), Size = UDim2.fromOffset(524, 254),
	BackgroundTransparency = 1 }, main, 0)
local explore = make("Frame", { Size = UDim2.fromScale(1, 1), BackgroundTransparency = 1 }, content, 0)
local scriptPage = make("Frame", { Size = UDim2.fromScale(1, 1), BackgroundTransparency = 1, Visible = false }, content, 0)
local dataPage = make("Frame", { Size = UDim2.fromScale(1, 1), BackgroundTransparency = 1, Visible = false }, content, 0)
local pages = { explore, scriptPage, dataPage }
local navNames = { "JELAJAH", "SCRIPT VIEWER", "DATA & FILE" }
local navBtns = {}
local function showPage(idx)
	for i, p in ipairs(pages) do
		p.Visible = (i == idx)
		navBtns[i].BackgroundColor3 = (i == idx) and ACCENT or PANEL
	end
end
for i, nm in ipairs(navNames) do
	navBtns[i] = button(nm, UDim2.fromOffset(8 + (i - 1) * 176, 45), UDim2.fromOffset(172, 26), main)
	navBtns[i].Activated:Connect(function() showPage(i) end)
end

------------------------------------------------------------------ JELAJAH page
local search = make("TextBox", { PlaceholderText = "Cari (boleh banyak kata)...", Text = "", ClearTextOnFocus = false,
	Position = UDim2.fromOffset(0, 0), Size = UDim2.fromOffset(206, 28), BackgroundColor3 = PANEL,
	PlaceholderColor3 = MUTED, TextColor3 = TEXT, Font = Enum.Font.Gotham, TextSize = 11,
	TextXAlignment = Enum.TextXAlignment.Left }, explore, 8)
make("UIPadding", { PaddingLeft = UDim.new(0, 9) }, search)
local classBtn = button("Class: Semua", UDim2.fromOffset(210, 0), UDim2.fromOffset(98, 28), explore)
local sourceBtn = button("Area: Semua", UDim2.fromOffset(312, 0), UDim2.fromOffset(98, 28), explore)
local viewBtn = button("TAMPILAN: LIST", UDim2.fromOffset(414, 0), UDim2.fromOffset(104, 28), explore)

local chips = make("ScrollingFrame", { Position = UDim2.fromOffset(0, 32), Size = UDim2.fromOffset(524, 24),
	BackgroundTransparency = 1, ScrollBarThickness = 0, ScrollingDirection = Enum.ScrollingDirection.X,
	AutomaticCanvasSize = Enum.AutomaticSize.X, CanvasSize = UDim2.new() }, explore, 0)
make("UIListLayout", { FillDirection = Enum.FillDirection.Horizontal, Padding = UDim.new(0, 4),
	VerticalAlignment = Enum.VerticalAlignment.Center, SortOrder = Enum.SortOrder.LayoutOrder }, chips)
local chipDefs = { { "all", "SEMUA" }, { "baru", "BARU" } }
for _, c in ipairs(CATS) do table.insert(chipDefs, { c[1], c[2] }) end
local chipBtns = {}
for i, d in ipairs(chipDefs) do
	local b = button(d[2], UDim2.new(), UDim2.fromOffset(98, 22), chips)
	b.LayoutOrder = i
	chipBtns[d[1]] = b
end

local list = make("ScrollingFrame", { Position = UDim2.fromOffset(0, 60), Size = UDim2.fromOffset(524, 150),
	BackgroundColor3 = PANEL, ScrollBarThickness = 5, ScrollBarImageColor3 = ACCENT,
	AutomaticCanvasSize = Enum.AutomaticSize.Y, CanvasSize = UDim2.new() }, explore, 10)
make("UIListLayout", { Padding = UDim.new(0, 2), SortOrder = Enum.SortOrder.LayoutOrder }, list)
make("UIPadding", { PaddingLeft = UDim.new(0, 3), PaddingTop = UDim.new(0, 3) }, list)

local bar = make("Frame", { Position = UDim2.fromOffset(0, 216), Size = UDim2.fromOffset(524, 36),
	BackgroundTransparency = 1 }, explore, 0)
make("UIListLayout", { FillDirection = Enum.FillDirection.Horizontal, Padding = UDim.new(0, 4),
	VerticalAlignment = Enum.VerticalAlignment.Center, SortOrder = Enum.SortOrder.LayoutOrder }, bar)
local function barBtn(text, w, accent, order)
	local b = button(text, UDim2.new(), UDim2.fromOffset(w, 32), bar, accent)
	b.LayoutOrder = order
	return b
end
local scanBtn = barBtn("SCAN", 90, true, 1)
local autoBtn = barBtn("AUTO: OFF", 100, false, 2)
local delayBtn = barBtn("JEDA 5s", 64, false, 3)
local prevBtn = barBtn("<", 30, false, 4)
local pageLbl = label("1/1", UDim2.new(), UDim2.fromOffset(70, 32), bar, MUTED)
pageLbl.TextXAlignment = Enum.TextXAlignment.Center
pageLbl.LayoutOrder = 5
local nextBtn = barBtn(">", 30, false, 6)
local sumBtn = barBtn("RINGKASAN", 96, false, 7)

------------------------------------------------------------------ DATA page
local infoLbl = label("", UDim2.fromOffset(4, 0), UDim2.fromOffset(516, 122), dataPage, TEXT)
infoLbl.TextWrapped = true
infoLbl.TextYAlignment = Enum.TextYAlignment.Top
local function dataBtn(text, col, row, accent)
	return button(text, UDim2.fromOffset(col * 174, 126 + row * 34), UDim2.fromOffset(170, 30), dataPage, accent)
end
local saveNowBtn = dataBtn("SIMPAN SEKARANG", 0, 0, true)
local exportAll = dataBtn("EXPORT SEMUA", 1, 0)
local exportFil = dataBtn("EXPORT HASIL FILTER", 2, 0)
local copyPathsBtn = dataBtn("SALIN PATH FILTER", 0, 1)
local resetNewBtn = dataBtn("RESET PENANDA BARU", 1, 1)
local clearBtn = dataBtn("HAPUS DATA GAME INI", 2, 1)
local modeBtn = dataBtn("MODE: GABUNG", 0, 2)
local fastBtn = dataBtn("SCAN: HANYA BARU", 1, 2)
local nilBtn = dataBtn("SCAN NIL: OFF", 2, 2)
local fileHint = label("File otomatis: " .. DB_FILE .. "  (dimuat lagi saat masuk game ini)",
	UDim2.fromOffset(4, 230), UDim2.fromOffset(516, 22), dataPage, MUTED, Enum.Font.Gotham, 10)
fileHint.TextWrapped = true

local function syncButtons()
	delayBtn.Text = "JEDA " .. DELAYS[delayIdx] .. "s"
	autoBtn.Text = autoOn and "AUTO: ON" or "AUTO: OFF"
	autoBtn.BackgroundColor3 = autoOn and ACCENT2 or PANEL2
	autoBtn.TextColor3 = autoOn and BG or TEXT
	modeBtn.Text = mergeMode and "MODE: GABUNG" or "MODE: GANTI"
	modeBtn.BackgroundColor3 = mergeMode and PANEL2 or Color3.fromRGB(150, 45, 60)
	fastBtn.Text = fastMode and "SCAN: HANYA BARU" or "SCAN: PENUH"
	nilBtn.Text = "SCAN NIL: " .. (includeNil and "ON" or "OFF")
	updateDock()
end

------------------------------------------------------------------ detail overlay
local detail = make("Frame", { Position = UDim2.fromOffset(8, 76), Size = UDim2.fromOffset(524, 254),
	BackgroundColor3 = PANEL, Visible = false, Active = true, ZIndex = 20 }, main, 10)
local detailTitle = label("", UDim2.fromOffset(8, 5), UDim2.fromOffset(266, 24), detail, ACCENT, Enum.Font.GothamBold, 12)
detailTitle.TextTruncate = Enum.TextTruncate.AtEnd
local copyJson = button("SALIN JSON", UDim2.fromOffset(278, 5), UDim2.fromOffset(78, 24), detail)
local copyPath = button("SALIN PATH", UDim2.fromOffset(360, 5), UDim2.fromOffset(78, 24), detail)
local closeDetail = button("TUTUP", UDim2.fromOffset(442, 5), UDim2.fromOffset(76, 24), detail, true)
local detailScroll = make("ScrollingFrame", { Position = UDim2.fromOffset(4, 34), Size = UDim2.fromOffset(516, 216),
	BackgroundColor3 = BG, ScrollBarThickness = 5, ScrollBarImageColor3 = ACCENT,
	AutomaticCanvasSize = Enum.AutomaticSize.Y, CanvasSize = UDim2.new() }, detail, 8)
local detailText = make("TextBox", { Size = UDim2.new(1, -8, 0, 0), AutomaticSize = Enum.AutomaticSize.Y,
	BackgroundTransparency = 1, TextColor3 = TEXT, Font = Enum.Font.Code, TextSize = 11, TextWrapped = true,
	TextEditable = false, ClearTextOnFocus = false, MultiLine = true, Text = "",
	TextXAlignment = Enum.TextXAlignment.Left, TextYAlignment = Enum.TextYAlignment.Top }, detailScroll)
for _, o in ipairs(detail:GetDescendants()) do
	if o:IsA("GuiObject") then o.ZIndex = 21 end
end

local function pretty(v, indent)
	indent = indent or ""
	if type(v) ~= "table" then return HttpService:JSONEncode(v) end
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
		table.insert(out, inner .. HttpService:JSONEncode(tostring(k)) .. ": " .. pretty(v[k], inner))
	end
	return "{\n" .. table.concat(out, ",\n") .. "\n" .. indent .. "}"
end

local fullText, currentPath = "", nil
local function showDetail(titleText, value, pathText)
	local ok, text = pcall(pretty, value)
	fullText = ok and text or ("Gagal membuat JSON: " .. tostring(text))
	currentPath = pathText
	detailTitle.Text = esc(titleText)
	detailText.Text = #fullText > 12000 and (string.sub(fullText, 1, 12000) .. "\n... (dipotong, tekan SALIN JSON)") or fullText
	detailScroll.CanvasPosition = Vector2.new()
	copyPath.Visible = pathText ~= nil
	detail.Visible = true
end
local function viewRec(r)
	return { name = r.name, class = r.class, path = pathOf(r), lua = luaPath(r), source = r.source,
		tags = r.tags, children = r.kids, attributes = r.attributes, collectionTags = r.cstags, props = r.props,
		firstSeen = r.ts and os.date("%Y-%m-%d %H:%M:%S", r.ts) or nil, newThisSession = newKeys[r.key] == true }
end
closeDetail.Activated:Connect(function() detail.Visible = false end)
copyJson.Activated:Connect(function()
	if clip(fullText) then setStatus("JSON disalin.", "ok") else setStatus("Executor tidak mendukung clipboard.", "bad") end
end)
copyPath.Activated:Connect(function()
	if currentPath then
		setStatus(clip(currentPath) and "Path (Lua) disalin." or "Executor tidak mendukung clipboard.", "ok")
	end
end)

------------------------------------------------------------------ filter & render
local function matches(r, terms, alts, nTerms)
	if activeTag then
		if activeTag == "baru" then
			if not newKeys[r.key] then return false end
		elseif not table.find(r.tags or {}, activeTag) then
			return false
		end
	end
	local src = SOURCES_ALL[sourceIdx]
	if src ~= "Semua" and r.source ~= src then return false end
	local want = classOpts[classIdx]
	if want ~= "Semua" then
		if want == "BasePart*" then
			if not (r.props and r.props.Size) then return false end
		elseif r.class ~= want then
			return false
		end
	end
	if nTerms > 0 then
		local hay = string.lower(r.key or "") .. " " .. string.lower(r.class)
		local p = r.props
		if p then
			hay = hay .. " " .. string.lower(tostring(p.Text or p.AnimationId or p.SoundId or p.MeshId or p.ActionText or ""))
		end
		for i = 1, nTerms do
			if not (string.find(hay, terms[i], 1, true) or string.find(hay, alts[i], 1, true)) then return false end
		end
	end
	return true
end

local function treeRows()
	if treeDirty then rebuildTree() end
	local rows = {}
	local function visit(node, depth)
		rows[#rows + 1] = { node = node, depth = depth }
		if openKeys[node.rec.key] then
			for _, child in ipairs(node.kids or {}) do visit(child, depth + 1) end
		end
	end
	for _, root in ipairs(trees) do visit(root, 0) end
	return rows
end

local function updateChips()
	for _, d in ipairs(chipDefs) do
		local id, name = d[1], d[2]
		local b = chipBtns[id]
		local n
		if id == "all" then n = #records elseif id == "baru" then n = newCount else n = tagCounts[id] or 0 end
		b.Text = name .. " " .. fmtK(n)
		local active = (id == "all" and activeTag == nil) or id == activeTag
		b.BackgroundColor3 = active and (CAT_COLOR[id] or ACCENT) or PANEL2
		b.TextColor3 = active and BG or TEXT
	end
end

local function render(keepScroll)
	local scroll = list.CanvasPosition
	for _, c in ipairs(list:GetChildren()) do
		if c:IsA("TextButton") then c:Destroy() end
	end
	local isTree = viewMode == "tree"
	local items = isTree and treeRows() or filtered
	local pageCount = math.max(1, math.ceil(#items / PER_PAGE))
	page = math.clamp(page, 1, pageCount)
	for i = (page - 1) * PER_PAGE + 1, math.min(page * PER_PAGE, #items) do
		local item = items[i]
		local rec = isTree and item.node.rec or item
		local row = make("TextButton", { Text = "", Size = UDim2.new(1, -9, 0, isTree and 26 or 34),
			BackgroundColor3 = BG, Font = Enum.Font.Gotham, TextSize = 11, RichText = true,
			TextColor3 = TEXT, TextXAlignment = Enum.TextXAlignment.Left, TextTruncate = Enum.TextTruncate.AtEnd,
			LayoutOrder = i }, list, 6)
		make("UIPadding", { PaddingLeft = UDim.new(0, 11), PaddingRight = UDim.new(0, isTree and 36 or 6) }, row)
		make("Frame", { Size = UDim2.new(0, 3, 1, -8), Position = UDim2.new(0, 3, 0, 4),
			BackgroundColor3 = CAT_COLOR[(rec.tags or {})[1]] or MUTED }, row, 2)
		local badge = newKeys[rec.key] and ' <font color="#5ae196"><b>NEW</b></font>' or ""
		if isTree then
			local node = item.node
			local isOpen = openKeys[rec.key]
			local mark = node.kids and (isOpen and "[-] " or "[+] ") or "     "
			row.Text = string.rep("   ", math.min(item.depth, 10)) .. mark .. "<b>" .. esc(rec.name)
				.. '</b> <font color="#7f8fb0">' .. esc(rec.class) .. "</font>" .. badge
			row.Activated:Connect(function()
				if node.kids then
					openKeys[rec.key] = (not openKeys[rec.key]) or nil
					render(true)
				else
					showDetail(rec.name, viewRec(rec), luaPath(rec))
				end
			end)
			local info = make("TextButton", { Text = "i", Size = UDim2.fromOffset(28, 20), Position = UDim2.new(1, 30, 0.5, -10),
				BackgroundColor3 = ACCENT, TextColor3 = TEXT, Font = Enum.Font.GothamBold, TextSize = 11 }, row, 6)
			info.Activated:Connect(function() showDetail(rec.name, viewRec(rec), luaPath(rec)) end)
		else
			local p = pathOf(rec)
			p = string.match(p, "^(.*)%.[^%.]*$") or p
			row.Text = "<b>" .. esc(rec.name) .. '</b>  <font color="#7f8fb0">' .. esc(rec.class)
				.. "</font>" .. badge .. '\n<font color="#5f6f90">' .. esc(p) .. "</font>"
			row.Activated:Connect(function() showDetail(rec.name, viewRec(rec), luaPath(rec)) end)
		end
	end
	list.CanvasPosition = keepScroll and scroll or Vector2.new()
	pageLbl.Text = string.format("%d / %d", page, pageCount)
	setStatus(string.format("%s %s  |  total %s objek", isTree and "Baris tree" or "Hasil", fmtN(#items), fmtN(#records)))
end

local function infoText()
	local classCount = 0
	for _ in pairs(counts) do classCount = classCount + 1 end
	local streaming = environment["Workspace.StreamingEnabled"]
	local parts = {
		string.format("<b>Game</b> %s   <b>Place</b> %s", esc(gameName), tostring(game.PlaceId)),
		string.format("<b>Objek</b> %s   <b>Class</b> %d   <b>Baru (sesi ini)</b> %s", fmtN(#records), classCount, fmtN(newCount)),
		"<b>Scan terakhir</b> " .. lastScanInfo,
		"<b>File</b> " .. esc(DB_FILE) .. "   <b>Tersimpan</b> " .. lastSaveInfo,
	}
	if lastDiff and lastDiff.hadPrevious then
		parts[#parts + 1] = string.format("<b>Dibanding sebelumnya</b>  +%d baru, ~%d diperbarui, -%d hilang%s",
			lastDiff.added, lastDiff.updated or 0, lastDiff.removed,
			lastDiff.merged and "  (data lama dipertahankan)" or "")
	end
	if streaming == true then
		parts[#parts + 1] = '<font color="#ffc350">StreamingEnabled AKTIF</font>: client hanya punya objek di sekitar karaktermu. '
			.. "Jalan keliling map dengan AUTO ON, hasilnya otomatis menumpuk di file."
	elseif streaming == false then
		parts[#parts + 1] = "StreamingEnabled mati: seluruh map biasanya sudah ada di client."
	end
	return table.concat(parts, "\n")
end

local function refresh(soft)
	if loading then return end
	local q = string.lower(search.Text)
	local terms, alts, n = {}, {}, 0
	for w in string.gmatch(q, "%S+") do
		n = n + 1
		terms[n] = w
		alts[n] = (string.gsub(w, "%.", SEP))
	end
	filtered = {}
	for _, r in ipairs(records) do
		if matches(r, terms, alts, n) then filtered[#filtered + 1] = r end
	end
	if not soft then
		page = 1
		detail.Visible = false
	end
	dirtyUI = false
	viewBtn.Text = viewMode == "tree" and "TAMPILAN: TREE" or "TAMPILAN: LIST"
	classBtn.Text = "Class: " .. (classOpts[classIdx] or "Semua")
	sourceBtn.Text = "Area: " .. SOURCES_ALL[sourceIdx]
	updateChips()
	infoLbl.Text = infoText()
	updateDock()
	render(soft)
end

local function setMinimized(v)
	minimized = v
	main.Visible = not v
	dock.Visible = v
	if v then
		minAdded = 0
	elseif dirtyUI then
		refresh(true)
	end
	updateDock()
end
minimize.Activated:Connect(function() setMinimized(true) end)
dockOpen.Activated:Connect(function() setMinimized(false) end)
do
	local c3 = UIS.InputBegan:Connect(function(i, gp)
		if gp then return end
		if i.KeyCode == Enum.KeyCode.RightShift then setMinimized(not minimized) end
	end)
	gui.Destroying:Connect(function() c3:Disconnect() end)
end

for _, d in ipairs(chipDefs) do
	chipBtns[d[1]].Activated:Connect(function()
		activeTag = (d[1] ~= "all") and d[1] or nil
		viewMode = "list"
		refresh()
	end)
end
classBtn.Activated:Connect(function()
	classIdx = classIdx % #classOpts + 1
	viewMode = "list"
	refresh()
end)
sourceBtn.Activated:Connect(function()
	sourceIdx = sourceIdx % #SOURCES_ALL + 1
	viewMode = "list"
	refresh()
end)
viewBtn.Activated:Connect(function()
	viewMode = viewMode == "tree" and "list" or "tree"
	refresh()
end)
local searchToken = 0
search:GetPropertyChangedSignal("Text"):Connect(function()
	searchToken = searchToken + 1
	local mine = searchToken
	task.delay(0.4, function()
		if mine == searchToken then viewMode = "list"; refresh() end
	end)
end)
prevBtn.Activated:Connect(function() page = page - 1; render() end)
nextBtn.Activated:Connect(function() page = page + 1; render() end)

------------------------------------------------------------------ simpan / muat (1 file per game)
local function metaLine()
	return HttpService:JSONEncode({ _meta = true, v = VERSION, placeId = game.PlaceId, gameId = game.GameId,
		name = gameName, scans = scanNo, total = #records, savedAt = os.date("%Y-%m-%d %H:%M:%S"),
		environment = environment,
		settings = { auto = autoOn, delay = delayIdx, fast = fastMode } })
end

local function encodeRec(r)
	local ok, s = pcall(HttpService.JSONEncode, HttpService, r)
	return ok and s or nil
end

local function saveDB(forceFull)
	if not writefile then
		if not warnedNoFS then
			warnedNoFS = true
			setStatus("Executor tidak mendukung writefile: data tidak bisa disimpan ke file.", "bad")
		end
		return
	end
	if forceFull then needFull = true end
	if saving then saveAgain = true; return end
	if fileReady and appendfile and fileLines > #records * 2 + 5000 then needFull = true end
	if fileReady and not needFull and #pending == 0 then return end
	saving = true
	task.spawn(function()
		local ok, err = pcall(function()
			if makefolder and isfolder and not isfolder(FOLDER) then makefolder(FOLDER) end
			local full = needFull or (not fileReady) or (not appendfile)
			local batch = pending
			pending = {}
			needFull = false
			if full then
				local snap = records
				if appendfile then
					writefile(DB_FILE, metaLine() .. "\n")
					fileLines = 1
					for i = 1, #snap, 1500 do
						local chunk = {}
						for j = i, math.min(i + 1499, #snap) do
							local s = encodeRec(snap[j])
							if s then chunk[#chunk + 1] = s end
						end
						if #chunk > 0 then
							appendfile(DB_FILE, table.concat(chunk, "\n") .. "\n")
							fileLines = fileLines + #chunk
						end
						task.wait()
					end
				else
					local parts = { metaLine() }
					for j = 1, #snap do
						local s = encodeRec(snap[j])
						if s then parts[#parts + 1] = s end
						if j % 1500 == 0 then task.wait() end
					end
					writefile(DB_FILE, table.concat(parts, "\n") .. "\n")
					fileLines = #parts
				end
			else
				local nb = #batch
				for i = 1, math.max(nb, 1), 2000 do
					local lines = { "" }
					for j = i, math.min(i + 1999, nb) do
						local s = encodeRec(batch[j])
						if s then lines[#lines + 1] = s end
					end
					local last = (i + 1999 >= nb)
					if last then lines[#lines + 1] = metaLine() end
					appendfile(DB_FILE, table.concat(lines, "\n") .. "\n")
					fileLines = fileLines + #lines - 1
					if not last then task.wait() end
				end
			end
		end)
		saving = false
		if ok then
			fileReady = true
			lastSaveInfo = os.date("%H:%M:%S")
			infoLbl.Text = infoText()
		else
			needFull = true
			setStatus("Gagal menyimpan: " .. tostring(err), "bad")
		end
		if saveAgain then
			saveAgain = false
			saveDB()
		end
	end)
end

local function saveMeta()
	if saving or not (fileReady and appendfile) then return end
	if pcall(appendfile, DB_FILE, "\n" .. metaLine() .. "\n") then fileLines = fileLines + 1 end
end

local function loadDB()
	if not readfile then return false end
	local raw = safe(function() return readfile(DB_FILE) end)
	if type(raw) ~= "string" or #raw == 0 then return false end
	local map, meta, nLines = {}, nil, 0
	for ln in string.gmatch(raw, "[^\n]+") do
		nLines = nLines + 1
		if nLines % 800 == 0 then
			setStatus("Memuat data tersimpan... " .. fmtN(nLines) .. " baris", "warn")
			task.wait()
		end
		if string.byte(ln, 1) == 123 then
			local ok, t = pcall(HttpService.JSONDecode, HttpService, ln)
			if ok and type(t) == "table" then
				if t._meta then
					meta = t
				elseif t.key and t.class and t.name then
					t.tags = t.tags or {}
					map[t.key] = t
				end
			end
		end
	end
	raw = nil
	local arr, n = {}, 0
	for _, r in pairs(map) do n = n + 1; arr[n] = r end
	pcall(table.sort, arr, keyLess)
	records, recMap = arr, map
	fileLines, fileReady = nLines, true
	if meta then
		scanNo = tonumber(meta.scans) or 0
		if type(meta.environment) == "table" then environment = meta.environment end
		if type(meta.settings) == "table" then
			local st = meta.settings
			if type(st.delay) == "number" and DELAYS[st.delay] then delayIdx = st.delay end
			if type(st.fast) == "boolean" then fastMode = st.fast end
			restoreAuto = st.auto == true
		end
		lastScanInfo = "sesi lama, terakhir tersimpan " .. tostring(meta.savedAt or "?")
		lastSaveInfo = tostring(meta.savedAt or "?")
	end
	if nLines > n * 1.5 + 3000 then needFull = true end -- rapikan file (hapus baris dobel)
	reindex()
	return true
end

------------------------------------------------------------------ kontrol scan (manual + otomatis)
local function performScan()
	if scanning or loading then return false end
	scanning = true
	scanLiveN, scanLiveNew = 0, 0
	scanBtn.Text = "MEMINDAI..."
	updateDock()
	local t0 = os.clock()
	local estimate = math.max(#records, 15000)
	local known = mergeMode and recMap or nil
	local ok, recs, env, visited = pcall(runScan, function(n, nNew)
		scanLiveN, scanLiveNew = n, nNew
		setStatus("Memindai... " .. fmtN(n) .. " objek (+" .. fmtN(nNew) .. " baru)", "warn")
		setProgress(n / estimate)
		updateDock()
	end, known, fastMode)
	scanning = false
	scanBtn.Text = "SCAN"
	if not ok then
		setProgress(0)
		updateDock()
		setStatus("Scan gagal: " .. tostring(recs), "bad")
		return false
	end
	local d = applyScan(recs, env, mergeMode, visited)
	lastScanInfo = string.format("#%d  %s  (%.1f dtk, %s dikunjungi)", scanNo, os.date("%H:%M:%S"),
		os.clock() - t0, fmtN(visited or 0))
	lastAdded = d.added
	sessionAdded = sessionAdded + d.added
	if minimized then minAdded = minAdded + d.added end
	setProgress(1)
	if main.Visible then refresh(true) else dirtyUI = true end
	updateDock()
	local msg = string.format("Scan #%d selesai: %s objek", scanNo, fmtN(#records))
	if d.hadPrevious then msg = msg .. string.format(" (+%d baru / ~%d update / -%d)", d.added, d.updated, d.removed) end
	setStatus(msg, "ok")
	if d.added > 0 or d.updated > 0 or needFull then saveDB() end
	return true
end

local function setAuto(v)
	autoOn = v
	autoToken = autoToken + 1
	syncButtons()
	saveMeta()
	if not v then return end
	local my = autoToken
	task.spawn(function()
		while autoOn and autoToken == my and gui.Parent do
			if not scanning and not loading then performScan() end
			local waited = 0
			while autoOn and autoToken == my and gui.Parent and waited < DELAYS[delayIdx] do
				task.wait(0.25)
				waited = waited + 0.25
			end
			task.wait()
		end
	end)
end

scanBtn.Activated:Connect(function() task.spawn(performScan) end)
dockScan.Activated:Connect(function() task.spawn(performScan) end)
autoBtn.Activated:Connect(function() setAuto(not autoOn) end)
dockAuto.Activated:Connect(function() setAuto(not autoOn) end)
delayBtn.Activated:Connect(function()
	delayIdx = delayIdx % #DELAYS + 1
	syncButtons()
	saveMeta()
end)

modeBtn.Activated:Connect(function()
	mergeMode = not mergeMode
	syncButtons()
	if mergeMode then
		setStatus("Mode GABUNG: data lama dipertahankan, scan hanya menambah.", "ok")
	else
		setStatus("Mode GANTI: scan berikutnya MENIMPA seluruh data & file game ini.", "warn")
	end
end)
fastBtn.Activated:Connect(function()
	fastMode = not fastMode
	syncButtons()
	saveMeta()
	setStatus(fastMode and "Scan hanya memproses objek baru (cepat, ringan untuk AUTO)."
		or "Scan penuh: properti semua objek diperbarui (lebih berat).", "ok")
end)
nilBtn.Activated:Connect(function()
	includeNil = not includeNil
	syncButtons()
end)

sumBtn.Activated:Connect(function()
	showDetail("Ringkasan", { game = gameName, placeId = game.PlaceId, totalObjects = #records,
		newThisSession = newCount, scanNumber = scanNo, categoryCounts = tagCounts,
		classCounts = counts, environment = environment, lastDiff = lastDiff })
end)

saveNowBtn.Activated:Connect(function()
	if #records == 0 then setStatus("Belum ada data untuk disimpan.", "warn"); return end
	saveDB(true)
	setStatus("Menyimpan ulang seluruh data ke " .. DB_FILE .. " ...", "ok")
end)

resetNewBtn.Activated:Connect(function()
	newKeys, newCount, sessionAdded, minAdded, lastAdded = {}, 0, 0, 0, 0
	refresh(true)
	setStatus("Penanda BARU direset.", "ok")
end)

local confirmClear = false
clearBtn.Activated:Connect(function()
	if scanning then return end
	if not confirmClear then
		confirmClear = true
		clearBtn.Text = "YAKIN? KETUK LAGI"
		task.delay(3, function() confirmClear = false; clearBtn.Text = "HAPUS DATA GAME INI" end)
		return
	end
	confirmClear = false
	clearBtn.Text = "HAPUS DATA GAME INI"
	records, recMap, trees, counts, tagCounts, environment, lastDiff = {}, {}, {}, {}, {}, {}, nil
	newKeys, openKeys, pending = {}, {}, {}
	newCount, sessionAdded, minAdded, lastAdded, scanNo = 0, 0, 0, 0, 0
	lastScanInfo, lastSaveInfo, fileLines = "-", "-", 0
	fileReady, needFull = false, false
	if delfile and isfile and isfile(DB_FILE) then
		pcall(delfile, DB_FILE)
	elseif writefile then
		pcall(writefile, DB_FILE, "")
	end
	reindex()
	setProgress(0)
	refresh()
	setStatus("Data game ini dihapus (memori + file).", "ok")
end)

copyPathsBtn.Activated:Connect(function()
	if #filtered == 0 then setStatus("Tidak ada hasil filter.", "warn"); return end
	local lines = {}
	for i = 1, math.min(#filtered, 1000) do lines[i] = luaPath(filtered[i]) end
	local ok = clip(table.concat(lines, "\n"))
	setStatus(ok and ("Disalin " .. #lines .. " path (maks 1000).") or "Executor tidak mendukung clipboard.",
		ok and "ok" or "bad")
end)

-- export manual (JSON rapi, terpisah dari file otomatis)
local function export(items, complete)
	if scanning then return end
	if #items == 0 then setStatus("Tidak ada data. Scan dulu.", "warn"); return end
	if not writefile then setStatus("Executor tidak mendukung writefile.", "bad"); return end
	setStatus("Mengekspor...", "warn")
	task.spawn(function()
		local ok, err = pcall(function()
			if makefolder and isfolder and not isfolder(FOLDER) then makefolder(FOLDER) end
			local base = FOLDER .. "/map_" .. tostring(game.PlaceId) .. "_" .. os.date("%Y%m%d_%H%M%S")
			local file = base .. "_database.json"
			local classCounts = {}
			for _, r in ipairs(items) do classCounts[r.class] = (classCounts[r.class] or 0) + 1 end
			local meta = HttpService:JSONEncode({ tool = "DRAXX Map Inspector", version = VERSION,
				placeId = game.PlaceId, name = gameName, complete = complete, scannedAt = os.date("%Y-%m-%d %H:%M:%S"),
				totalObjects = #items, classCounts = classCounts, environment = environment })
			meta = string.sub(meta, 1, -2) .. ',"objects":['
			if appendfile then
				writefile(file, meta)
				for i = 1, #items, 2000 do
					local chunk = {}
					for j = i, math.min(i + 1999, #items) do
						local s = encodeRec(items[j])
						if s then chunk[#chunk + 1] = s end
					end
					appendfile(file, (i > 1 and "," or "") .. table.concat(chunk, ","))
					setProgress(i / #items)
					task.wait()
				end
				appendfile(file, "]}")
			else
				local all = {}
				for _, r in ipairs(items) do
					local s = encodeRec(r)
					if s then all[#all + 1] = s end
				end
				writefile(file, meta .. table.concat(all, ",") .. "]}")
			end
			setProgress(1)
			setStatus("Tersimpan: " .. file, "ok")
		end)
		if not ok then setStatus("Export gagal: " .. tostring(err), "bad") end
	end)
end
exportAll.Activated:Connect(function() export(records, true) end)
exportFil.Activated:Connect(function() export(filtered, false) end)

------------------------------------------------------------------ SCRIPT VIEWER (statis, tidak menjalankan apa pun)
local urlBox = make("TextBox", { PlaceholderText = "Tempel link script (raw/github/pastebin)...", Text = "",
	ClearTextOnFocus = false, Position = UDim2.fromOffset(0, 0), Size = UDim2.fromOffset(344, 28),
	BackgroundColor3 = PANEL, PlaceholderColor3 = MUTED, TextColor3 = TEXT, Font = Enum.Font.Code, TextSize = 11,
	TextXAlignment = Enum.TextXAlignment.Left, TextTruncate = Enum.TextTruncate.AtEnd }, scriptPage, 8)
make("UIPadding", { PaddingLeft = UDim.new(0, 8) }, urlBox)
local fetchBtn = button("AMBIL", UDim2.fromOffset(348, 0), UDim2.fromOffset(84, 28), scriptPage, true)
local pasteBtn = button("TEMPEL", UDim2.fromOffset(436, 0), UDim2.fromOffset(88, 28), scriptPage)
local modeAnalisis = button("ANALISIS", UDim2.fromOffset(0, 32), UDim2.fromOffset(86, 24), scriptPage)
local modeKode = button("KODE", UDim2.fromOffset(90, 32), UDim2.fromOffset(70, 24), scriptPage)
local copyRep = button("SALIN", UDim2.fromOffset(164, 32), UDim2.fromOffset(60, 24), scriptPage)
local scriptInfo = label("Belum ada script.  Hanya dibaca, TIDAK dijalankan.", UDim2.fromOffset(230, 32),
	UDim2.fromOffset(196, 24), scriptPage, MUTED, Enum.Font.Gotham, 10)
scriptInfo.TextTruncate = Enum.TextTruncate.AtEnd
local prevCode = button("<", UDim2.fromOffset(430, 32), UDim2.fromOffset(44, 24), scriptPage)
local nextCode = button(">", UDim2.fromOffset(478, 32), UDim2.fromOffset(44, 24), scriptPage)

local codeScroll = make("ScrollingFrame", { Position = UDim2.fromOffset(0, 60), Size = UDim2.fromOffset(524, 194),
	BackgroundColor3 = PANEL, ScrollBarThickness = 5, ScrollBarImageColor3 = ACCENT, Visible = false,
	AutomaticCanvasSize = Enum.AutomaticSize.Y, CanvasSize = UDim2.new() }, scriptPage, 10)
local codeLabel = make("TextLabel", { Size = UDim2.new(1, -8, 0, 0), Position = UDim2.fromOffset(4, 2),
	AutomaticSize = Enum.AutomaticSize.Y, BackgroundTransparency = 1, TextColor3 = TEXT, Font = Enum.Font.Code,
	TextSize = 11, TextWrapped = true, Text = "", TextXAlignment = Enum.TextXAlignment.Left,
	TextYAlignment = Enum.TextYAlignment.Top }, codeScroll, 0)
local reportScroll = make("ScrollingFrame", { Position = UDim2.fromOffset(0, 60), Size = UDim2.fromOffset(524, 194),
	BackgroundColor3 = PANEL, ScrollBarThickness = 5, ScrollBarImageColor3 = ACCENT,
	AutomaticCanvasSize = Enum.AutomaticSize.Y, CanvasSize = UDim2.new() }, scriptPage, 10)
make("UIListLayout", { Padding = UDim.new(0, 2), SortOrder = Enum.SortOrder.LayoutOrder }, reportScroll)
make("UIPadding", { PaddingLeft = UDim.new(0, 4), PaddingTop = UDim.new(0, 4) }, reportScroll)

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
local OBF_MARKS = { "luraph", "moonsec", "ironbrew", "prometheus", "psu" }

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

	-- indikasi obfuscation
	local longest = 0
	for _, l in ipairs(lines) do if #l > longest then longest = #l end end
	local _, escN = string.gsub(src, "\\%d%d?%d?", "")
	local ils = 0
	string.gsub(src, "%f[%w_][Il1O0]+%f[^%w_]", function(w) if #w >= 6 then ils = ils + 1 end end)
	local obf = longest > 3000 or escN > 200 or ils > 30
	local lowSrc = string.lower(src)
	for _, m in ipairs(OBF_MARKS) do
		if string.find(lowSrc, m, 1, true) and m ~= "psu" then obf = true end
	end

	-- ringkasan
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
	if S.src then
		scriptInfo.Text = string.format("%d baris | %.1f KB | hal %d/%d", total, #S.src / 1024, S.page, pageCount)
	end
end

local function setMode(m)
	S.mode = m
	codeScroll.Visible = m == "kode"
	reportScroll.Visible = m == "analisis"
	prevCode.Visible, nextCode.Visible = m == "kode", m == "kode"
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
		local b = make("TextButton", { Text = text, RichText = true, Size = UDim2.new(1, -10, 0, 18),
			AutomaticSize = Enum.AutomaticSize.Y, BackgroundColor3 = onClick and PANEL2 or PANEL,
			TextColor3 = color or TEXT, Font = Enum.Font.Gotham, TextSize = 11, TextWrapped = true,
			TextXAlignment = Enum.TextXAlignment.Left, TextYAlignment = Enum.TextYAlignment.Top,
			AutoButtonColor = onClick ~= nil, LayoutOrder = order }, reportScroll, 6)
		make("UIPadding", { PaddingLeft = UDim.new(0, 6), PaddingRight = UDim.new(0, 6), PaddingTop = UDim.new(0, 3),
			PaddingBottom = UDim.new(0, 3) }, b)
		if onClick then b.Activated:Connect(onClick) end
		return b
	end
	if not S.report then
		row("Tempel link script lalu tekan AMBIL (atau salin kode dan tekan TEMPEL).\nScript hanya dibaca & dianalisis, tidak pernah dijalankan.", MUTED)
		return
	end
	for _, id in ipairs(SEC_ORDER) do
		local s = S.report[id]
		if s and #s.items > 0 then
			order = order + 1
			make("TextLabel", { Text = SEC_TITLE[id], Size = UDim2.new(1, -10, 0, 22), BackgroundTransparency = 1,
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
	return nil, "Executor tidak mendukung HttpGet/request. Pakai TEMPEL (salin kodenya dulu)."
end

local function loadSource(src, origin)
	if S.busy then return end
	S.busy = true
	if #src > MAX_FETCH then
		src = string.sub(src, 1, MAX_FETCH)
		setStatus("Script sangat besar, dipotong ke 1.5 MB.", "warn")
	end
	S.src, S.lines, S.hl, S.page, S.report = src, splitLines(src), nil, 1, nil
	scriptInfo.Text = "Menganalisis..."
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
	setStatus(clip(reportToText()) and "Laporan disalin. Tempel ke chat AI untuk penjelasan lebih detail." or "Executor tidak mendukung clipboard.", "ok")
end)

------------------------------------------------------------------ tutup & start
closeX.Activated:Connect(function()
	autoOn = false
	autoToken = autoToken + 1
	saveDB()
	gui:Destroy()
end)

setMode("analisis")
renderReport()
showPage(1)
reindex()
syncButtons()
refresh()

task.spawn(function()
	local info = safe(function() return MarketplaceService:GetProductInfo(game.PlaceId) end)
	if type(info) == "table" and info.Name then
		gameName = tostring(info.Name)
		gameLbl.Text = esc(gameName)
		if fileReady then needFull = needFull or false end
	end
end)

task.spawn(function()
	loading = true
	setStatus("Mencari data tersimpan untuk game ini...", "warn")
	local ok, res = pcall(loadDB)
	loading = false
	syncButtons()
	if ok and res then
		refresh()
		setStatus(string.format("Data lama dimuat: %s objek (scan #%d). Scan lagi untuk menambah.", fmtN(#records), scanNo), "ok")
		if needFull then saveDB() end
		if restoreAuto then setAuto(true) end
	elseif not ok then
		refresh()
		setStatus("Gagal memuat data lama: " .. tostring(res), "bad")
	else
		refresh()
		setStatus("Belum ada data untuk game ini. Tekan SCAN atau nyalakan AUTO. (RightShift = minimize)")
	end
end)
