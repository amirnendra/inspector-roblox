-- DRAXX MAP INSPECTOR (read-only)
-- Hanya membaca objek yang tereplikasi ke client. Tidak mengubah game,
-- tidak memanggil remote, tidak membaca isi script.

local Players = game:GetService("Players")
local HttpService = game:GetService("HttpService")
local UIS = game:GetService("UserInputService")
local LP = Players.LocalPlayer
local PlayerGui = LP:WaitForChild("PlayerGui")

local ROOTS = { "Workspace", "ReplicatedStorage", "Lighting" }
local RHYTHM_KEYS = { "rhythm", "note", "beat", "lane", "song", "chart", "track", "music" }
local PER_PAGE = 40
local FOLDER = "DRAXX_Inspector"

local records, trees, counts = {}, {}, {}
local environment = {}
local scanning = false
local nodeRec, opened = {}, {} -- untuk tampilan TREE
local treeMode = false
local dataPlaceId = game.PlaceId

------------------------------------------------------------------ util
local function safe(fn, default)
	local ok, v = pcall(fn)
	if ok then return v end
	return default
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

local function hasKey(text, keys)
	text = string.lower(text)
	for _, k in ipairs(keys) do
		if string.find(text, k, 1, true) then return true end
	end
	return false
end

local function isPlayerCharacter(obj)
	return obj:IsA("Model") and Players:GetPlayerFromCharacter(obj) ~= nil
end

------------------------------------------------------------------ scan
local function describe(obj, parentPath, source)
	local name, class = obj.Name, obj.ClassName
	local rec = { name = name, class = class, parent = parentPath, source = source, tags = {} }

	local attrs = safe(function() return obj:GetAttributes() end, {})
	for k, v in pairs(attrs) do
		rec.attributes = rec.attributes or {}
		rec.attributes[k] = clean(v)
	end

	local function tag(t) table.insert(rec.tags, t) end
	local path = parentPath .. "." .. name

	if obj:IsA("Folder") or obj:IsA("Model") or obj:IsA("BasePart") or source == "Lighting"
		or hasKey(name, { "map", "stage", "level" }) then
		tag("map")
	end

	local isNpcModel = obj:IsA("Model") and obj:FindFirstChildOfClass("Humanoid") ~= nil
	if isNpcModel or obj:IsA("Humanoid") or name == "HumanoidRootPart"
		or obj:IsA("Animation") or (obj:IsA("Folder") and hasKey(name, { "npc" })) then
		tag("npc")
	end
	if isNpcModel then
		rec.hasRootPart = obj:FindFirstChild("HumanoidRootPart") ~= nil
	end

	if hasKey(path, RHYTHM_KEYS) then tag("rhythm") end

	if obj:IsA("Animation") then
		rec.animationId = safe(function() return obj.AnimationId end)
	elseif obj:IsA("ValueBase") then
		rec.value = safe(function() return clean(obj.Value) end)
	elseif obj:IsA("BasePart") then
		rec.size = safe(function() return tostring(obj.Size) end)
		rec.position = safe(function() return tostring(obj.Position) end)
	end

	return rec
end

local function scan(onProgress)
	records, trees, counts, environment = {}, {}, {}, {}
	nodeRec, opened = {}, {}
	dataPlaceId = game.PlaceId
	local n = 0

	local function walk(obj, parentPath, source, depth)
		if isPlayerCharacter(obj) then return nil end -- privasi pemain lain
		local rec = describe(obj, parentPath, source)
		rec.depth = depth
		table.insert(records, rec)
		counts[rec.class] = (counts[rec.class] or 0) + 1
		n = n + 1
		if n % 400 == 0 then
			onProgress(n)
			task.wait()
		end
		local node = { name = rec.name, class = rec.class }
		nodeRec[node] = rec
		local path = parentPath .. "." .. rec.name
		for _, child in ipairs(safe(function() return obj:GetChildren() end, {})) do
			local sub = walk(child, path, source, depth + 1)
			if sub then
				node.children = node.children or {}
				table.insert(node.children, sub)
			end
		end
		return node
	end

	for _, rootName in ipairs(ROOTS) do
		local root = safe(function() return game:GetService(rootName) end)
		if root then
			local node = { name = rootName, class = root.ClassName }
			for _, child in ipairs(root:GetChildren()) do
				local sub = walk(child, rootName, rootName, 1)
				if sub then
					node.children = node.children or {}
					table.insert(node.children, sub)
				end
			end
			table.insert(trees, node)
		end
	end

	local L = game:GetService("Lighting")
	for _, p in ipairs({ "ClockTime", "Brightness", "Ambient", "OutdoorAmbient", "FogStart", "FogEnd", "FogColor" }) do
		environment["Lighting." .. p] = safe(function() return clean(L[p]) end)
	end
	local T = workspace:FindFirstChildOfClass("Terrain")
	if T then
		for _, p in ipairs({ "WaterColor", "WaterTransparency", "WaterWaveSize", "MaxExtents" }) do
			environment["Terrain." .. p] = safe(function() return clean(T[p]) end)
		end
	end
	return n
end

------------------------------------------------------------------ UI
local BG = Color3.fromRGB(10, 13, 20)
local PANEL = Color3.fromRGB(19, 25, 38)
local BLUE = Color3.fromRGB(0, 140, 255)
local TEXT = Color3.fromRGB(230, 240, 255)

local old = PlayerGui:FindFirstChild("DRAXX_Inspector")
if old then old:Destroy() end

local gui = Instance.new("ScreenGui")
gui.Name = "DRAXX_Inspector"
gui.ResetOnSpawn = false
gui.ZIndexBehavior = Enum.ZIndexBehavior.Sibling
gui.DisplayOrder = 50
gui.Parent = PlayerGui

local function make(class, props, parent)
	local o = Instance.new(class)
	for k, v in pairs(props) do o[k] = v end
	if o:IsA("GuiObject") then
		o.BorderSizePixel = 0
		local c = Instance.new("UICorner")
		c.CornerRadius = UDim.new(0, 6)
		c.Parent = o
	end
	o.Parent = parent
	return o
end

local function button(text, pos, size, parent)
	return make("TextButton", { Text = text, Position = pos, Size = size, BackgroundColor3 = PANEL,
		TextColor3 = TEXT, Font = Enum.Font.GothamBold, TextSize = 11 }, parent)
end

local main = make("Frame", { AnchorPoint = Vector2.new(0.5, 0.5), Position = UDim2.fromScale(0.5, 0.5),
	Size = UDim2.fromOffset(460, 330), BackgroundColor3 = BG }, gui)
make("UIStroke", { Color = BLUE, Thickness = 1.5 }, main)

-- Skala otomatis untuk layar kecil
local scale = make("UIScale", {}, main)
local view = workspace.CurrentCamera.ViewportSize
scale.Scale = math.min(1, (view.X - 20) / 460, (view.Y - 40) / 330)

local title = make("TextLabel", { Text = "  DRAXX  |  MAP INSPECTOR", Size = UDim2.new(1, -40, 0, 30),
	BackgroundTransparency = 1, TextColor3 = BLUE, Font = Enum.Font.GothamBlack, TextSize = 15,
	TextXAlignment = Enum.TextXAlignment.Left, Active = true }, main)
local minimize = button("-", UDim2.new(1, -34, 0, 4), UDim2.fromOffset(28, 22), main)
local open = button("DRAXX", UDim2.new(0, 10, 0.4, 0), UDim2.fromOffset(60, 32), gui)
open.BackgroundColor3 = BLUE
open.Visible = false
minimize.Activated:Connect(function() main.Visible = false; open.Visible = true end)
open.Activated:Connect(function() main.Visible = true; open.Visible = false end)

-- Geser window (sentuh / mouse)
local drag, dragStart, startPos
title.InputBegan:Connect(function(i)
	if i.UserInputType == Enum.UserInputType.Touch or i.UserInputType == Enum.UserInputType.MouseButton1 then
		drag, dragStart, startPos = i, i.Position, main.Position
	end
end)
local c1 = UIS.InputChanged:Connect(function(i)
	if drag and (i == drag or i.UserInputType == Enum.UserInputType.MouseMovement) then
		local d = i.Position - dragStart
		main.Position = UDim2.new(startPos.X.Scale, startPos.X.Offset + d.X, startPos.Y.Scale, startPos.Y.Offset + d.Y)
	end
end)
local c2 = UIS.InputEnded:Connect(function(i)
	if drag and (i == drag or i.UserInputType == Enum.UserInputType.MouseButton1) then drag = nil end
end)
gui.Destroying:Connect(function() c1:Disconnect(); c2:Disconnect() end)

local TABS = { { "SEMUA", nil }, { "MAP", "map" }, { "NPC", "npc" }, { "RHYTHM", "rhythm" } }
local activeTag, page = nil, 1
local filtered = {}
local tabButtons = {}
for i, t in ipairs(TABS) do
	tabButtons[i] = button(t[1], UDim2.fromOffset(8 + (i - 1) * 112, 34), UDim2.fromOffset(108, 24), main)
end

local search = make("TextBox", { PlaceholderText = "Cari nama / path...", Text = "", ClearTextOnFocus = false,
	Position = UDim2.fromOffset(8, 62), Size = UDim2.fromOffset(200, 24), BackgroundColor3 = PANEL,
	TextColor3 = TEXT, Font = Enum.Font.Gotham, TextSize = 11 }, main)

local CLASSES = { "Semua", "Folder", "Model", "BasePart", "SpawnLocation", "Humanoid", "Animation", "ValueBase" }
local SOURCES = { "Semua", "Workspace", "ReplicatedStorage", "Lighting" }
local classIdx, sourceIdx = 1, 1
local classBtn = button("Class: Semua", UDim2.fromOffset(212, 62), UDim2.fromOffset(120, 24), main)
local sourceBtn = button("Area: Semua", UDim2.fromOffset(336, 62), UDim2.fromOffset(116, 24), main)

local list = make("ScrollingFrame", { Position = UDim2.fromOffset(8, 90), Size = UDim2.fromOffset(444, 144),
	BackgroundColor3 = PANEL, ScrollBarThickness = 5, ScrollBarImageColor3 = BLUE,
	AutomaticCanvasSize = Enum.AutomaticSize.Y, CanvasSize = UDim2.new() }, main)
make("UIListLayout", { Padding = UDim.new(0, 2), SortOrder = Enum.SortOrder.LayoutOrder }, list)

local status = make("TextLabel", { Text = "Siap. Tekan SCAN.", Position = UDim2.fromOffset(8, 238),
	Size = UDim2.fromOffset(444, 22), BackgroundTransparency = 1, TextColor3 = BLUE,
	Font = Enum.Font.Gotham, TextSize = 11, TextXAlignment = Enum.TextXAlignment.Left,
	TextTruncate = Enum.TextTruncate.AtEnd }, main)

local scanBtn = button("SCAN", UDim2.fromOffset(8, 266), UDim2.fromOffset(90, 26), main)
scanBtn.BackgroundColor3 = BLUE
local prevBtn = button("<", UDim2.fromOffset(102, 266), UDim2.fromOffset(34, 26), main)
local nextBtn = button(">", UDim2.fromOffset(140, 266), UDim2.fromOffset(34, 26), main)
local exportAll = button("EXPORT SEMUA", UDim2.fromOffset(178, 266), UDim2.fromOffset(135, 26), main)
local exportFil = button("EXPORT FILTER", UDim2.fromOffset(317, 266), UDim2.fromOffset(135, 26), main)

local treeBtn = button("TAMPILAN: LIST", UDim2.fromOffset(8, 296), UDim2.fromOffset(145, 26), main)
local sumBtn = button("RINGKASAN JSON", UDim2.fromOffset(157, 296), UDim2.fromOffset(146, 26), main)
local loadBtn = button("BUKA FILE", UDim2.fromOffset(307, 296), UDim2.fromOffset(145, 26), main)

local detail = make("Frame", { Position = UDim2.fromOffset(8, 34), Size = UDim2.fromOffset(444, 200),
	BackgroundColor3 = PANEL, Visible = false, ZIndex = 5, Active = true }, main)
local closeBtn = button("TUTUP", UDim2.fromOffset(374, 4), UDim2.fromOffset(66, 22), detail)
local copyBtn = button("SALIN", UDim2.fromOffset(304, 4), UDim2.fromOffset(66, 22), detail)
closeBtn.BackgroundColor3, copyBtn.BackgroundColor3 = BLUE, BG
local detailScroll = make("ScrollingFrame", { Position = UDim2.fromOffset(4, 30), Size = UDim2.fromOffset(436, 166),
	BackgroundColor3 = BG, ScrollBarThickness = 5, ScrollBarImageColor3 = BLUE,
	AutomaticCanvasSize = Enum.AutomaticSize.Y, CanvasSize = UDim2.new() }, detail)
local detailText = make("TextBox", { Size = UDim2.new(1, -8, 0, 0), AutomaticSize = Enum.AutomaticSize.Y,
	BackgroundTransparency = 1, TextColor3 = TEXT, Font = Enum.Font.Code, TextSize = 11, TextWrapped = true,
	TextEditable = false, ClearTextOnFocus = false, MultiLine = true, Text = "",
	TextXAlignment = Enum.TextXAlignment.Left, TextYAlignment = Enum.TextYAlignment.Top }, detailScroll)
for _, o in ipairs(detail:GetDescendants()) do
	if o:IsA("GuiObject") then o.ZIndex = 6 end
end

-- JSON berindentasi agar mudah dibaca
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
	table.sort(keys)
	for _, k in ipairs(keys) do
		table.insert(out, inner .. HttpService:JSONEncode(k) .. ": " .. pretty(v[k], inner))
	end
	return "{\n" .. table.concat(out, ",\n") .. "\n" .. indent .. "}"
end

local fullText = ""
local function showJSON(value)
	local ok, text = pcall(pretty, value)
	fullText = ok and text or ("Gagal membuat JSON: " .. tostring(text))
	detailText.Text = #fullText > 12000 and (string.sub(fullText, 1, 12000) .. "\n... (dipotong, tekan SALIN)") or fullText
	detailScroll.CanvasPosition = Vector2.new()
	detail.Visible = true
end
closeBtn.Activated:Connect(function() detail.Visible = false end)
copyBtn.Activated:Connect(function()
	if setclipboard then
		setclipboard(fullText)
		status.Text = "JSON disalin."
	else
		status.Text = "Executor tidak mendukung clipboard."
	end
end)

local function matches(r)
	if activeTag and not table.find(r.tags, activeTag) then return false end
	local src = SOURCES[sourceIdx]
	if src ~= "Semua" and r.source ~= src then return false end
	local want = CLASSES[classIdx]
	if want ~= "Semua" then
		if want == "BasePart" then
			if r.size == nil then return false end
		elseif want == "ValueBase" then
			if not string.find(r.class, "Value$") then return false end
		elseif r.class ~= want then
			return false
		end
	end
	local q = string.lower(search.Text)
	if q ~= "" then
		local hay = string.lower(r.parent .. "." .. r.name .. " " .. r.class)
		if not string.find(hay, q, 1, true) then return false end
	end
	return true
end

local function treeRows()
	local rows = {}
	local function visit(node, depth)
		table.insert(rows, { node = node, depth = depth })
		if opened[node] then
			for _, child in ipairs(node.children or {}) do visit(child, depth + 1) end
		end
	end
	for _, root in ipairs(trees) do visit(root, 0) end
	return rows
end

local function render(keepScroll)
	local scroll = list.CanvasPosition
	for _, c in ipairs(list:GetChildren()) do
		if c:IsA("TextButton") then c:Destroy() end
	end
	local items = treeMode and treeRows() or filtered
	local pages = math.max(1, math.ceil(#items / PER_PAGE))
	page = math.clamp(page, 1, pages)
	for i = (page - 1) * PER_PAGE + 1, math.min(page * PER_PAGE, #items) do
		local item = items[i]
		local row = button("", UDim2.new(), UDim2.new(1, -6, 0, 30), list)
		row.LayoutOrder = i
		row.BackgroundColor3 = BG
		row.Font = Enum.Font.Gotham
		row.TextSize = 10
		row.TextXAlignment = Enum.TextXAlignment.Left
		row.TextTruncate = Enum.TextTruncate.AtEnd
		if treeMode then
			local node = item.node
			local mark = node.children and (opened[node] and "[-] " or "[+] ") or "     "
			row.Text = string.rep("   ", math.min(item.depth, 12)) .. mark .. node.name .. "  [" .. node.class .. "]"
			row.Size = UDim2.new(1, -40, 0, 26)
			row.Activated:Connect(function()
				if node.children then
					opened[node] = not opened[node]
					render(true)
				else
					showJSON(nodeRec[node] or { name = node.name, class = node.class })
				end
			end)
			-- tombol info di ujung kanan baris
			local holder = make("Frame", { BackgroundTransparency = 1, Position = UDim2.new(1, 2, 0, 0),
				Size = UDim2.fromOffset(32, 26) }, row)
			local info = button("i", UDim2.new(), UDim2.fromScale(1, 1), holder)
			info.BackgroundColor3 = BLUE
			info.Activated:Connect(function()
				showJSON(nodeRec[node] or { name = node.name, class = node.class })
			end)
		else
			row.Text = item.name .. "  [" .. item.class .. "]\n" .. item.parent
			row.Activated:Connect(function() showJSON(item) end)
		end
	end
	list.CanvasPosition = keepScroll and scroll or Vector2.new()
	status.Text = string.format("%s %d | total %d objek | halaman %d/%d",
		treeMode and "Baris tree" or "Hasil", #items, #records, page, pages)
end

local function refresh()
	if scanning then return end
	filtered = {}
	for _, r in ipairs(records) do
		if matches(r) then table.insert(filtered, r) end
	end
	page = 1
	detail.Visible = false
	treeBtn.Text = treeMode and "TAMPILAN: TREE" or "TAMPILAN: LIST"
	for i, t in ipairs(TABS) do
		tabButtons[i].BackgroundColor3 = (t[2] == activeTag) and BLUE or PANEL
	end
	render()
end

for i, t in ipairs(TABS) do
	tabButtons[i].Activated:Connect(function() activeTag = t[2]; treeMode = false; refresh() end)
end
classBtn.Activated:Connect(function()
	classIdx = classIdx % #CLASSES + 1
	classBtn.Text = "Class: " .. CLASSES[classIdx]
	treeMode = false
	refresh()
end)
sourceBtn.Activated:Connect(function()
	sourceIdx = sourceIdx % #SOURCES + 1
	sourceBtn.Text = "Area: " .. SOURCES[sourceIdx]
	treeMode = false
	refresh()
end)
search.FocusLost:Connect(function() treeMode = false; refresh() end)
prevBtn.Activated:Connect(function() if not scanning then page = page - 1; render() end end)
nextBtn.Activated:Connect(function() if not scanning then page = page + 1; render() end end)

scanBtn.Activated:Connect(function()
	if scanning then return end
	scanning = true
	status.Text = "Memindai..."
	local ok, result = pcall(scan, function(n) status.Text = "Memindai... " .. n .. " objek" end)
	scanning = false
	if ok then refresh() else status.Text = "Scan gagal: " .. tostring(result) end
end)

------------------------------------------------------------------ export
local function export(items, includeTree)
	if scanning then return end
	if #items == 0 then status.Text = "Tidak ada data. Scan dulu."; return end
	if not writefile then status.Text = "Executor tidak mendukung writefile."; return end
	status.Text = "Mengekspor..."
	task.wait()
	local ok, err = pcall(function()
		if makefolder and isfolder and not isfolder(FOLDER) then makefolder(FOLDER) end
		local base = FOLDER .. "/map_" .. tostring(dataPlaceId) .. "_" .. os.date("%Y%m%d_%H%M%S")
		local classCounts = {}
		for _, r in ipairs(items) do classCounts[r.class] = (classCounts[r.class] or 0) + 1 end
		writefile(base .. "_database.json", HttpService:JSONEncode({
			tool = "DRAXX Map Inspector",
			placeId = dataPlaceId,
			complete = includeTree,
			scannedAt = os.date("%Y-%m-%d %H:%M:%S"),
			totalObjects = #items,
			classCounts = classCounts,
			environment = environment,
			objects = items,
		}))
		if includeTree then
			writefile(base .. "_hierarchy.json", HttpService:JSONEncode({ placeId = dataPlaceId, roots = trees }))
		end
		status.Text = "Tersimpan: " .. base .. "_database.json"
	end)
	if not ok then status.Text = "Export gagal: " .. tostring(err) end
end

exportAll.Activated:Connect(function() export(records, true) end)
exportFil.Activated:Connect(function() export(filtered, false) end)
------------------------------------------------------------------ tampilan & file
treeBtn.Activated:Connect(function()
	if scanning then return end
	treeMode = not treeMode
	refresh()
	if treeMode and #trees == 0 then status.Text = "Tree kosong. Scan dulu atau buka file EXPORT SEMUA." end
end)

sumBtn.Activated:Connect(function()
	if scanning then return end
	local classCounts, tagCounts = {}, {}
	for _, r in ipairs(records) do
		classCounts[r.class] = (classCounts[r.class] or 0) + 1
		for _, t in ipairs(r.tags or {}) do tagCounts[t] = (tagCounts[t] or 0) + 1 end
	end
	showJSON({ placeId = dataPlaceId, totalObjects = #records, categoryCounts = tagCounts,
		classCounts = classCounts, environment = environment })
end)

-- susun ulang tree dari urutan objek + depth
local function rebuildTree()
	trees, nodeRec, opened = {}, {}, {}
	local stack, source = {}, nil
	for _, r in ipairs(records) do
		if r.source ~= source then
			source = r.source
			stack = { [0] = { name = source, class = source } }
			table.insert(trees, stack[0])
		end
		local parent = r.depth and stack[r.depth - 1]
		if parent then
			local node = { name = r.name, class = r.class }
			nodeRec[node] = r
			stack[r.depth] = node
			parent.children = parent.children or {}
			table.insert(parent.children, node)
		end
	end
end

-- tiap tekan membuka file berikutnya, mulai dari yang terbaru
local fileIdx = 0
loadBtn.Activated:Connect(function()
	if scanning then return end
	if not (listfiles and readfile and isfolder) then status.Text = "Executor tidak mendukung baca file."; return end
	local ok, err = pcall(function()
		local files = {}
		if isfolder(FOLDER) then
			for _, f in ipairs(listfiles(FOLDER)) do
				if string.sub(f, -14) == "_database.json" then table.insert(files, f) end
			end
		end
		if #files == 0 then status.Text = "Belum ada file tersimpan."; return end
		table.sort(files, function(x, y)
			return (string.match(x, "(%d+_%d+)_database") or x) > (string.match(y, "(%d+_%d+)_database") or y)
		end)
		fileIdx = fileIdx % #files + 1
		local data = HttpService:JSONDecode(readfile(files[fileIdx]))
		records = data.objects or {}
		environment = data.environment or {}
		dataPlaceId = data.placeId or 0
		if data.complete then rebuildTree() else trees, nodeRec, opened = {}, {}, {} end
		activeTag, classIdx, sourceIdx, search.Text, treeMode = nil, 1, 1, "", false
		classBtn.Text, sourceBtn.Text = "Class: Semua", "Area: Semua"
		refresh()
		status.Text = string.format("File %d/%d: %s (%d objek)", fileIdx, #files,
			string.match(files[fileIdx], "[^/\\]+$") or files[fileIdx], #records)
	end)
	if not ok then status.Text = "Gagal buka file: " .. tostring(err) end
end)

refresh()
status.Text = "Siap. Tekan SCAN."
