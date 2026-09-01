--Roblox: Zazarya, Discord: zazaryaa
--!strict
-- this module, DrawCanvas is 2D drawing system created using Parts inside a ViewportFrame and groups them by layer Model
-- the drawing UI uses its methods to change the state of DrawCanvas, such as its brush settings, layers, and undo or redo
local ReplicatedStorage = game:GetService("ReplicatedStorage") -- storage folder for the scripts
local TweenService = game:GetService("TweenService") -- service for creating smooth animations
local GuiService = game:GetService("GuiService") -- has methods/functions that helps get proper 2d mouse position
local UserInputService = game:GetService("UserInputService") --lets me connect functions to user input
local RunService = game:GetService("RunService") -- lets me connect functions that run every frame

local libs = ReplicatedStorage.Modules.Shared.Libs

-- these project modules are stored separately in ReplicatedStorage, so each require notes the part used here
local UINotification = require(ReplicatedStorage.Modules.Client.LibsClient.UIStackDynamic.UINotification) -- displays the drawing limit error
local UserInput = require(ReplicatedStorage.Modules.Client.LibsClient.UserInput) -- accepts mouse button 1, touch, and gamepad R2 as primary input
local TableUtil = require(ReplicatedStorage.Modules.Shared.Libs.TableUtil) -- maps, moves, swaps, and searches layer array entries
local TaskUtil = require(ReplicatedStorage.Modules.Shared.Libs.TaskUtil) -- runs a named function a requested number of times per second
local Color = require(ReplicatedStorage.Modules.Shared.Libs.Color) -- defines Color3Alpha and compares its color and transparency
local Signal = require(libs.Signal) -- creates the typed events exposed by each DrawCanvas
local Janitor = require(libs.Janitor) -- owns Signals and RBXScriptConnections for cleanup

export type EditMode = "Draw" | "Erase"
export type RevertAction = 'Undo' | 'Redo'
export type Color3Alpha = Color.Color3Alpha
-- transparentCanvas hides the white Canvas Part in a layer preview
export type SyncLayerPartsArgs = {transparentCanvas: boolean?}

-- a DrawLayer keeps its UI label separate from its position in _Layers
-- the _Layers array position controls the layer Model's Y position
export type DrawLayer = {
	indexDisplay: number, -- stable number displayed by the layer UI
	DrawingPartHolder: Model, -- parents every stroke Part so the layer can move or hide as one Model
	HeightIncrement: number, -- separates colors on Y so Parts at the same XZ position do not flicker
	lastColorUsed: Color3Alpha?, -- decides whether returning to this layer needs another color offset
	destroyed: boolean? -- lets undo and redo skip a deleted layer that their entries still reference
}

-- one history entry stores every Part changed during one mouse hold
-- erased or undone Parts keep the same Instances with Parent set to nil, allowing undo or redo to use them again
export type RevertStackValue = {action: EditMode, layer: DrawLayer, parts: {Part}}

local color3AlphaIsEqual = Color.color3AlphaIsEqual -- local alias used by SetColor to compare both fields

-- Color3Alpha uses Roblox transparency, where 0 is opaque and 1 is invisible
local DEF_Color: Color3Alpha = {color = Color3.new(0, 0, 0), a = 0}
local DEF_DrawSize = 15
local DEF_EraseSize = 80
-- UI brush values are divided by 8 before they become Part diameters in studs
local DEF_SizeDivisor = 8
-- each used color moves 0.001 studs above the previous color in the same layer
local DEF_HeightIncrement = 0.001

local DEF_PartHeightSize = DEF_HeightIncrement -- point and line Parts use the same thin Y size as one color gap
-- the mouse to ray calculation and WorldModel:Raycast both use a 250 stud distance
local DEF_RaycastDistance = 250
local DEF_RenderPriority = Enum.RenderPriority.Input.Value -- samples held input at Roblox's input render priority
local DEF_BindRenderName = "DrawCanvas_Action" -- prefix combined with a unique canvas number
local fieldOfViewDefault = 70 -- Camera FieldOfView used to calculate the ray direction
local nextBindRenderId = 0 -- increases once per DrawCanvas created on this client

-- layer Models are 0.2 studs apart, equal to 200 color offsets
-- XZ still carries the drawing while Y separates layers and overlapping colors
local DEF_LayerStudHeight = 200 * DEF_HeightIncrement
local DEF_MaxLayers = 5

-- stroke Parts use XZ as the 2D canvas axes, while layers and color offsets determine Y
local DEF_CanvasWidth = 152.381
local DEF_CanvasHeight = 128 -- Z size because the Camera looks down the Y axis
local DEF_CanvasDepth = 0.001 -- thin Y size keeps Canvas below the layer Models
local DEF_CanvasColor = Color3.new(1, 1, 1)
local DEF_CanvasPos = Vector3.new(0, 0, 0)
local DEF_WorldModelName = "WorldModel"
local DEF_CanvasName = "Canvas"
-- the camera points down the Y axis, making Canvas X and Z the viewport axes
local DEF_CurrentCameraPos = CFrame.new(0, 91, 0)
local DEF_CurrentCameraAngle = CFrame.Angles(math.rad(-90), 0, 0)

local DEF_DrawPointRotation = CFrame.Angles(0, 0, math.rad(90)) -- turns cylinder local X thickness onto canvas Y

-- applies the properties shared by point and line Parts
-- Anchored stops physics from moving strokes, and CastShadow stops one stroke shading another
-- @param part: newly created stroke Part
local function _addDefaultPropertiesToInstanceDrawPart(part: Part)
	part.TopSurface = Enum.SurfaceType.Smooth -- removes studs and inlets from the top face
	part.Material = Enum.Material.SmoothPlastic -- gives every stroke the same Roblox material
	part.CastShadow = false -- stops strokes from casting shadows across nearby strokes
	part.Anchored = true -- keeps WorldModel physics from moving the drawing
end

local static = {} -- fields for this module itself
local instanced = {} -- fields only for instantiated DrawCanvas's
instanced.__index = instanced -- metamethod that makse it so that DrawCanvas methods/functions are looked up in this table


-- newUninit copies this default max layer count into the _MaxLayers field of each DrawCanvas
static.MaxLayers = DEF_MaxLayers
-- maximum number of stroke Parts parented across the visible and hidden layer Models
static.maxDrawingSize = 30000

-- changes the layer limit copied into DrawCanvas objects created after this call
-- @param newMax: maximum entries allowed in the _Layers table of future canvases
function static.SetNewMaxLayers(newMax: number)
	static.MaxLayers = newMax
end

-- creates the Camera, WorldModel, and white Canvas Part used by one drawing viewport
-- @param viewportFrame: ViewportFrame that does not already contain a child named WorldModel
function static.CreateWorldModelAndBlankCanvasAndCameraInSetViewportFrame(viewportFrame: ViewportFrame)
	-- black LightColor removes directional shading while Ambient lights every Part
	viewportFrame.Ambient = Color3.new(1, 1, 1) -- lights every face of the Parts inside the ViewportFrame
	viewportFrame.LightColor = Color3.new(0, 0, 0) -- removes the ViewportFrame's directional light color
	viewportFrame.LightDirection = Vector3.new(0, -1, 0)
	local nCam = Instance.new("Camera") -- creates the Camera rendered by this ViewportFrame
	nCam.FieldOfView = fieldOfViewDefault -- _RaycastInViewport reads the same vertical FieldOfView
	nCam.CFrame = DEF_CurrentCameraPos * DEF_CurrentCameraAngle -- positions the Camera above Canvas and rotates it downward
	viewportFrame.CurrentCamera = nCam -- selects this Camera for the ViewportFrame

	-- WorldModel keeps viewport raycasts and draw Parts separate from Workspace
	local worldModel = Instance.new("WorldModel") -- supplies raycast and overlap methods inside the ViewportFrame
	worldModel.Name = DEF_WorldModelName
	-- layer Models stay under Canvas so raycast and erase can find their Parts
	local nCanvas = Instance.new("Part") -- provides the raycast surface and parent for every layer Model
	nCanvas.Anchored = true
	nCanvas.TopSurface = Enum.SurfaceType.Smooth
	nCanvas.Color = DEF_CanvasColor
	nCanvas.Position = DEF_CanvasPos
	-- Canvas Y thickness stays below the first layer and its color offsets
	nCanvas.Size = Vector3.new(DEF_CanvasWidth, DEF_CanvasDepth, DEF_CanvasHeight) -- XZ form the drawing area and Y stays thin
	nCanvas.Name = DEF_CanvasName

	nCam.Parent = viewportFrame
	nCanvas.Parent = worldModel -- allows WorldModel raycasts to hit the drawing surface
	worldModel.Parent = viewportFrame -- makes the ViewportFrame display Canvas and the layer Models below it
end

-- reports the Model parenting convention used by SetLayerVisibility
-- @param layer: layer record to inspect
-- @return: true while DrawingPartHolder has a parent
function static.layerIsVisible(layer: DrawLayer): boolean
	-- visibility uses the Model parent; SetLayerVisibility preserves each Part's transparency
	return layer.DrawingPartHolder.Parent ~= nil
end

-- copies one layer into a preview ViewportFrame and keeps it updated when Parts are added or removed
-- the layer buttons use this to show each layer's drawing
-- @param viewport: destination that does not already contain a child named WorldModel
-- @param layer: source layer, whose original Parts stay in the drawing viewport
-- @param args: optional preview settings, including transparentCanvas
function static.syncLayerPartsToViewport(viewport: ViewportFrame, layer: DrawLayer, args: SyncLayerPartsArgs?)
	local args: SyncLayerPartsArgs = args or {} -- uses an empty settings table when args is nil
	static.CreateWorldModelAndBlankCanvasAndCameraInSetViewportFrame(viewport)

	-- WaitForChild pauses until each named child exists, :: tells Luau which class was returned
	local worldModel = viewport:WaitForChild(DEF_WorldModelName) :: WorldModel
	local canvas = worldModel:WaitForChild(DEF_CanvasName) :: Part

	if args.transparentCanvas then -- layer thumbnails can show strokes without the white drawing background
		-- transparentCanvas hides the white Canvas while preserving each cloned Part's transparency
		canvas.Transparency = 1
	end

	-- real Part keys identify the exact preview clone removed by ChildRemoved
	local partRealToPartViewport: {[Instance]: Instance} = {}

	-- clones one source Part and records which preview clone belongs to it
	local function onChildAdded(partReal: Instance)
		local partViewport = partReal:Clone() -- copies the source Part's CFrame, size, color, and transparency
		partRealToPartViewport[partReal] = partViewport -- ChildRemoved uses the source Instance as the lookup key
		partViewport.Parent = canvas
	end

	local childRemovedConnection = layer.DrawingPartHolder.ChildRemoved:Connect(function(partReal: Instance)
		local partViewport = partRealToPartViewport[partReal] -- finds the clone paired with the removed source Part
		if partViewport then
			partRealToPartViewport[partReal] = nil -- releases the source and clone references
			-- ChildRemoved destroys preview clones because undo history belongs to the real layer
			partViewport:Destroy()
		end
	end)
	local childAddedConnection = layer.DrawingPartHolder.ChildAdded:Connect(onChildAdded) -- mirrors future strokes into the preview

	-- destroying the preview disconnects both layer listeners and releases the clone table
	viewport.Destroying:Once(function()
		childRemovedConnection:Disconnect()
		childAddedConnection:Disconnect()
		table.clear(partRealToPartViewport) -- releases every remaining source and clone reference
	end)

	-- connect ChildAdded before GetChildren or a Part added between them can be missed
	for _, child in ipairs(layer.DrawingPartHolder:GetChildren()) do -- _ ignores the array index and child is each existing layer child
		onChildAdded(child)
	end
end

-- creates a canvas and immediately connects its viewport and primary input listeners
-- @param viewportFrame: ViewportFrame that receives the canvas Instances and pointer input
-- @return: initialized DrawCanvas with editing enabled
function static.new(viewportFrame: ViewportFrame): DrawCanvas
	return static.newUninit(viewportFrame):Initialize() -- builds the fields first, then connects input listeners
end

-- creates canvas state without connecting input listeners
-- @param viewportFrame: ViewportFrame that receives the canvas Instances
-- @return: DrawCanvas that must pass through Initialize once before editing
function static.newUninit(viewportFrame: ViewportFrame)
	local self = {} -- table that stores one DrawCanvas's fields
	self._ViewportFrame = viewportFrame
	static.CreateWorldModelAndBlankCanvasAndCameraInSetViewportFrame(viewportFrame)

	self._WorldModel = self._ViewportFrame:WaitForChild(DEF_WorldModelName) :: WorldModel
	self._Canvas = self._WorldModel:WaitForChild(DEF_CanvasName) :: Part

	-- CylinderHitboxModel supplies an invisible Hitbox for overlap queries
	-- its HighlightPart carries the visible brush marker
	local cylinderHitboxModel = script.CylinderHitboxModel:Clone() -- gives this canvas a separate Hitbox and HighlightPart
	cylinderHitboxModel.Parent = self._WorldModel
	self._CylinderHitbox = cylinderHitboxModel

	-- GetPartsInPart searches Canvas children, so layers with Parent set to nil are not erased
	local cylinderOverlapParams = OverlapParams.new()
	cylinderOverlapParams.IncludeInstances = {self._Canvas} :: {Instance} -- lets erase check only Canvas and Parts under it
	self._CylinderOverlapParams = cylinderOverlapParams

	-- the ray can hit Canvas and Parts under it, but not the brush Hitbox
	local raycastParams = RaycastParams.new()
	raycastParams.FilterDescendantsInstances = {self._Canvas} -- keeps the marker Model out of ray results
	raycastParams.FilterType = Enum.RaycastFilterType.Include -- limits the ray to Canvas and Parts under it
	self._RaycastParams = raycastParams

	-- each line and point records its neighbors in both directions
	-- erase uses this table to remove a point after its final connected line is gone
	self._PartConnections = {} :: {[Part]: {Part}}

	-- Janitor destroys the Signals and disconnects every input or viewport connection
	self._Janitor = Janitor.new()

	self._Enabled = false
	self._editMode = 'Draw' :: EditMode
	-- these public Signals fire after their matching field changes
	self.editModeChanged = self._Janitor:Add(Signal.new()) :: Signal.Signal<EditMode>
	self.ColorChanged = self._Janitor:Add(Signal.new()) :: Signal.Signal<Color3Alpha>

	-- MouseInViewport controls ray work, holdingOnViewport prevents the same render function from starting twice
	self._MouseInViewport = false
	self._holdingOnViewport = false -- prevents two render functions from editing during one hold
	-- BindToRenderStep names are global across the client
	nextBindRenderId += 1 -- gives this DrawCanvas a number that no earlier canvas used
	self._BindRenderName = DEF_BindRenderName..nextBindRenderId -- prevents one canvas from removing another canvas's render function

	self._DrawSize = DEF_DrawSize
	self._EraseSize = DEF_EraseSize
	self._Color = DEF_Color
	-- a color change advances HeightIncrement only after a Part uses the current offset
	self._CurrentColorUsedOnCurrentHeightIncrement = false
	self._newColorUsedOnHeight = self._Janitor:Add(Signal.new()) :: Signal.Signal<Color3Alpha> -- reports the first Part drawn at a color offset
	-- hidden layer Parts still count because setting the layer Model Parent to nil does not destroy them
	self._totalDrawParts = 0 -- enforces maxDrawingSize without recounting every layer

	-- CurrentLastPoint joins the next sample with a line
	self._CurrentLastPoint = nil :: Part?
	-- CurrentLastPosition rejects duplicate samples and keeps one mouse hold in one history entry
	self._CurrentLastPosition = nil :: Vector3?

	-- layer Models start above the Canvas surface so draws are not placed inside the Canvas
	self._NewLayerCFrame = self._Canvas.CFrame + Vector3.new(0, self._Canvas.Size.Y / 2 + 0.001, 0)

	self._undoStack = {} :: {RevertStackValue} -- stores completed mouse holds from oldest to newest
	self._redoStack = {} :: {RevertStackValue} -- receives entries removed by undo

	-- setmetatable is needed before AddLayer can find the methods stored in instanced
	setmetatable(self, instanced) -- __index lets this object use the methods stored in instanced

	self._MaxLayers = static.MaxLayers -- preserves this canvas limit if the static default changes later
	self._Layers = table.create(self._MaxLayers) :: {DrawLayer} -- allocates capacity while keeping the array length at zero
	-- SetCurrentLayer fires this Signal after it changes the selected DrawLayer
	self._currentLayerChanged = self._Janitor:Add(Signal.new()) :: Signal.Signal<DrawLayer>
	-- AddLayer runs immediately below, so the returned object never exposes a nil CurrentLayer
	self._CurrentLayer = (nil :: any) :: DrawLayer
	(self :: any):AddLayer() -- creates the required first layer through the normal layer path

	return self
end

-- connects viewport pointer events, primary input, marker updates, and viewport cleanup
-- call this once on a value returned by newUninit
-- @return: the same DrawCanvas with editing enabled
function instanced.Initialize(self: DrawCanvas): DrawCanvas
	self:_ResizeCylinderHitbox()

	local function onMouseEnter()
		self._MouseInViewport = true
		-- MouseLeave uses diameter 0, MouseEnter restores the active draw or erase size
		self:_ResizeCylinderHitbox()
	end

	local function onMouseLeave()
		self._MouseInViewport = false
		-- leaving the ViewportFrame ends the draw before the pointer reenters elsewhere
		self._CurrentLastPoint = nil
		self:_ResizeCylinderHitbox(0) -- shrinks Hitbox and HighlightPart to hide the brush marker
	end

	self._Janitor:Add(self._ViewportFrame.MouseEnter:Connect(onMouseEnter)) -- MouseEnter calls onMouseEnter through this connection
	self._Janitor:Add(self._ViewportFrame.MouseLeave:Connect(onMouseLeave)) -- MouseLeave calls onMouseLeave through this connection

	-- this RenderStepped connection moves only the marker, the TaskUtil function edits Parts during a hold
	self._Janitor:Add(RunService.RenderStepped:Connect(function()
		if not self._MouseInViewport or self._holdingOnViewport then -- held input updates the marker through TaskUtil instead
			return
		end

		local ray = self:_RaycastInViewport() -- finds the Canvas position below the current pointer
		if not ray then return end -- no Canvas result means there is no marker position to apply

		self:_PivotCylinderModelToPosition(ray.Position)
	end))

	-- MouseEnter can fire before these connections, read the pointer once
	if UserInput.guiObjectIsAtMouse(self._ViewportFrame, {screenInsets = Enum.ScreenInsets.CoreUISafeInsets}) then
		onMouseEnter()
	else
		onMouseLeave()
	end

	-- UserInputService still receives mouse release outside the ViewportFrame
	self._Janitor:Add(UserInputService.InputBegan:Connect(function(input: InputObject) -- passes the started input into this function
		if not UserInput.IsValidMouse1Input(input) then return end -- accepts mouse button 1, touch, or gamepad R2

		self:_HandleInputHoldOnCanvas()
	end))

	self._Janitor:Add(UserInputService.InputEnded:Connect(function(input: InputObject) -- passes the ended input into this function
		if not UserInput.IsValidMouse1Input(input) then return end

		self:_HandleInputReleaseOnCanvas()
	end))

	self._Janitor:Add(self._ViewportFrame.Destroying:Once(function()
		self:Destroy() -- cleans the DrawCanvas when its ViewportFrame is destroyed
	end))

	self:EnableEditing()

	return self
end

-- permits future input holds without reconnecting the input listeners
-- @return: the same DrawCanvas for call chaining
function instanced.EnableEditing(self: DrawCanvas): DrawCanvas
	self._Enabled = true
	return self
end

-- blocks future input holds while leaving marker and cleanup listeners connected
function instanced.DisableEditing(self: DrawCanvas)
	self._Enabled = false
end

-- changes whether new Draw or Erase holds can begin without reconnecting input listeners
-- @param enabled: true permits a new Draw or Erase hold
function instanced.SetEnabled(self: DrawCanvas, enabled: boolean)
	self._Enabled = enabled
end

-- starts the function that repeatedly draws or erases during one primary input hold
function instanced._HandleInputHoldOnCanvas(self: DrawCanvas)
	--these three conditions reject a disabled canvas, an existing render function, or input outside the ViewportFrame
	if self._Enabled == false or self._holdingOnViewport or not self._MouseInViewport then
		return
	end

	-- TaskUtil counts RenderStepped time and runs this function at no more than 150 samples per second
	-- the cap prevents high refresh rate clients from creating extra stroke Parts for the same pointer movement
	TaskUtil.runEveryHertzBindToRenderStep(self._BindRenderName, DEF_RenderPriority, 150, function()
		local ray = self:_RaycastInViewport() -- returns the X, Y, and Z hit position on Canvas
		if ray == nil then
			-- a missed ray ends the draw segment instead of joining across empty Canvas space
			self._CurrentLastPosition = nil
			return
		end
		-- repeated positions would add another point and a zero length line
		if ray.Position == self._CurrentLastPosition then return end

		-- drawing or erasing after undo removes the saved redo actions
		if #self._redoStack > 0 then -- # returns the number of entries in the redo array
			table.clear(self._redoStack) -- removes every saved redo action
		end

		self:_PivotCylinderModelToPosition(ray.Position)
		if self._editMode == 'Draw' then
			self:_Draw(ray, self._CurrentLayer) -- creates a point and possibly a connecting line
		else
			self:_Erase(ray) -- checks Parts touching the erase Hitbox
		end
	end)
	self._holdingOnViewport = true -- prevents another input from starting the same render function again
end

-- ends the current primary input hold and removes its named render function
function instanced._HandleInputReleaseOnCanvas(self: DrawCanvas)
	self._holdingOnViewport = false
	RunService:UnbindFromRenderStep(self._BindRenderName) -- removes this canvas's named TaskUtil function
	-- clearing both samples keeps the next hold from joining this draw
	self._CurrentLastPoint = nil -- the next point starts without a connecting line
	self._CurrentLastPosition = nil -- the next sample starts a new undo entry
end

-- returns the history entry shared by samples from the same mouse hold and edit mode
-- @param layer: layer changed by this history entry
-- @param action: Draw stores created Parts and Erase stores removed Parts
-- @return: the current hold entry or a new entry appended to _undoStack
function instanced._GetUndoStackValueForAction(self: DrawCanvas, layer: DrawLayer, action: EditMode): RevertStackValue
	table.clear(self._redoStack) -- a new action removes every saved redo action
	local val = self._undoStack[#self._undoStack] -- array order keeps the most recent history entry last
	-- _CurrentLastPosition stays set during a hold, allowing matching samples to reuse this entry
	if self._CurrentLastPosition and val and val.action == action then
		return val
	end

	-- the saved layer lets undo restore Parts even after another layer becomes current
	local valNew = {action = action, layer = layer, parts = {}} -- Parts from later samples append to this table
	table.insert(self._undoStack, valNew) -- undo handles the last array entry first
	return valNew
end

-- stores each Part in the other's connection table so erase can find points with no remaining line
-- @param part0: one stroke Part in the relationship
-- @param part1: the neighboring stroke Part
function instanced._AddPartConnections(self: DrawCanvas, part0: Part, part1: Part)
	local part0ConnTab = self._PartConnections[part0] -- list of Parts already connected to part0
	local part1ConnTab = self._PartConnections[part1] -- list of Parts already connected to part1

	-- existing arrays append because a line has two points and a shared point can have two lines
	if part0ConnTab == nil then
		self._PartConnections[part0] = {part1} -- starts part0's connection list with part1
	else
		table.insert(part0ConnTab, part1) -- preserves earlier neighbors such as the other point on a line
	end
	if part1ConnTab == nil then
		self._PartConnections[part1] = {part0} -- starts part1's connection list with part0
	else
		table.insert(part1ConnTab, part0) -- stores the relationship on both Parts
	end
end

-- converts one Canvas ray sample into a point and, when possible, a line from the previous point
-- @param ray: Canvas result whose Position supplies the new XZ sample
-- @param layer: layer Model that receives the created Parts
function instanced._Draw(self: DrawCanvas, ray: RaycastResult, layer: DrawLayer)
	local currentLastPoint = self._CurrentLastPoint -- nil marks the first sample of a disconnected stroke segment
	-- the first sample adds one point; connected samples add a line and endpoint
	local partsToAdd = if currentLastPoint then 2 else 1
	-- count both connected Parts before creation or the drawing limit can be exceeded by one
	if self._totalDrawParts + partsToAdd > static.maxDrawingSize then
		UINotification.notifications.error:New('Drawing reached maximum allowed size, please erase to draw more!') -- uses the demo's notification API
		return
	end

	local rayPos = ray.Position
	local line: Part
	local undoStackValue = self:_GetUndoStackValueForAction(self._CurrentLayer, 'Draw') -- groups this sample with the current hold

	if currentLastPoint ~= nil then -- a previous endpoint means this sample continues the same stroke segment
		line = self:_DrawLine(layer, currentLastPoint.Position, rayPos) -- spans the previous and current XZ samples
		table.insert(undoStackValue.parts, line) -- undo needs the exact created Part Instance
		self:_AddPartConnections(line, currentLastPoint) -- records the line's first endpoint
	end

	local newPoint = self:_DrawPoint(layer, rayPos) -- covers the current sample and rounds the stroke end
	table.insert(undoStackValue.parts, newPoint) -- stores the endpoint in the same hold entry
	if line ~= nil then
		self:_AddPartConnections(line, newPoint) -- records the line's second endpoint
	end

	if not self._CurrentColorUsedOnCurrentHeightIncrement then -- fires once for the first Part using this Y offset
		self._CurrentColorUsedOnCurrentHeightIncrement = true -- later color changes now reserve another Y offset
		self._newColorUsedOnHeight:Fire(self._Color) -- previews can react when this color first appears at the offset
	end

	self._CurrentLayer.lastColorUsed = self._Color -- layer selection compares against the last color drawn here
	self._CurrentLastPoint = newPoint -- the next sample can create a line from this endpoint
	self._CurrentLastPosition = rayPos -- rejects a duplicate sample and keeps the hold in one undo entry
end

-- removes selected layer Parts touching the erase Hitbox
-- @param ray: Canvas result used to remember the latest sample position
function instanced._Erase(self: DrawCanvas, ray: RaycastResult)
	-- Drawing after erase starts a new stroke instead of connecting to a point removed during erase
	self._CurrentLastPoint = nil

	local undoStackValue = self:_GetUndoStackValueForAction(self._CurrentLayer, 'Erase') -- stores every removed Part for this hold

	-- GetPartsInPart sees every visible layer, the Parent check keeps erase on the selected layer
	for _, part in ipairs(self._WorldModel:GetPartsInPart(self._CylinderHitbox.Hitbox, self._CylinderOverlapParams)) do -- part is each Part touching the erase Hitbox
		-- only Parts parented to _CurrentLayer pass this check
		if part:IsA('BasePart') and part.Parent == self._CurrentLayer.DrawingPartHolder then
			-- :: Part is valid because DrawingPartHolder only stores Parts created by this module
			self:_DestroyPartAndConnectedPartsOfPart(part :: Part, undoStackValue) -- removes the hit Part and connected points that no longer have a line
		end
	end

	self._CurrentLastPosition = ray.Position -- later samples in this hold reuse the same erase history entry
end

-- sets a stroke Part Parent to nil so undo and redo can use the same Instance again
-- @param part: point or line removed from its layer Model
-- @param undoValue: history entry receiving the Part, or nil during history playback
function instanced._DestroyPart(self: DrawCanvas, part: Part, undoValue: RevertStackValue?)
	-- history playback omits undoValue so replaying an entry does not record another entry
	if undoValue then
		table.insert(undoValue.parts, part) -- keeps the same Instance available for undo
	end
	part.Parent = nil -- removes the Part from the drawing and from Raycast or GetPartsInPart results
	-- Parts with Parent set to nil stop counting until undo adds them back
	self._totalDrawParts -= 1
end

-- removes a hit Part and any connected point left without a line
-- @param part: Part found inside the erase Hitbox
-- @param undoValue: erase entry receiving every Part removed by this operation
function instanced._DestroyPartAndConnectedPartsOfPart(self: DrawCanvas, part: Part, undoValue: RevertStackValue)
	self:_DestroyPart(part, undoValue)
	local connectedParts = self._PartConnections[part] -- list of Parts connected to the Part being erased
	if connectedParts then -- Parts with no recorded connections have no table entry
		for _, connPart in connectedParts do -- _ ignores the array index and connPart is each connected Part
			local connectedParts2 = self._PartConnections[connPart] -- reads the connected Part's own connection list
			if connectedParts2 then -- each connection is stored on both Parts
				-- remove the erased Part before checking the neighbor's connection count
				local indexConnPart = table.find(connectedParts2, part) -- finds the erased Part inside the connected Part's list
				if indexConnPart then
					table.remove(connectedParts2, indexConnPart) -- removes the erased Part from that connection list
				end
				if #connectedParts2 == 0 and connPart.Parent then -- # counts connections left, Parent prevents removing the same point twice
					-- a point with no remaining line is erased in the same undo entry
					self:_DestroyPart(connPart, undoValue)
				end
			end
		end
	end
end

-- creates the circular endpoint used at one pointer sample
-- @param layer: layer Model that receives the point
-- @param position: ray hit whose XZ coordinates place the point
-- @return: new cylinder Part kept for undo and line connections
function instanced._DrawPoint(self: DrawCanvas, layer: DrawLayer, position: Vector3): Part
	local scaledBrushSize = self:ScaledSizeOf('Draw') -- converts the UI draw size into a stud diameter
	local color = self._Color

	local nPoint = Instance.new("Part") -- creates the cylinder used for one pointer sample
	_addDefaultPropertiesToInstanceDrawPart(nPoint)
	nPoint.Shape = Enum.PartType.Cylinder -- makes the two equal size axes form the circular face
	nPoint.Size = Vector3.new(DEF_PartHeightSize, scaledBrushSize, scaledBrushSize) -- local X is thickness and YZ are diameter
	nPoint.Color = color.color
	nPoint.Transparency = color.a
	-- Cylinder thickness starts on local X; rotate it onto world Y
	nPoint.CFrame = DEF_DrawPointRotation -- rotates local X thickness onto the canvas Y axis
	-- discard the ray Y because _AddPartToCanvas applies the selected layer and color offsets
	self:_AddPartToCanvas(nPoint, Vector3.new(position.X, 0, position.Z), layer) -- keeps only the drawing plane coordinates
	return nPoint
end

-- creates one rectangular stroke section between consecutive pointer samples
-- @param layer: layer Model that receives the line
-- @param position0: previous point X, Y, and Z position inside WorldModel
-- @param position1: current ray X, Y, and Z position inside WorldModel
-- @return: new rectangular Part kept for undo and point connections
function instanced._DrawLine(self: DrawCanvas, layer: DrawLayer, position0: Vector3, position1: Vector3): Part
	local color = self._Color

	-- angle and length place one rectangular Part between consecutive XZ samples
	local angle = math.atan2(position1.X - position0.X, position1.Z - position0.Z) -- gives the Y rotation from the XZ direction
	local length = math.sqrt((position0.X - position1.X) ^ 2 + (position0.Z - position1.Z) ^ 2) -- uses 2D distance for local Z size

	-- the midpoint keeps both samples equally far from the rectangular Part ends
	local newPosition = Vector3.new(
		(position0.X + position1.X) / 2,
		0,
		(position0.Z + position1.Z) / 2
	)

	local nRect = Instance.new("Part") -- creates the rectangular Part joining two pointer samples
	_addDefaultPropertiesToInstanceDrawPart(nRect)
	-- local Z spans the samples while local X keeps the brush width
	nRect.Size = Vector3.new(self:ScaledSizeOf('Draw'), DEF_PartHeightSize, length) -- local Y is the thin layer axis
	nRect.Color = color.color
	nRect.Transparency = color.a
	-- rotating around Y aligns the line in XZ without changing its layer height
	nRect.CFrame = CFrame.Angles(0, angle, 0) -- rotates local Z toward the current sample
	self:_AddPartToCanvas(nRect, newPosition, layer) -- adds layer height after calculating the XZ midpoint
	return nRect
end

-- combines a layer Model pivot with its current color separation offset
-- @param layer: layer whose Model and HeightIncrement supply the Y position
-- @return: offset added to a stroke Part's XZ position
function instanced._AddedPositionOfDrawPartFromLayer(self: DrawCanvas, layer: DrawLayer): Vector3
	-- GetPivot supplies the layer height and HeightIncrement moves the current color above earlier colors
	return layer.DrawingPartHolder:GetPivot().Position + Vector3.new(0, layer.HeightIncrement, 0)
end

-- reads the selected layer offset used when a new stroke Part is positioned
-- @return: current layer Model position plus its color HeightIncrement
function instanced._AddedPositionOfDrawPartFromCurrentLayer(self: DrawCanvas): Vector3
	return self:_AddedPositionOfDrawPartFromLayer(self._CurrentLayer)
end

-- places a new or restored stroke Part and counts it as part of the drawing
-- @param part: point or line being added
-- @param positionNoY: XZ position with Y cleared before layer offsets are added
-- @param layer: Model that receives the Part, including the layer saved by history
function instanced._AddPartToCanvas(self: DrawCanvas, part: Part, positionNoY: Vector3, layer: DrawLayer)
	part.Position = positionNoY + self:_AddedPositionOfDrawPartFromCurrentLayer() -- adds the selected layer pivot and color offset
	--parenting once lets layer visibility and PivotTo affect every draw Part together
	part.Parent = layer.DrawingPartHolder -- history can restore the Part to the layer saved with its action
	self._totalDrawParts += 1 -- restored Parts count toward maxDrawingSize again
end

-- turns the mouse position into a ray from the ViewportFrame Camera and returns its Canvas hit
-- @return: the Canvas RaycastResult, or nil when the pointer is outside or the ray misses
function instanced._RaycastInViewport(self: DrawCanvas): RaycastResult?
	local viewport = self._ViewportFrame
	if self._MouseInViewport == false then return nil end -- skips the mouse to ray calculation outside the input area

	local worldModel = self._WorldModel
	local cam = viewport.CurrentCamera :: Camera -- CurrentCamera provides FieldOfView, position, and rotation

	-- convert the mouse position into a world space ray through the ViewportFrame
	local mousePosition = UserInputService:GetMouseLocation() - GuiService:GetGuiInset() - viewport.AbsolutePosition -- converts screen position into ViewportFrame pixels
	-- ViewportFrame Y increases downward, multiplying by -1 converts it to camera space
	local relativePosition = ((mousePosition - (viewport.AbsoluteSize / 2)) * Vector2.new(1, -1))
		/ (viewport.AbsoluteSize / 2) -- changes the pointer to a -1 through 1 range on each viewport axis
	-- FieldOfView gives the vertical extent; the aspect ratio supplies the horizontal extent
	local projectedY = math.tan(math.rad(cam.FieldOfView) / 2) * DEF_RaycastDistance -- vertical half size at the ray distance
	local projectedX = projectedY * (viewport.AbsoluteSize.X / viewport.AbsoluteSize.Y) -- horizontal half size from the aspect ratio
	local projectedPosition = Vector2.new(projectedX, projectedY) * relativePosition -- scales the -1 to 1 pointer position to the Camera view size
	local worldPosition = (
		cam.CFrame * CFrame.new(projectedPosition.X, projectedPosition.Y, -DEF_RaycastDistance)
	).Position -- changes the Camera local point into an X, Y, and Z position inside WorldModel

	return worldModel:Raycast(
		cam.CFrame.Position, -- starts the ray at the viewport Camera
		(worldPosition - cam.CFrame.Position).Unit * DEF_RaycastDistance, -- points through the projected pixel for DEF_RaycastDistance studs
		self._RaycastParams -- only allows Canvas and Parts under it to be hit
	)
end

-- moves the erase volume and visible marker to one Canvas ray position
-- @param pos: RaycastResult position whose XZ coordinates follow the pointer
function instanced._PivotCylinderModelToPosition(self: DrawCanvas, pos: Vector3)
	-- the Model stays above the highest layer while the cylinder Hitbox reaches every layer below it
	self._CylinderHitbox:PivotTo(
		CFrame.new(
			pos.X,
			(self._MaxLayers - 1) * DEF_LayerStudHeight + self._NewLayerCFrame.Y + 0.001, -- adds the maximum layer gaps to the first layer Y and 0.001 stud clearance
			pos.Z
		)
	)
end

-- reserves the next Y offset for a different color in the selected layer
function instanced._IncrementHeight(self: DrawCanvas)
	self._CurrentColorUsedOnCurrentHeightIncrement = false
	-- the 0.001 stud gap stops overlapping colors from flickering at the same Y position
	self._CurrentLayer.HeightIncrement += DEF_HeightIncrement
end

-- changes the Color3 and transparency used by future point and line Parts
-- @param newColor: Color3Alpha selected by the drawing UI
function instanced.SetColor(self: DrawCanvas, newColor: Color3Alpha)
	if color3AlphaIsEqual(self._Color, newColor) then return end -- the custom helper compares both color and transparency

	-- only a used color offset needs a new Y position before the color changes
	if self._CurrentColorUsedOnCurrentHeightIncrement then
		self:_IncrementHeight()
	end

	self._Color = newColor
	self.ColorChanged:Fire(newColor) -- passes the new color to every connected listener
end

-- stores the unscaled UI size for one edit mode and updates the brush marker
-- @param editMode: chooses the Draw or Erase size field
-- @param size: UI value divided by DEF_SizeDivisor when used as studs
function instanced.SetSizeOf(self: DrawCanvas, editMode: EditMode, size: number)
	if editMode == 'Draw' then
		self._DrawSize = size
	else
		self._EraseSize = size
	end
	-- store the mode value first so the marker reads its new diameter
	self:_ResizeCylinderHitbox()
end

-- inserts a blank layer Model into the drawing order
-- @param newIndex: optional array position, or one past the final layer when nil
-- @return: the new DrawLayer, or nil when _MaxLayers is reached
function instanced.AddLayer(self: DrawCanvas, newIndex: number?): DrawLayer?
	local layers = self._Layers
	-- reaching _MaxLayers leaves the layer table unchanged and returns nil
	if #layers >= self._MaxLayers then return nil end
	local index = newIndex or self:NextLastLayerIndex() -- defaults to an append position

	local newLayerModel = Instance.new("Model")
	newLayerModel.Parent = self._Canvas -- makes the layer visible and lets raycast or erase find its Parts

	local newDrawLayer: DrawLayer = {
		indexDisplay = self:MinimumExcludedDisplayIndex(), -- reuses the first positive UI label missing from _Layers
		DrawingPartHolder = newLayerModel,
		HeightIncrement = 0 -- the first color begins at the layer Model pivot
	}

	-- insert before PivotTo because the new Model Y comes from its array index
	table.insert(layers, index, newDrawLayer) -- changes array order before calculating the Model height
	self:_PivotLayerDrawingPartHolderToLayerHeight(index) -- places the Model at the Y offset for its new index

	if not self._CurrentLayer then -- occurs only while newUninit creates the first layer
		self:SetCurrentLayer(newDrawLayer)
	end
	return newDrawLayer
end

-- returns the array index that appends after every current layer
-- @return: one more than the _Layers length
function instanced.NextLastLayerIndex(self: DrawCanvas): number
	return #self._Layers + 1
end

-- finds a layer record by identity in the ordered _Layers array
-- @param layer: DrawLayer record to locate
-- @return: current array index, or nil when the layer is absent
function instanced.IndexOfLayer(self: DrawCanvas, layer: DrawLayer): number?
	return table.find(self._Layers, layer) -- searches the array and returns its index or nil
end

-- selects which layer receives drawing, erasing, and color height changes
-- @param layer: existing DrawLayer selected by the layer UI
function instanced.SetCurrentLayer(self: DrawCanvas, layer: DrawLayer)
	if self._CurrentLayer == layer then return end -- avoids another height increment and duplicate signal

	self._CurrentLayer = layer

	-- reserve a new Y offset when this layer last used another color
	if self._Color ~= self._CurrentLayer.lastColorUsed then
		self._CurrentLayer.lastColorUsed = self._Color -- remembers the Color3Alpha table selected on entry
		self._CurrentColorUsedOnCurrentHeightIncrement = false
		self:_IncrementHeight() -- separates this color from Parts already drawn in the layer
	end
	self._currentLayerChanged:Fire(self._CurrentLayer) -- passes the selected layer to every connected listener
end

-- moves a layer one array position and updates the two affected Model heights
-- @param layer: DrawLayer being moved
-- @param direction: left moves toward index 1 and right moves toward the array end
-- @return: true when a neighboring layer exists, otherwise false
-- @error: when layer is absent from _Layers
function instanced.IncrementLayerIndex(self: DrawCanvas, layer: DrawLayer, direction: 'left' | 'right'): boolean
	local layers = self._Layers
	local indexLayer = table.find(layers, layer)
	if not indexLayer then
		error('Layer not found', 2) -- 2 reports the error from the line that called this method
	end

	local indexLayer2 = TableUtil.nextExistingIndex(direction, layers, indexLayer, nil, 1, #self._Layers) -- searches one bounded neighbor and returns nil instead of wrapping
	if not indexLayer2 then return false end -- the layer is already at the requested edge

	-- a one step swap changes only these two layer Y positions
	TableUtil.swap(layers, indexLayer, indexLayer2) -- exchanges the two DrawLayer records in place
	self:_PivotLayerDrawingPartHolderToLayerHeight(indexLayer)
	self:_PivotLayerDrawingPartHolderToLayerHeight(indexLayer2)

	return true
end

-- moves a layer to another array position and recalculates shifted Model heights
-- @param layer: DrawLayer being moved
-- @param newIndex: requested insertion position in _Layers
-- @error: when layer is absent from _Layers
function instanced.RepositionLayer(self: DrawCanvas, layer: DrawLayer, newIndex: number)
	local layers = self._Layers
	local layerIndex = table.find(self._Layers, layer)
	if not layerIndex then
		error('Layer not found', 2) -- 2 reports the error from the line that called this method
	end

	TableUtil.reposition(layers, layerIndex, newIndex) -- removes the record and adjusts insertion when moving right

	-- every index from the earlier position onward may now hold a different layer
	self:_PivotLayerDrawingPartHolderToLayerHeightAfter(math.min(newIndex, layerIndex))
end

-- removes a layer record and destroys its Model while keeping history entries safe to skip
-- @param layer: DrawLayer requested by the layer UI
-- @return: false when the layer is absent or is the only remaining layer
function instanced.DeleteLayer(self: DrawCanvas, layer: DrawLayer): boolean
	local layers = self._Layers

	-- one layer remains because _CurrentLayer is not optional after construction
	if #layers <= 1 then return false end

	local indexLayer = table.find(layers, layer)
	if not indexLayer then return false end

	local removedLayer = table.remove(layers, indexLayer) :: DrawLayer -- returns the same record referenced by history
	-- deleted layers stay in history, destroyed makes undo skip them
	removedLayer.destroyed = true -- DoRevertAction discards entries whose layer has this marker
	removedLayer.DrawingPartHolder:Destroy() -- destroys every stroke Part parented to the deleted layer

	if self._CurrentLayer == removedLayer then -- a deleted selection must move to a remaining layer
		self:SetCurrentLayer(layers[1]) -- preserves the nonoptional current layer contract
	end

	-- removing an array entry shifts every later layer index and Y position
	self:_PivotLayerDrawingPartHolderToLayerHeightAfter(indexLayer)

	return true
end

-- shows or hides a complete layer by changing only its Model parent
-- @param layer: DrawLayer whose DrawingPartHolder changes parent
-- @param newVisibility: true sets Parent to Canvas and false sets Parent to nil
function instanced.SetLayerVisibility(self: DrawCanvas, layer: DrawLayer, newVisibility: boolean)
	-- Parent nil hides the layer without destroying its Model or Parts
	-- with Parent nil, Raycast and GetPartsInPart cannot return this layer's Parts
	layer.DrawingPartHolder.Parent = if newVisibility then self._Canvas else nil
end

-- positions one layer Model from its current index in _Layers
-- @param indexLayer: array index whose layer Model needs a new pivot
function instanced._PivotLayerDrawingPartHolderToLayerHeight(self: DrawCanvas, indexLayer: number)
	-- layer 1 has the highest Y offset; PivotTo keeps child offsets together
	self._Layers[indexLayer].DrawingPartHolder:PivotTo(
		self._NewLayerCFrame
			+ Vector3.new(0, (self._MaxLayers - indexLayer) * DEF_LayerStudHeight, 0) -- converts array order into a fixed Y gap
	)
end

-- recalculates Model heights from the first array index changed by an insert, move, or delete
-- @param indexLayer: first _Layers index that may now contain another layer
function instanced._PivotLayerDrawingPartHolderToLayerHeightAfter(self: DrawCanvas, indexLayer: number)
	-- Layers before indexLayer keep the same array index and Y position
	for i = indexLayer, #self._Layers do -- i is each array index from indexLayer through the final layer
		self:_PivotLayerDrawingPartHolderToLayerHeight(i)
	end
end

-- finds the smallest positive layer label that the current DrawLayer records do not use
-- @return: reusable indexDisplay value for a new layer
function instanced.MinimumExcludedDisplayIndex(self: DrawCanvas): number
	-- TableUtil.Map extracts UI labels and mex returns the first missing positive integer
	return TableUtil.mex(TableUtil.Map(self._Layers, function(layer)
		return layer.indexDisplay -- the label stays stable when the layer moves in _Layers
	end))
end

-- tweens the erase volume and visible marker to the same diameter
-- @param diameter: explicit stud diameter, 0 to hide, or nil to use the selected mode size
function instanced._ResizeCylinderHitbox(self: DrawCanvas, diameter: number?)
	-- diameter 0 hides the marker; nil uses the current draw or erase size
	local size =
		if diameter then diameter -- an explicit value is already in studs
		elseif self._editMode == 'Draw' then self:ScaledSizeOf('Draw') -- converts the UI draw size
		else self:ScaledSizeOf('Erase') -- converts the UI erase size

	-- Hitbox and HighlightPart tween together so the marker matches the active brush diameter
	for _, part in ipairs({self._CylinderHitbox.Hitbox, self._CylinderHitbox.HighlightPart}) do -- _ ignores the array index and part is each brush Part
		TweenService:Create(
			part,
			TweenInfo.new(0.15, Enum.EasingStyle.Cubic, Enum.EasingDirection.Out), -- gives size changes a short eased transition
			{Size = Vector3.new(part.Size.X, size, size)} -- preserves cylinder thickness while changing its circular diameter
		):Play() -- starts the Tween returned by TweenService:Create
	end
end

-- selects whether held input creates stroke Parts or checks Parts touching the erase Hitbox
-- @param editMode: Draw or Erase
function instanced.SetEditMode(self: DrawCanvas, editMode: EditMode)
	self._editMode = editMode
	-- skip resizing outside the ViewportFrame; MouseEnter applies the selected mode size
	if self._MouseInViewport then
		self:_ResizeCylinderHitbox()
	end
	self.editModeChanged:Fire(editMode) -- passes the new mode to every connected listener
end

-- converts a UI brush value into the stud diameter used by Parts and the erase Hitbox
-- @param editMode: chooses _DrawSize or _EraseSize
-- @return: selected size divided by the shared scale divisor
function instanced.ScaledSizeOf(self: DrawCanvas, editMode: EditMode): number
	return (if editMode == 'Draw' then self._DrawSize else self._EraseSize) / DEF_SizeDivisor
end

-- applies the latest undo or redo by parenting saved Parts to their layer Model or setting Parent to nil
-- @param revertAction: chooses which history table supplies the entry
function instanced.DoRevertAction(self: DrawCanvas, revertAction: RevertAction)
	-- undo and redo share this path by swapping the source and destination tables
	local revertStack = if revertAction == 'Undo' then self._undoStack else self._redoStack -- source table handled from its final entry
	local revertStackOpposite = if revertAction == 'Undo' then self._redoStack else self._undoStack -- receives the entry for the inverse action

	-- destroyed layer Models cannot receive Parts, and empty edits have nothing to restore
	while
		revertStack[#revertStack]
		and (revertStack[#revertStack].layer.destroyed or #revertStack[#revertStack].parts == 0)
	do
		table.remove(revertStack, #revertStack) -- discards an entry that cannot change any current Part
	end

	local revertValue: RevertStackValue? = table.remove(revertStack, #revertStack) -- removes the newest valid action
	if not revertValue then return end -- the requested history direction has no usable entry

	table.insert(revertStackOpposite, revertValue) -- makes the same action available in the opposite direction

	-- undo erase and redo draw put Parts back in their layer Model, the opposite actions set Parent to nil
	if
		(revertAction == 'Undo' and revertValue.action == 'Erase')
		or (revertAction == 'Redo' and revertValue.action == 'Draw')
	then
		local layer = revertValue.layer -- history restores Parts to the layer changed by the original hold
		for _, part in revertValue.parts do -- _ ignores the array index and part is each saved Part to restore
			-- clear the saved Y before adding the selected layer and color offsets again
			self:_AddPartToCanvas(part, Vector3.new(part.Position.X, 0, part.Position.Z), layer)
		end
	else
		for _, part in revertValue.parts do -- _ ignores the array index and part is each saved Part to remove
			self:_DestroyPart(part) -- nil undoValue avoids creating history while replaying history
		end
	end
end

-- disconnects listeners, destroys Signals, and removes the held input function
-- Destroy leaves the table without Signals, connections, or instance methods
function instanced.Destroy(self: DrawCanvas)
	self._Janitor:Destroy() -- cleans every Signal and RBXScriptConnection registered through Janitor
	-- Janitor does not store the render function that TaskUtil registered by name
	self:_HandleInputReleaseOnCanvas() -- removes the render function and clears the current samples
	-- a nil metatable stops this table from finding methods stored in instanced
	setmetatable(self :: any, nil)
end

-- infer the exported object type from every field assigned by newUninit
export type DrawCanvas = typeof(static.newUninit(...))

return static -- gives require() the module's table
