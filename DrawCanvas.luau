--Roblox: Zazarya, Discord: zazaryaa
--!strict
local ReplicatedStorage = game:GetService("ReplicatedStorage")
local TweenService = game:GetService("TweenService")
local GuiService = game:GetService("GuiService")
local UserInputService = game:GetService("UserInputService")
local RunService = game:GetService("RunService")

local libs = ReplicatedStorage.Modules.Shared.Libs

local UINotification = require(ReplicatedStorage.Modules.Client.LibsClient.UIStackDynamic.UINotification)
local UserInput = require(ReplicatedStorage.Modules.Client.LibsClient.UserInput)
local TableUtil = require(ReplicatedStorage.Modules.Shared.Libs.TableUtil)
local TaskUtil = require(ReplicatedStorage.Modules.Shared.Libs.TaskUtil)
local Color = require(ReplicatedStorage.Modules.Shared.Libs.Color)
local Signal = require(libs.Signal)
local Janitor = require(libs.Janitor)

export type EditMode = "Draw" | "Erase"
export type RevertAction = 'Undo' | 'Redo'
export type Color3Alpha = Color.Color3Alpha
export type SyncLayerPartsArgs = {transparentCanvas: boolean?}

-- indexDisplay is the tag for the UI label so that the array order determines the layer's Y position
export type DrawLayer = {
	indexDisplay: number,
	DrawingPartHolder: Model,
	HeightIncrement: number,
	lastColorUsed: Color3Alpha?,
	destroyed: boolean?
}

-- undo and redo keeps these parts and move them in or out of the layer Model
export type RevertStackValue = {action: EditMode, layer: DrawLayer, parts: {Part}}

local color3AlphaIsEqual = Color.color3AlphaIsEqual

local DEF_Color: Color3Alpha = {color = Color3.new(0, 0, 0), a = 0}
local DEF_DrawSize = 15
local DEF_EraseSize = 80
-- brush sizes are divided before Part diameters are set
local DEF_SizeDivisor = 8
local DEF_HeightIncrement = 0.001

local DEF_PartHeightSize = DEF_HeightIncrement
-- this distance is shared by the camera projection and Worldmodel ray
local DEF_RaycastDistance = 250
local DEF_RenderPriority = Enum.RenderPriority.Input.Value
local DEF_BindRenderName = "DrawCanvas_Action"
local fieldOfViewDefault = 70
local nextBindRenderId = 0

-- adjacent layer Models are separated by 200 unique color offsets on the Y axis so that the "2d look" of the drawing isn't ruined by drawing parts with a large y-position while the player is able to use a sufficient amount of unique colors per layer
local DEF_LayerStudHeight = 200 * DEF_HeightIncrement
local DEF_MaxLayers = 5

-- 2d positionings of drawing parts use XZ; layers and color offsets determine Y position of drawing parts
local DEF_CanvasWidth = 152.381
local DEF_CanvasHeight = 128
local DEF_CanvasDepth = 0.001
local DEF_CanvasColor = Color3.new(1, 1, 1)
local DEF_CanvasPos = Vector3.new(0, 0, 0)
local DEF_WorldModelName = "WorldModel"
local DEF_CanvasName = "Canvas"
-- the camera looks down on XZ which makes Canvas X and Z become the viewport axes
local DEF_CurrentCameraPos = CFrame.new(0, 91, 0)
local DEF_CurrentCameraAngle = CFrame.Angles(math.rad(-90), 0, 0)

local DEF_DrawPointRotation = CFrame.Angles(0, 0, math.rad(90))

-- Anchored keeps draws fixed; castShadow stops one Part casting a shadow onto another
local function _addDefaultPropertiesToInstanceDrawPart(part: Part)
	part.TopSurface = Enum.SurfaceType.Smooth
	part.Material = Enum.Material.SmoothPlastic
	part.CastShadow = false
	part.Anchored = true
end

local static = {}
local instanced = {}
instanced.__index = instanced


static.MaxLayers = DEF_MaxLayers
static.maxDrawingSize = 30000

-- changes max layers for new DrawCanvas objects only
function static.SetNewMaxLayers(newMax: number)
	static.MaxLayers = newMax
end

function static.CreateWorldModelAndBlankCanvasAndCameraInSetViewportFrame(viewportFrame: ViewportFrame)
	-- black LightColor removes directional shading while Ambient lights every Part
	viewportFrame.Ambient = Color3.new(1, 1, 1)
	viewportFrame.LightColor = Color3.new(0, 0, 0)
	viewportFrame.LightDirection = Vector3.new(0, -1, 0)
	local nCam = Instance.new("Camera")
	nCam.FieldOfView = fieldOfViewDefault
	nCam.CFrame = DEF_CurrentCameraPos * DEF_CurrentCameraAngle
	viewportFrame.CurrentCamera = nCam

	-- WorldModel keeps viewport raycasts and draw Parts separate from Workspace
	local worldModel = Instance.new("WorldModel")
	worldModel.Name = DEF_WorldModelName
	-- layer Models stay under Canvas because both Include filters use its descendants
	local nCanvas = Instance.new("Part")
	nCanvas.Anchored = true
	nCanvas.TopSurface = Enum.SurfaceType.Smooth
	nCanvas.Color = DEF_CanvasColor
	nCanvas.Position = DEF_CanvasPos
	-- Canvas Y thickness stays below the first layer and its color offsets
	nCanvas.Size = Vector3.new(DEF_CanvasWidth, DEF_CanvasDepth, DEF_CanvasHeight)
	nCanvas.Name = DEF_CanvasName

	nCam.Parent = viewportFrame
	nCanvas.Parent = worldModel
	worldModel.Parent = viewportFrame
end

function static.layerIsVisible(layer: DrawLayer): boolean
	-- visibility uses the Model parent; SetLayerVisibility preserves each Part's transparency
	return layer.DrawingPartHolder.Parent ~= nil
end

function static.syncLayerPartsToViewport(viewport: ViewportFrame, layer: DrawLayer, args: SyncLayerPartsArgs?)
	local args: SyncLayerPartsArgs = args or {}
	-- the real layer stays in its drawing viewport while this viewport receives cloned Parts
	static.CreateWorldModelAndBlankCanvasAndCameraInSetViewportFrame(viewport)

	local worldModel = viewport:WaitForChild(DEF_WorldModelName) :: WorldModel
	local canvas = worldModel:WaitForChild(DEF_CanvasName) :: Part

	if args.transparentCanvas then
		-- transparentCanvas hides the white Canvas while preserving each cloned Part's transparency
		canvas.Transparency = 1
	end

	-- real Part keys identify the exact preview clone removed by ChildRemoved
	local partRealToPartViewport: {[Instance]: Instance} = {}

	local function onChildAdded(partReal: Instance)
		local partViewport = partReal:Clone()
		partRealToPartViewport[partReal] = partViewport
		partViewport.Parent = canvas
	end

	local childRemovedConnection = layer.DrawingPartHolder.ChildRemoved:Connect(function(partReal: Instance)
		local partViewport = partRealToPartViewport[partReal]
		if partViewport then
			partRealToPartViewport[partReal] = nil
			-- ChildRemoved destroys preview clones because undo history belongs to the real layer
			partViewport:Destroy()
		end
	end)
	local childAddedConnection = layer.DrawingPartHolder.ChildAdded:Connect(onChildAdded)

	-- destroying the preview disconnects both layer listeners and releases the clone table
	viewport.Destroying:Once(function()
		childRemovedConnection:Disconnect()
		childAddedConnection:Disconnect()
		table.clear(partRealToPartViewport)
	end)

	-- connect ChildAdded before GetChildren or a Part added between them can be missed
	for _, child in ipairs(layer.DrawingPartHolder:GetChildren()) do
		onChildAdded(child)
	end
end

-- new connects input immediately; newUninit returns before Initialize connects listeners
function static.new(viewportFrame: ViewportFrame): DrawCanvas
	return static.newUninit(viewportFrame):Initialize()
end

function static.newUninit(viewportFrame: ViewportFrame)
	local self = {}
	self._ViewportFrame = viewportFrame
	static.CreateWorldModelAndBlankCanvasAndCameraInSetViewportFrame(viewportFrame)

	self._WorldModel = self._ViewportFrame:WaitForChild(DEF_WorldModelName) :: WorldModel
	self._Canvas = self._WorldModel:WaitForChild(DEF_CanvasName) :: Part

	-- the ModuleScript child supplies Hitbox for overlap and HighlightPart for the brush marker
	local cylinderHitboxModel = script.CylinderHitboxModel:Clone()
	cylinderHitboxModel.Parent = self._WorldModel
	self._CylinderHitbox = cylinderHitboxModel

	-- overlap includes Canvas descendants, so hidden layer Models are ignored after unparenting
	local cylinderOverlapParams = OverlapParams.new()
	cylinderOverlapParams.IncludeInstances = {self._Canvas} :: {Instance}
	self._CylinderOverlapParams = cylinderOverlapParams

	-- only Canvas descendants can block the ray, not the brush hitbox
	local raycastParams = RaycastParams.new()
	raycastParams.FilterDescendantsInstances = {self._Canvas}
	raycastParams.FilterType = Enum.RaycastFilterType.Include
	self._RaycastParams = raycastParams

	-- each Part stores its neighbors both ways so erase can remove points with no lines left
	self._PartConnections = {} :: {[Part]: {Part}}

	-- Janitor contains the Signals and every input or viewport connection
	self._Janitor = Janitor.new()

	self._Enabled = false
	self._editMode = 'Draw' :: EditMode
	self.editModeChanged = self._Janitor:Add(Signal.new()) :: Signal.Signal<EditMode>
	self.ColorChanged = self._Janitor:Add(Signal.new()) :: Signal.Signal<Color3Alpha>

	self._MouseInViewport = false
	self._holdingOnViewport = false
	-- BindToRenderStep names are global
	nextBindRenderId += 1
	self._BindRenderName = DEF_BindRenderName..nextBindRenderId

	self._DrawSize = DEF_DrawSize
	self._EraseSize = DEF_EraseSize
	self._Color = DEF_Color
	-- a color change advances HeightIncrement only after a Part uses the current offset
	self._CurrentColorUsedOnCurrentHeightIncrement = false
	self._newColorUsedOnHeight = self._Janitor:Add(Signal.new()) :: Signal.Signal<Color3Alpha>
	-- hidden layers still count because their Parts remain parented to a layer Model
	self._totalDrawParts = 0

	-- last point joins the next line, while last position keeps one undo entry active
	self._CurrentLastPoint = nil :: Part?
	self._CurrentLastPosition = nil :: Vector3?

	-- layer Models start above the Canvas surface so draws are not placed inside the Canvas
	self._NewLayerCFrame = self._Canvas.CFrame + Vector3.new(0, self._Canvas.Size.Y / 2 + 0.001, 0)

	self._undoStack = {} :: {RevertStackValue}
	self._redoStack = {} :: {RevertStackValue}

	-- AddLayer is an instance method, the metatable must be set first
	setmetatable(self, instanced)

	self._MaxLayers = static.MaxLayers
	self._Layers = table.create(self._MaxLayers) :: {DrawLayer}
	self._currentLayerChanged = self._Janitor:Add(Signal.new()) :: Signal.Signal<DrawLayer>
	-- AddLayer assigns _CurrentLayer before this object is returned
	self._CurrentLayer = (nil :: any) :: DrawLayer
	(self :: any):AddLayer()

	return self
end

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
		self:_ResizeCylinderHitbox(0)
	end

	self._Janitor:Add(self._ViewportFrame.MouseEnter:Connect(onMouseEnter))
	self._Janitor:Add(self._ViewportFrame.MouseLeave:Connect(onMouseLeave))

	-- this RenderStepped connection moves only the marker; the held TaskUtil binding edits Parts
	self._Janitor:Add(RunService.RenderStepped:Connect(function()
		if not self._MouseInViewport or self._holdingOnViewport then
			return
		end

		local ray = self:_RaycastInViewport()
		if not ray then return end

		self:_PivotCylinderModelToPosition(ray.Position)
	end))

	-- MouseEnter can fire before these connections, read the pointer once
	if UserInput.guiObjectIsAtMouse(self._ViewportFrame, {screenInsets = Enum.ScreenInsets.CoreUISafeInsets}) then
		onMouseEnter()
	else
		onMouseLeave()
	end

	-- UserInputService still receives mouse release outside the ViewportFrame
	self._Janitor:Add(UserInputService.InputBegan:Connect(function(input: InputObject)
		if not UserInput.IsValidMouse1Input(input) then return end

		self:_HandleInputHoldOnCanvas()
	end))

	self._Janitor:Add(UserInputService.InputEnded:Connect(function(input: InputObject)
		if not UserInput.IsValidMouse1Input(input) then return end

		self:_HandleInputReleaseOnCanvas()
	end))

	self._Janitor:Add(self._ViewportFrame.Destroying:Once(function()
		self:Destroy()
	end))

	self:EnableEditing()

	return self
end

function instanced.EnableEditing(self: DrawCanvas): DrawCanvas
	self._Enabled = true
	return self
end

function instanced.DisableEditing(self: DrawCanvas)
	self._Enabled = false
end

function instanced.SetEnabled(self: DrawCanvas, enabled: boolean)
	self._Enabled = enabled
end

function instanced._HandleInputHoldOnCanvas(self: DrawCanvas)
	-- _holdingOnViewport keeps one render binding per mouse hold
	if self._Enabled == false or self._holdingOnViewport or not self._MouseInViewport then
		return
	end

	-- cap Part creation at 150 samples per second. this optimizes loading performance for other clients in the real drawing game because it mitigates unnecessary parts created by players with higher fps and higher refresh rates
	TaskUtil.runEveryHertzBindToRenderStep(self._BindRenderName, DEF_RenderPriority, 150, function()
		local ray = self:_RaycastInViewport()
		if ray == nil then
			-- a missed ray ends the draw segment instead of joining across empty Canvas space
			self._CurrentLastPosition = nil
			return
		end
		-- repeated positions would add another point and a zero length line
		if ray.Position == self._CurrentLastPosition then return end

		-- a new edit removes redo entries from the previous history branch
		if #self._redoStack > 0 then
			table.clear(self._redoStack)
		end

		self:_PivotCylinderModelToPosition(ray.Position)
		if self._editMode == 'Draw' then
			self:_Draw(ray, self._CurrentLayer)
		else
			self:_Erase(ray)
		end
	end)
	self._holdingOnViewport = true
end

function instanced._HandleInputReleaseOnCanvas(self: DrawCanvas)
	self._holdingOnViewport = false
	RunService:UnbindFromRenderStep(self._BindRenderName)
	-- clearing both samples keeps the next hold from joining this draw
	self._CurrentLastPoint = nil
	self._CurrentLastPosition = nil
end

-- one mouse hold is one undo entry
function instanced._GetUndoStackValueForAction(self: DrawCanvas, layer: DrawLayer, action: EditMode): RevertStackValue
	table.clear(self._redoStack)
	local val = self._undoStack[#self._undoStack]
	-- _CurrentLastPosition stays set during a hold, allowing matching samples to reuse this entry
	if self._CurrentLastPosition and val and val.action == action then
		return val
	end

	-- undo uses the layer saved with the edit, not the selected layer
	local valNew = {action = action, layer = layer, parts = {}}
	table.insert(self._undoStack, valNew)
	return valNew
end

function instanced._AddPartConnections(self: DrawCanvas, part0: Part, part1: Part)
	local part0ConnTab = self._PartConnections[part0]
	local part1ConnTab = self._PartConnections[part1]

	-- existing arrays append because a line has two points and a shared point can have two lines
	if part0ConnTab == nil then
		self._PartConnections[part0] = {part1}
	else
		table.insert(part0ConnTab, part1)
	end
	if part1ConnTab == nil then
		self._PartConnections[part1] = {part0}
	else
		table.insert(part1ConnTab, part0)
	end
end

function instanced._Draw(self: DrawCanvas, ray: RaycastResult, layer: DrawLayer)
	local currentLastPoint = self._CurrentLastPoint
	-- the first sample adds one point; connected samples add a line and endpoint
	local partsToAdd = if currentLastPoint then 2 else 1
	-- count both connected Parts before creation or the drawing limit can be exceeded by one
	if self._totalDrawParts + partsToAdd > static.maxDrawingSize then
		UINotification.notifications.error:New('Drawing reached maximum allowed size, please erase to draw more!')
		return
	end

	local rayPos = ray.Position
	local line: Part
	local undoStackValue = self:_GetUndoStackValueForAction(self._CurrentLayer, 'Draw')

	if currentLastPoint ~= nil then
		line = self:_DrawLine(layer, currentLastPoint.Position, rayPos)
		table.insert(undoStackValue.parts, line)
		self:_AddPartConnections(line, currentLastPoint)
	end

	local newPoint = self:_DrawPoint(layer, rayPos)
	table.insert(undoStackValue.parts, newPoint)
	if line ~= nil then
		self:_AddPartConnections(line, newPoint)
	end

	if not self._CurrentColorUsedOnCurrentHeightIncrement then
		self._CurrentColorUsedOnCurrentHeightIncrement = true
		self._newColorUsedOnHeight:Fire(self._Color)
	end

	self._CurrentLayer.lastColorUsed = self._Color
	self._CurrentLastPoint = newPoint
	self._CurrentLastPosition = rayPos
end

function instanced._Erase(self: DrawCanvas, ray: RaycastResult)
	-- drawing after erase starts a new draw
	self._CurrentLastPoint = nil

	local undoStackValue = self:_GetUndoStackValueForAction(self._CurrentLayer, 'Erase')

	-- overlap sees every visible layer, Parent keeps erase on the selected layer
	for _, part in ipairs(self._WorldModel:GetPartsInPart(self._CylinderHitbox.Hitbox, self._CylinderOverlapParams)) do
		-- Parent rejects the Canvas and Parts from every layer except _CurrentLayer
		if part:IsA('BasePart') and part.Parent == self._CurrentLayer.DrawingPartHolder then
			self:_DestroyPartAndConnectedPartsOfPart(part :: Part, undoStackValue)
		end
	end

	self._CurrentLastPosition = ray.Position
end

function instanced._DestroyPart(self: DrawCanvas, part: Part, undoValue: RevertStackValue?)
	-- history playback omits undoValue so replaying an entry does not record another entry
	if undoValue then
		table.insert(undoValue.parts, part)
	end
	part.Parent = nil
	-- erased Parts stop counting until undo reparents them
	self._totalDrawParts -= 1
end

function instanced._DestroyPartAndConnectedPartsOfPart(self: DrawCanvas, part: Part, undoValue: RevertStackValue)
	self:_DestroyPart(part, undoValue)
	local connectedParts = self._PartConnections[part]
	if connectedParts then
		for _, connPart in connectedParts do
			local connectedParts2 = self._PartConnections[connPart]
			if connectedParts2 then
				-- remove the erased Part before checking the neighbor's connection count
				local indexConnPart = table.find(connectedParts2, part)
				if indexConnPart then
					table.remove(connectedParts2, indexConnPart)
				end
				if #connectedParts2 == 0 and connPart.Parent then
					-- a point with no remaining line is erased in the same undo entry
					self:_DestroyPart(connPart, undoValue)
				end
			end
		end
	end
end

function instanced._DrawPoint(self: DrawCanvas, layer: DrawLayer, position: Vector3): Part
	local scaledBrushSize = self:ScaledSizeOf('Draw')
	local color = self._Color

	local nPoint = Instance.new("Part")
	_addDefaultPropertiesToInstanceDrawPart(nPoint)
	nPoint.Shape = Enum.PartType.Cylinder
	nPoint.Size = Vector3.new(DEF_PartHeightSize, scaledBrushSize, scaledBrushSize)
	nPoint.Color = color.color
	nPoint.Transparency = color.a
	-- Cylinder thickness starts on local X; rotate it onto world Y
	nPoint.CFrame = DEF_DrawPointRotation
	-- discard the ray Y because _AddPartToCanvas applies the layer and color offsets
	self:_AddPartToCanvas(nPoint, Vector3.new(position.X, 0, position.Z), layer)
	return nPoint
end

function instanced._DrawLine(self: DrawCanvas, layer: DrawLayer, position0: Vector3, position1: Vector3): Part
	local color = self._Color

	-- angle and length place one rectangular Part between consecutive XZ samples
	local angle = math.atan2(position1.X - position0.X, position1.Z - position0.Z)
	local length = math.sqrt((position0.X - position1.X) ^ 2 + (position0.Z - position1.Z) ^ 2)

	-- the midpoint keeps both samples equally far from the rectangular Part ends
	local newPosition = Vector3.new(
		(position0.X + position1.X) / 2,
		0,
		(position0.Z + position1.Z) / 2
	)

	local nRect = Instance.new("Part")
	_addDefaultPropertiesToInstanceDrawPart(nRect)
	-- local Z spans the samples while local X keeps the brush width
	nRect.Size = Vector3.new(self:ScaledSizeOf('Draw'), DEF_PartHeightSize, length)
	nRect.Color = color.color
	nRect.Transparency = color.a
	-- rotating around Y aligns the line in XZ without changing its layer height
	nRect.CFrame = CFrame.Angles(0, angle, 0)
	self:_AddPartToCanvas(nRect, newPosition, layer)
	return nRect
end

function instanced._AddedPositionOfDrawPartFromLayer(self: DrawCanvas, layer: DrawLayer): Vector3
	-- layer Y comes from the Model, the color offset comes from HeightIncrement
	return layer.DrawingPartHolder:GetPivot().Position + Vector3.new(0, layer.HeightIncrement, 0)
end

function instanced._AddedPositionOfDrawPartFromCurrentLayer(self: DrawCanvas): Vector3
	return self:_AddedPositionOfDrawPartFromLayer(self._CurrentLayer)
end

function instanced._AddPartToCanvas(self: DrawCanvas, part: Part, positionNoY: Vector3, layer: DrawLayer)
	part.Position = positionNoY + self:_AddedPositionOfDrawPartFromCurrentLayer()
	-- parenting once lets layer visibility and PivotTo affect every draw Part together
	part.Parent = layer.DrawingPartHolder
	self._totalDrawParts += 1
end

function instanced._RaycastInViewport(self: DrawCanvas): RaycastResult?
	local viewport = self._ViewportFrame
	if self._MouseInViewport == false then return nil end

	local worldModel = self._WorldModel
	local cam = viewport.CurrentCamera :: Camera

	-- convert the mouse position into a world space ray through the ViewportFrame
	local mousePosition = UserInputService:GetMouseLocation() - GuiService:GetGuiInset() - viewport.AbsolutePosition
	-- ViewportFrame Y increases downward, multiplying by -1 converts it to camera space
	local relativePosition = ((mousePosition - (viewport.AbsoluteSize / 2)) * Vector2.new(1, -1))
		/ (viewport.AbsoluteSize / 2)
	-- FieldOfView gives the vertical extent; the aspect ratio supplies the horizontal extent
	local projectedY = math.tan(math.rad(cam.FieldOfView) / 2) * DEF_RaycastDistance
	local projectedX = projectedY * (viewport.AbsoluteSize.X / viewport.AbsoluteSize.Y)
	local projectedPosition = Vector2.new(projectedX, projectedY) * relativePosition
	local worldPosition = (
		cam.CFrame * CFrame.new(projectedPosition.X, projectedPosition.Y, -DEF_RaycastDistance)
	).Position

	return worldModel:Raycast(
		cam.CFrame.Position,
		(worldPosition - cam.CFrame.Position).Unit * DEF_RaycastDistance,
		self._RaycastParams
	)
end

function instanced._PivotCylinderModelToPosition(self: DrawCanvas, pos: Vector3)
	-- place the Model above the highest layer; Hitbox height reaches the layers below
	self._CylinderHitbox:PivotTo(
		CFrame.new(
			pos.X,
			(self._MaxLayers - 1) * DEF_LayerStudHeight + self._NewLayerCFrame.Y + 0.001,
			pos.Z
		)
	)
end

function instanced._IncrementHeight(self: DrawCanvas)
	self._CurrentColorUsedOnCurrentHeightIncrement = false
	-- prevent z-fighting between colors
	self._CurrentLayer.HeightIncrement += DEF_HeightIncrement
end

function instanced.SetColor(self: DrawCanvas, newColor: Color3Alpha)
	if color3AlphaIsEqual(self._Color, newColor) then return end

	-- only a used color offset needs a new Y position before the color changes
	if self._CurrentColorUsedOnCurrentHeightIncrement then
		self:_IncrementHeight()
	end

	self._Color = newColor
	self.ColorChanged:Fire(newColor)
end

function instanced.SetSizeOf(self: DrawCanvas, editMode: EditMode, size: number)
	if editMode == 'Draw' then
		self._DrawSize = size
	else
		self._EraseSize = size
	end
	-- store the mode value first so the marker reads its new diameter
	self:_ResizeCylinderHitbox()
end

function instanced.AddLayer(self: DrawCanvas, newIndex: number?): DrawLayer?
	local layers = self._Layers
	-- reaching _MaxLayers leaves the layer table unchanged and returns nil
	if #layers >= self._MaxLayers then return nil end
	local index = newIndex or self:NextLastLayerIndex()

	local newLayerModel = Instance.new("Model")
	newLayerModel.Parent = self._Canvas

	local newDrawLayer: DrawLayer = {
		indexDisplay = self:MinimumExcludedDisplayIndex(),
		DrawingPartHolder = newLayerModel,
		HeightIncrement = 0
	}

	-- insert before PivotTo because the new Model Y comes from its array index
	table.insert(layers, index, newDrawLayer)
	self:_PivotLayerDrawingPartHolderToLayerHeight(index)

	if not self._CurrentLayer then
		self:SetCurrentLayer(newDrawLayer)
	end
	return newDrawLayer
end

function instanced.NextLastLayerIndex(self: DrawCanvas): number
	return #self._Layers + 1
end

function instanced.IndexOfLayer(self: DrawCanvas, layer: DrawLayer): number?
	return table.find(self._Layers, layer)
end

function instanced.SetCurrentLayer(self: DrawCanvas, layer: DrawLayer)
	if self._CurrentLayer == layer then return end

	self._CurrentLayer = layer

	-- reserve a new Y offset when this layer last used another color
	if self._Color ~= self._CurrentLayer.lastColorUsed then
		self._CurrentLayer.lastColorUsed = self._Color
		self._CurrentColorUsedOnCurrentHeightIncrement = false
		self:_IncrementHeight()
	end
	self._currentLayerChanged:Fire(self._CurrentLayer)
end

function instanced.IncrementLayerIndex(self: DrawCanvas, layer: DrawLayer, direction: 'left' | 'right'): boolean
	local layers = self._Layers
	local indexLayer = table.find(layers, layer)
	if not indexLayer then
		error('Layer not found', 2)
	end

	-- nextExistingIndex returns nil at either end instead of wrapping the layer order
	local indexLayer2 = TableUtil.nextExistingIndex(direction, layers, indexLayer, nil, 1, #self._Layers)
	if not indexLayer2 then return false end

	-- a one step swap changes only these two layer Y positions
	TableUtil.swap(layers, indexLayer, indexLayer2)
	self:_PivotLayerDrawingPartHolderToLayerHeight(indexLayer)
	self:_PivotLayerDrawingPartHolderToLayerHeight(indexLayer2)

	return true
end

function instanced.RepositionLayer(self: DrawCanvas, layer: DrawLayer, newIndex: number)
	local layers = self._Layers
	local layerIndex = table.find(self._Layers, layer)
	if not layerIndex then
		error('Layer not found', 2)
	end

	-- moving right removes an earlier index, TableUtil.reposition adjusts the insertion index
	TableUtil.reposition(layers, layerIndex, newIndex)

	-- repivot from the first index changed by TableUtil.reposition
	self:_PivotLayerDrawingPartHolderToLayerHeightAfter(math.min(newIndex, layerIndex))
end

function instanced.DeleteLayer(self: DrawCanvas, layer: DrawLayer): boolean
	local layers = self._Layers

	-- one layer remains because _CurrentLayer is not optional after construction
	if #layers <= 1 then return false end

	local indexLayer = table.find(layers, layer)
	if not indexLayer then return false end

	local removedLayer = table.remove(layers, indexLayer) :: DrawLayer
	-- deleted layers stay in history, destroyed makes undo skip them
	removedLayer.destroyed = true
	removedLayer.DrawingPartHolder:Destroy()

	if self._CurrentLayer == removedLayer then
		self:SetCurrentLayer(layers[1])
	end

	-- removing an array entry shifts every later layer index and Y position
	self:_PivotLayerDrawingPartHolderToLayerHeightAfter(indexLayer)

	return true
end

function instanced.SetLayerVisibility(self: DrawCanvas, layer: DrawLayer, newVisibility: boolean)
	-- unparenting hides the layer without destroying its Model or Parts
	-- unparenting also removes the layer Model from the raycast and overlap Include filters
	layer.DrawingPartHolder.Parent = if newVisibility then self._Canvas else nil
end

function instanced._PivotLayerDrawingPartHolderToLayerHeight(self: DrawCanvas, indexLayer: number)
	-- layer 1 has the highest Y offset; PivotTo keeps child offsets together
	self._Layers[indexLayer].DrawingPartHolder:PivotTo(
		self._NewLayerCFrame
			+ Vector3.new(0, (self._MaxLayers - indexLayer) * DEF_LayerStudHeight, 0)
	)
end

function instanced._PivotLayerDrawingPartHolderToLayerHeightAfter(self: DrawCanvas, indexLayer: number)
	-- layers before indexLayer keep the same array index and Y position
	for i = indexLayer, #self._Layers do
		self:_PivotLayerDrawingPartHolderToLayerHeight(i)
	end
end

function instanced.MinimumExcludedDisplayIndex(self: DrawCanvas): number
	-- mex returns the first unused positive label because UI layer labels start at 1
	return TableUtil.mex(TableUtil.Map(self._Layers, function(layer)
		return layer.indexDisplay
	end))
end

function instanced._ResizeCylinderHitbox(self: DrawCanvas, diameter: number?)
	-- diameter 0 hides the marker; nil uses the current draw or erase size
	local size =
		if diameter then diameter
		elseif self._editMode == 'Draw' then self:ScaledSizeOf('Draw')
		else self:ScaledSizeOf('Erase')

	-- Hitbox and HighlightPart tween together so the marker matches the active brush diameter
	for _, part in ipairs({self._CylinderHitbox.Hitbox, self._CylinderHitbox.HighlightPart}) do
		TweenService:Create(
			part,
			TweenInfo.new(0.15, Enum.EasingStyle.Cubic, Enum.EasingDirection.Out),
			{Size = Vector3.new(part.Size.X, size, size)}
		):Play()
	end
end

function instanced.SetEditMode(self: DrawCanvas, editMode: EditMode)
	self._editMode = editMode
	-- skip resizing outside the ViewportFrame; MouseEnter applies the selected mode size
	if self._MouseInViewport then
		self:_ResizeCylinderHitbox()
	end
	self.editModeChanged:Fire(editMode)
end

function instanced.ScaledSizeOf(self: DrawCanvas, editMode: EditMode): number
	return (if editMode == 'Draw' then self._DrawSize else self._EraseSize) / DEF_SizeDivisor
end

function instanced.DoRevertAction(self: DrawCanvas, revertAction: RevertAction)
	-- undo and redo share this path by swapping the source and destination tables
	local revertStack = if revertAction == 'Undo' then self._undoStack else self._redoStack
	local revertStackOpposite = if revertAction == 'Undo' then self._redoStack else self._undoStack

	-- destroyed layer Models cannot receive Parts, and empty edits have nothing to restore
	while
		revertStack[#revertStack]
		and (revertStack[#revertStack].layer.destroyed or #revertStack[#revertStack].parts == 0)
	do
		table.remove(revertStack, #revertStack)
	end

	local revertValue: RevertStackValue? = table.remove(revertStack, #revertStack)
	if not revertValue then return end

	table.insert(revertStackOpposite, revertValue)

	-- undo erase and redo draw reparent Parts; the opposite actions unparent them
	if
		(revertAction == 'Undo' and revertValue.action == 'Erase')
		or (revertAction == 'Redo' and revertValue.action == 'Draw')
	then
		local layer = revertValue.layer
		for _, part in revertValue.parts do
			-- clear the saved Y before adding the layer and color offsets again
			self:_AddPartToCanvas(part, Vector3.new(part.Position.X, 0, part.Position.Z), layer)
		end
	else
		for _, part in revertValue.parts do
			self:_DestroyPart(part)
		end
	end
end

function instanced.Destroy(self: DrawCanvas)
	self._Janitor:Destroy()
	-- the render binding is not stored in Janitor so i use release to unbind it
	self:_HandleInputReleaseOnCanvas()
	-- removing the metatable stops a destroyed object from using instance methods
	setmetatable(self :: any, nil)
end

-- infer the exported object type from every field assigned by newUninit
export type DrawCanvas = typeof(static.newUninit(...))

return static
