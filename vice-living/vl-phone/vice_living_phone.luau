-- Vice Living's phone (VISE Luau): puts Vice Living's apps on the iFruit home screen and, while one is open, draws the
-- phone host's newest frame on the handset's own screen. Lives in scripts\vice_living_phone.luau.
--
-- A fork of phone-kit 0.3.0's runtime (dazacode/phone-kit, MIT OR Apache-2.0; see vl-phone\ in Vice Living's source).
-- It is Vice Living's own: its events are named vice_living.phone.*, its tiles vl_*, its pictures vl_*, and it only
-- handles its own apps, so phone-kit (and any app made for it) runs beside it untouched. The way a render target is put
-- on the handset was worked out by vise-trailer (bagelshootingvertigo) and Palmshift (Piixell); the list of controls
-- taken from the game while an app is open is Palmshift's.
--
-- What changed from phone-kit's runtime, and why:
-- * Closing an app never leaves the phone's controls taken (issue #7, the phone stuck in the hand, the alarm at the bed
--   not answering): phone-kit kept the controls blocked until the game reported its own screen back on the handset,
--   which on some setups never came. Now they are blocked for 0.3 s at most, and the screen is given back in the
--   background with a deadline.
-- * Keys (issues #6, v1.15.1): the arrows, Enter, R and Backspace are read here, the same way as the pad, and a button
--   counts once however many ways it comes in (VISE 0.9.5 also turns those keys into pad presses).
-- * The old app's frames are let go on a switch, and the handset gets 8 s to reach the hand (issue #1).
-- * A tile VISE refuses (a closed phone answers "unavailable" on some versions) is asked for again, and a phone host
--   that stopped is started again on the next tile press.
-- * Anything that keeps the apps from working is said on screen once, not only in a log.
-- * Nothing the game may still be drawing is let go (issue #13, a crash as the pause map closed over an open app). Pausing
--   stops the game's drawing, not this script: frames kept coming in, and the one the game had drawn last was released
--   under it. Now pictures are loaded, drawn and released only in ticks where the game moves on, some frames after
--   their last use, and a screen of ours is freed only once it is off the handset for a while.
-- * It also gives what you own its own section in the map's list (issue #9, v1.19; needs VISE 0.9.8, else nothing changes).

local D = require("ui_kit_draw")
local N = vise.native
local phone = vise.gameui.phone

local VERSION = "1.20"
local W, H = 690, 1206
local RT_FORMAT = 28 -- what Palmshift and vise-trailer allocate with
local FRAME_COUNT = "0x030EFF3E882056A7" -- MISC::GET_FRAME_COUNT: stands still while the game is paused
local MAX_FRAMES = 5 -- frames loaded at once (VISE has room for 16 pictures, for every script together)
local SAFE_TICKS, FRAME_SETTLE = 4, 0.1 -- a frame is let go this many ticks and seconds after its last draw, both at least
local RESUME_HOLD = 0.5 -- and what was there before a pause this long after it
local PAUSED = 0.25 -- the game standing still for longer than this was a pause
local WARM_DRAWS = 3 -- draws into a new render target before it goes on the handset
local HAND_WAIT = 8.0 -- how long the handset may take to reach the hand after a tile press
local SETTLE = 0.5 -- the game draws a frame or two behind scripts: ours stays alive this long after the swap back
local BLOCK_AFTER = 0.3 -- controls stay taken this long after an app closes, so the closing press doesn't reach the phone
local REPEAT_DELAY, REPEAT_EVERY = 0.35, 0.07 -- a held direction repeats, like a menu list
local EV_TO_HOST, EV_FROM_HOST = "vice_living.phone.to_host", "vice_living.phone.host"

-- Controls the phone's own screens and the player react to, taken from the game while an app is open.
local BLOCK = {
	0x911CB09E, 0x0DC15ADD, 0x6319DB71, 0x4403F97F, 0xB1DA5574, 0x05CA7C52,
	0xAD7FCC5B, 0x1AF81D9E, 0xA65EBAB4, 0x65F9EC5B, 0x82A9B758, 0xDEB34313,
	0x43DBF61F, 0x37933367, 0xC7B5340A, 0x308588E6, 0x22A3B800, 0x156F7119,
	0xD596CFB0, 0x771D6E13, 0x7C0162C0, 0x4CF871D0,
}
-- One button, every way it comes in: the pad, and keys. R is the phone's own Back key (its hint says EXIT R).
local BUTTONS = {
	{ b = "up", pad = "DPAD_UP", keys = { "UP" }, rep = true },
	{ b = "down", pad = "DPAD_DOWN", keys = { "DOWN" }, rep = true },
	{ b = "left", pad = "DPAD_LEFT", keys = { "LEFT" }, rep = true },
	{ b = "right", pad = "DPAD_RIGHT", keys = { "RIGHT" }, rep = true },
	{ b = "a", pad = "A", keys = { "RETURN", "SPACE" } },
	{ b = "b", pad = "B", keys = { "R", "BACKSPACE", "CONTROL", "CTRL" } },
	{ b = "x", pad = "X", keys = {} },
	{ b = "y", pad = "Y", keys = {} },
}

local function log(s: string) vise.log("[ViceLiving] phone: " .. s) end
local function to_host(msg) vise.events.emit(EV_TO_HOST, msg) end
local function call(name: string, sig: string, ...) return N.call(name, sig, ...) end
local function valid(e) return type(e) == "string" and N.handle_valid(e) end
local function clock(): number return vise.time.clock() end
local function notice(text: string)
	pcall(vise.gameui.notice, "tip", "Vice Living", text, nil, 8)
end

-- ---- state ----------------------------------------------------------------------------------------------------------
local apps = {} -- id -> {label, tile, icon_key}
local wanted = {} -- id -> {label, icon}: apps VISE hasn't taken yet (asked again every few seconds)
local tile_app = {} -- tile id -> app id
local host_ok = true
local host_why = nil -- why the host can't run, from the plugin or the host
local hello_at = -1
local next_try = 0
local status = nil -- the plugin's answer: {asi = bool, data = string}
local status_asked = -1
local told = {} -- things said on screen once

local open_app: string? = nil -- the app on screen
local opened_at = 0
local open_no = 0 -- counts openings: a frame belongs to the one it was loaded in
local closing = false -- the screen is being given back (in the background: controls aren't held for it)
local block_until = 0
local pending = nil -- the newest frame, not loaded yet: {path, seq, again, wait}
local frames = {} -- loaded frames, oldest first: {key, name, open, tick, free_at}
local frame_no = 0 -- names the pictures: never the same name twice
local unreleased = {} -- picture keys VISE refused to release yet
local newest_seq = 0

-- the small dot on an app's tile: something new is in there. Older VISE versions have no dots.
local dots = {} -- id -> true: dots that are up, or go up once the app has its tile
local function dot(id: string, on: boolean)
	dots[id] = on or nil
	local app = apps[id]
	if not app or not app.tile or type(phone.app_dot) ~= "function" then return end
	pcall(phone.app_dot, app.tile, on)
end

local function new_rt() return { id = nil, entity = nil, original = nil, attached = false, draws = 0, restoring = false, settle = nil } end
local rt = new_rt()
local old_rts = {} -- screens of ours whose handset is gone: {id, free_at}
local game = { count = nil, at = 0, ticks = 0, time = 0 } -- the game's own time: stands still while it is paused
local calls = {} -- id -> {app, at}: calls waiting for another script's answer
local held = {} -- button -> what read_buttons knows of it

-- ---- pictures -------------------------------------------------------------------------------------------------------
local function release(key: string)
	local ok, done = pcall(vise.gameui.picture_release, key)
	if not (ok and done == true) then table.insert(unreleased, key) end
end

local function retry_releases()
	if #unreleased == 0 then return end
	local still = unreleased
	unreleased = {}
	for _, key in still do release(key) end
end

-- True in a tick where the game draws a new frame. Only then is anything loaded, drawn or let go: while the pause menu
-- is up this script still ticks, but the game keeps the last things it was told to draw, and draws them once more after.
local function game_moved(): boolean
	local ok, n = pcall(call, FRAME_COUNT, "->i32")
	if ok and type(n) == "number" then
		if n == game.count then return false end
		game.count = n
	end
	local now = clock()
	local gap = now - game.at
	game.at = now
	game.ticks += 1
	game.time += math.min(gap, 0.1)
	if gap > PAUSED then
		for _, f in frames do f.free_at = math.max(f.free_at, game.time + RESUME_HOLD) end
		for _, old in old_rts do old.free_at = game.time + SETTLE end
		if rt.settle then rt.settle = game.time + SETTLE end
	end
	return true
end

local function used(f)
	f.tick = game.ticks
	f.free_at = math.max(f.free_at, game.time + FRAME_SETTLE)
end

-- Only remembered here, whenever it comes; load_newest() takes the last one.
local function on_frame(path: string, seq: number)
	if not open_app or seq <= newest_seq then return end
	newest_seq = seq
	pending = { path = path, seq = seq, again = 0, wait = 0 }
end

local function load_newest()
	local want = pending
	if not want or #frames >= MAX_FRAMES or game.time < want.again then return end
	frame_no += 1
	local name = "vl_frame_" .. frame_no
	local ok, key, why = pcall(vise.gameui.picture_load, want.path, name)
	if not ok or type(key) ~= "string" then
		-- Asked again, ever slower: a still page isn't sent twice, and VISE may only be out of room for a moment.
		if want.wait == 0 then log("frame " .. want.seq .. " not loaded: " .. tostring(if ok then why else key)) end
		want.wait = math.min(want.wait + 0.1, 2)
		want.again = game.time + want.wait
		return
	end
	pending = nil
	local f = { key = key, name = name, open = open_no, tick = 0, free_at = 0 } -- ui_kit_draw's image() wants the name too
	used(f)
	table.insert(frames, f)
end

-- Lets go of the frames the game is done with. The open app's newest stays: a still page has no other.
local function free_frames()
	local newest = if open_app then frames[#frames] else nil
	for i = #frames, 1, -1 do
		local f = frames[i]
		if not (f == newest and f.open == open_no) and game.ticks - f.tick >= SAFE_TICKS and game.time >= f.free_at then
			table.remove(frames, i)
			release(f.key)
		end
	end
end

-- ---- the handset's screen -------------------------------------------------------------------------------------------
local function handset()
	local ped = call("PLAYER::PLAYER_PED_ID", "->h")
	if not valid(ped) then return nil end
	local model = call("MOBILE::_GET_MOBILE_PHONE_MODEL_FOR_PED", "h->u32", ped)
	if type(model) ~= "number" or model == 0 then return nil end
	for _, native in { "ENTITY::_GET_ENTITY_ATTACHED_TO_PED_RIGHT_HAND", "ENTITY::_GET_ENTITY_ATTACHED_TO_PED_LEFT_HAND" } do
		local e = call(native, "h->h", ped)
		if valid(e) and call("ENTITY::GET_ENTITY_MODEL", "h->u32", e) == model then return e end
	end
	return nil
end

local function screen_of(e) return call("HUD::_GET_ENTITY_RENDER_TARGET_ID", "h,i32->i32", e, 0) end
local function set_screen(e, id) return call("GRAPHICS::_UPDATE_RENDER_TARGET_ON_ENTITY", "h,i32,i32->i32", e, 0, id) end

local function free_rt(id: number) pcall(call, "GRAPHICS::_DEALLOCATE_RENDER_TARGET", "i32->", id) end

-- Gives the phone its own screen back and frees ours; true when done. Runs in the background after an app closes.
-- The game's screen always goes back on the handset first: reading the handset's screen id doesn't show ours (it keeps
-- answering the game's id), so no read decides it. Freeing ours while the handset still pointed at it left the game's
-- lock screen (a passcode keypad) on the phone. phone-kit waited for the read to change, for ever with the phone's
-- controls taken when it never did (issue #7): here nothing waits on it.
-- Only called in ticks where the game moves on, and timed by them: after a pause the wait starts again.
local function give_back(): boolean
	if not rt.id then return true end
	if not rt.restoring then
		rt.restoring = true
		if rt.attached and valid(rt.entity) then
			local ok, err = pcall(set_screen, rt.entity, rt.original)
			if not ok then
				-- The handset may still show ours: it is left alone, never freed under it.
				log("could not give the screen back (" .. tostring(err) .. "); letting go")
				rt = new_rt()
				return true
			end
		end
		rt.settle = game.time + SETTLE
		return false
	end
	if game.time < rt.settle then return false end
	free_rt(rt.id)
	rt = new_rt()
	return true
end

local function free_old_rts()
	for i = #old_rts, 1, -1 do
		if game.time >= old_rts[i].free_at then free_rt(table.remove(old_rts, i).id) end
	end
end

local function draw_page()
	local f = frames[#frames]
	if f and f.open == open_no then
		used(f)
		D.image(f :: any, 0, 0, D.width(), D.height())
	else
		D.rect(0, 0, D.width(), D.height(), { 1, 1, 1, 1 })
	end
end

local function render(dt: number)
	local e = handset()
	if not e then
		-- The handset can take a moment to reach the hand after the tile is pressed.
		if not rt.attached and clock() - opened_at < HAND_WAIT then return end
		error("the phone is not in the player's hand")
	end
	if rt.id and rt.entity ~= e then
		if valid(rt.entity) then error("the phone changed") end
		table.insert(old_rts, { id = rt.id, free_at = game.time + SETTLE }) -- the old handset is gone: ours goes too, in a while
		rt = new_rt()
	end
	if not rt.id then
		local id = call("GRAPHICS::_ALLOCATE_RENDER_TARGET", "i32,i32,i32,b->i32", W, H, RT_FORMAT, false)
		if type(id) ~= "number" or id <= 0 then error("no render target") end
		rt.id, rt.entity = id, e
	end
	if rt.draws >= WARM_DRAWS then
		if not rt.attached then
			local orig = screen_of(e)
			if type(orig) ~= "number" or orig <= 0 or orig == rt.id then error("the phone has no screen to swap") end
			rt.original, rt.attached = orig, true
			set_screen(e, rt.id)
		end
	end
	local default = call("HUD::GET_DEFAULT_SCRIPT_RENDERTARGET_RENDER_ID", "->i32")
	D.begin_frame(dt)
	if D.backend() ~= "game" then
		D.end_frame()
		error("VISE's game drawing is not available")
	end
	local ow, oh = D.width(), D.height()
	D.set_screen(W, H)
	call("HUD::SET_TEXT_RENDER_ID", "i32->", rt.id)
	local ok, err = pcall(draw_page)
	call("HUD::SET_TEXT_RENDER_ID", "i32->", default)
	D.set_screen(ow, oh)
	D.end_frame()
	if not ok then error(err) end
	rt.draws += 1
end

-- ---- opening and closing --------------------------------------------------------------------------------------------
-- VISE 0.9 and newer: while an app of ours is on screen it holds the home, so the arrow keys don't turn the home's pages
-- under it, and letting go when it closes lets them turn again at once (else they wait for the next focus change).
-- VISE 0.6 has no overlay_set: nothing to do there.
local held_tile = nil
local function hold_home(tile)
	if held_tile and held_tile ~= tile then pcall(phone.overlay_set, held_tile, false) end
	held_tile = tile
	if tile and type(phone.overlay_set) == "function" then pcall(phone.overlay_set, tile, true, "Vice Living") end
end
local function let_go_home()
	if held_tile and type(phone.overlay_set) == "function" then pcall(phone.overlay_set, held_tile, false) end
	held_tile = nil
end

local function close(reason: string)
	if not open_app then return end
	log("closed " .. open_app .. " (" .. reason .. ")")
	to_host({ t = "close" })
	open_app = nil
	let_go_home()
	closing = rt.id ~= nil
	pending = nil
	block_until = clock() + BLOCK_AFTER
	for id in calls do calls[id] = nil end
end

local function say_once(key: string, text: string)
	if told[key] then return end
	told[key] = true
	log(text)
	notice(text)
end

local function open(id: string)
	if open_app == id then return end
	if open_app then close("another app") end
	if not host_ok then
		-- Started again on a press (it may have been closed by the system, or the folder fixed since)
		to_host({ t = "retry" })
		host_ok, host_why = true, nil
		hello_at = clock()
		to_host({ t = "hello" })
	end
	if status and status.asi == false then
		say_once("asi", "ViceLiving.asi isn't running, so the apps can't show or buy anything. " .. status.advice)
	end
	-- Reopened while the last app's screen was still being given back: keep our screen. If the game's own already went
	-- back on the handset, render() puts ours on again.
	if closing and rt.id then
		closing = false
		if rt.restoring then rt.attached = false end
		rt.restoring, rt.settle = false, nil
	end
	open_app, opened_at = id, clock()
	hold_home(apps[id] and apps[id].tile)
	open_no += 1
	pending = nil
	to_host({ t = "open", app = id })
	dot(id, false)
	log("opened " .. id)
end

-- ---- calls from the pages that aren't files (the host answers those itself) ------------------------------------------
local function on_call(msg)
	local id, fn = msg.id, msg.fn
	if type(id) ~= "number" or type(fn) ~= "string" or msg.app ~= open_app then return end
	if fn == "notify" then
		notice(tostring((msg.args or {})[1] or ""))
		to_host({ t = "reply", id = id, ok = true, v = true })
		return
	end
	-- anything else goes to Vice Living's own scripts (none today), and times out with a clear answer
	calls[id] = { app = open_app, at = clock() }
	vise.events.emit("vice_living.phone.call", { id = id, app = msg.app, fn = fn, args = msg.args })
end

-- ---- tiles ----------------------------------------------------------------------------------------------------------
local order = {} -- app ids in apps.json's order: tiles are asked for in it, so the apps keep their places on the phone
local function try_tiles()
	for _, id in order do
		local a = wanted[id]
		if not a then continue end
		local icon_key = nil
		if type(a.icon) == "string" then
			local ok, key = pcall(vise.gameui.picture_load, a.icon, "vl_icon_" .. id)
			if ok and type(key) == "string" then icon_key = key end
		end
		local tile, err = phone.app_add("vl_" .. id, a.label, icon_key)
		if type(tile) ~= "number" then
			if not a.said then
				a.said = true
				log("tile for " .. id .. " not taken yet (" .. tostring(err) .. "); asking again")
			end
			if icon_key then release(icon_key) end
		else
			wanted[id] = nil
			apps[id] = { label = a.label, tile = tile, icon_key = icon_key }
			tile_app[tile] = id
			log("app " .. id .. " on the home screen")
			if dots[id] then dot(id, true) end
		end
	end
end

local function register(list)
	for _, a in list do
		if type(a.id) == "string" and not apps[a.id] and not wanted[a.id] then
			wanted[a.id] = { label = tostring(a.label), icon = a.icon }
			if not table.find(order, a.id) then table.insert(order, a.id) end
		end
	end
	try_tiles()
end

-- ---- events from the plugin, the host and other scripts ---------------------------------------------------------------
vise.events.on(EV_FROM_HOST, function(msg)
	if type(msg) ~= "table" then return end
	local t = msg.t
	if t == "frame" and type(msg.path) == "string" and type(msg.seq) == "number" then
		on_frame(msg.path, msg.seq)
	elseif t == "apps" and type(msg.list) == "table" then
		host_ok = true
		if #msg.list == 0 then say_once("noapps", "Vice Living's phone found no apps: phone\\app\\apps.json is missing from its folder. Copy the whole release in again.") end
		register(msg.list)
	elseif t == "call" then
		on_call(msg)
	elseif t == "exit" then
		if msg.why == "webview2" then
			say_once("webview2", "The phone apps need Microsoft Edge WebView2 Runtime (it comes with Windows 11). Install it from Microsoft, then restart the game.")
		elseif msg.why then
			log("app " .. tostring(msg.app) .. " could not open: " .. tostring(msg.why))
		end
		close("left the app")
	elseif t == "status" then
		status = { asi = msg.asi == true, data = tostring(msg.data or ""), advice = tostring(msg.advice or "") }
		log("Vice Living's folder: " .. (if status.data ~= "" then status.data else "not found") .. (if status.asi then "" else " (ViceLiving.asi not loaded yet)"))
	elseif t == "fatal" then
		host_ok, host_why = false, tostring(msg.why)
		close("the phone host can't run")
		say_once("fatal:" .. host_why, "Vice Living's phone can't start: " .. host_why)
	elseif t == "gone" then
		host_ok = false
		newest_seq = 0 -- a new host counts its frames from 1 again
		close("the phone host stopped")
		log("the phone host stopped; see ViceLivingPhone.log in Vice Living's folder")
	end
end)

vise.events.on("vice_living.phone.reply", function(msg)
	if type(msg) ~= "table" or type(msg.id) ~= "number" or not calls[msg.id] then return end
	calls[msg.id] = nil
	to_host({ t = "reply", id = msg.id, ok = msg.ok == true, v = msg.v })
end)

vise.events.on("vice_living.phone.to_page", function(msg)
	if open_app and type(msg) == "table" and type(msg.name) == "string" then
		to_host({ t = "event", name = msg.name, v = msg.v })
	end
end)

-- ---- notes on the game's phone (v1.20) ------------------------------------------------------------------------------
-- News from Vice Living as a message on the phone: VISE 0.9.8 and newer have the call. It only shows them; nothing goes
-- into the game's saved messages. Without it (or when the phone won't show one now) the words come as a normal notice.
local NOTIFY = "VISE::" .. "_PHONE_NOTIFY"
local notes_ok = false
local function can_note(): boolean
	if not notes_ok then -- asked again while it isn't there: VISE may add the call a little after the scripts start
		local ok, hash = pcall(vise.native.resolve, NOTIFY)
		notes_ok = ok and type(hash) == "string" and hash ~= ""
	end
	return notes_ok
end
local function cstr(text: string, most: number): buffer
	text = string.gsub(text, "%c", " ")
	if #text > most then
		while most > 0 and bit32.band(string.byte(text, most + 1), 0xC0) == 0x80 do most -= 1 end -- never half a letter
		text = string.sub(text, 1, most)
	end
	local b = buffer.create(#text + 1)
	buffer.writestring(b, 0, text)
	return b
end
vise.events.on("vice_living.phone.notes_ask", function()
	vise.events.emit("vice_living.phone.notes", { v = 1, ok = can_note() })
end)
local NOTE_GAP = 6 -- seconds between two of them, or the first is gone before it's read
local next_note = 0
local notes_waiting = {} -- shown when the game moves on: one asked for in the pause menu would be over before anyone saw it
vise.events.on("vice_living.phone.note", function(msg)
	if type(msg) ~= "table" or type(msg.body) ~= "string" then return end
	table.insert(notes_waiting, msg)
end)
-- One waiting note. While the phone is out VISE takes a message but nothing of it is seen: a normal notice then.
local function show_note(msg)
	local from, sms = tostring(msg.from or "Vice Living"), msg.sms == true
	local shown = false
	local app = if type(msg.app) == "string" then apps[msg.app] else nil
	local picture = if app and type(app.icon_key) == "string" and string.sub(app.icon_key, 1, 2) == "0x" then app.icon_key else 0
	local out_ok, out = pcall(vise.gameui.phone.is_open)
	if can_note() and not open_app and not closing and not (out_ok and out) then
		local ok, r = pcall(vise.native.call, NOTIFY, "u32,buf,buf,buf,u32,u64,u32->u32", vise.joaat("vice_living_" .. from),
			cstr(from, 47), cstr(from, 47), cstr(msg.body, 240), if sms then 1 else 0, picture, 7000)
		shown = ok and type(r) == "number" and r > 0
		if shown and not sms then pcall(vise.native.call, "VISE::" .. "_PHONE_PLAY_SOUND", "u32->b", 0x175D347A) end
		if not told.note then
			told.note = true
			log("first note on the phone: " .. tostring(ok) .. " " .. tostring(r))
		end
	end
	if type(msg.app) == "string" and msg.app ~= "" and open_app ~= msg.app then dot(msg.app, true) end
	if not shown then notice(tostring(msg.plain or msg.body)) end
end

-- ---- input ----------------------------------------------------------------------------------------------------------
-- A press is the moment a button goes down by any of its ways in: a key and the pad press VISE makes of it count once.
-- Not every controller reaches VISE with every runner (issue #14). ViceLiving.asi has a reader of its own and sends the
-- buttons while an app is open. Both always count (keys look like a pad to VISE, so "VISE has a pad" says nothing about
-- yours), and the same press told by the other way a moment later is an echo, not a second press.
local PAD_BITS = { DPAD_UP = 0x1, DPAD_DOWN = 0x2, DPAD_LEFT = 0x4, DPAD_RIGHT = 0x8, A = 0x1000, B = 0x2000, X = 0x4000, Y = 0x8000 }
local asi_pad = { bits = 0, at = -1, first = -1, ask = -1, n = 0, old = -1 }
local TRUST = 0.3 -- seconds a "still held" from it counts; it's told again every 0.2 s
local STOOD_STILL = 1 -- a gap this long is the game standing still (a slow PC has gaps of half a second)
local OPENING = 0.2 -- the press that opened the app can be told this late
local asi_presses: { [number]: number } = {} -- [the pad's bit] = presses told since the last tick
local ECHO = 0.2
vise.events.on("vice_living.phone.pad", function(msg)
	if type(msg) ~= "table" or type(msg.b) ~= "number" or msg.n ~= asi_pad.n then return end
	-- what was already down when the app opened (the button that opened it) counts once it has been let go
	if asi_pad.old < 0 then
		asi_pad.old, asi_pad.first = msg.b, clock()
	elseif clock() - asi_pad.first < OPENING then
		asi_pad.old = bit32.bor(asi_pad.old, msg.b)
	else
		if clock() - asi_pad.at >= STOOD_STILL then asi_pad.old = bit32.bor(asi_pad.old, asi_pad.bits) end -- (the game stood still)
		asi_pad.old = bit32.band(asi_pad.old, msg.b)
	end
	local bits = bit32.band(msg.b, bit32.bnot(asi_pad.old))
	for _, bit in PAD_BITS do -- (down and up between two ticks is still a press)
		if bit32.band(bits, bit) ~= 0 and bit32.band(asi_pad.bits, bit) == 0 then asi_presses[bit] = (asi_presses[bit] or 0) + 1 end
	end
	asi_pad.bits = bits
	asi_pad.at = clock()
end)
local function is_down(btn): boolean
	local ok, d = pcall(vise.input.pad_is_down, btn.pad)
	if ok and d then return true end
	for _, k in btn.keys do
		local ok2, d2 = pcall(vise.input.is_down, k)
		if ok2 and d2 then return true end
	end
	return false
end
local function just_pressed(btn): boolean
	local ok, d = pcall(vise.input.pad_just_pressed, btn.pad)
	if ok and d then return true end
	for _, k in btn.keys do
		local ok2, d2 = pcall(vise.input.just_pressed, k)
		if ok2 and d2 then return true end
	end
	return false
end
local function read_buttons()
	local t = clock()
	if t - asi_pad.ask > 1 then
		asi_pad.ask = t
		vise.events.emit("vice_living.phone.pad_ask", { v = 1, n = asi_pad.n })
	end
	local told_bits = if t - asi_pad.at < TRUST then asi_pad.bits else 0
	for _, btn in BUTTONS do
		local h = held[btn.b]
		if not h then
			h = { vise = false, next = 0, last = -1, quiet = 0, by_vise = 0, by_asi = 0, sent = 0, mute = true }
			held[btn.b] = h
		end
		local bit = PAD_BITS[btn.pad]
		local vise_down = is_down(btn) or just_pressed(btn) -- just_pressed: a tap shorter than a tick
		local down = vise_down or bit32.band(told_bits, bit) ~= 0
		local presses = asi_presses[bit] or 0
		-- One press is often told by both ways, one a little later than the other: each way counts its own presses, and a
		-- press is new only when that way is ahead of what has gone to the app. Once it has been quiet they start over: for a few
		-- ticks too, since one slow tick can lie between the two tellings of a single press.
		if h.quiet >= 4 and t - h.last > ECHO then h.by_vise, h.by_asi, h.sent = 0, 0, 0 end
		if vise_down and not h.vise then h.by_vise += 1 end
		h.by_asi += presses
		h.vise = vise_down
		if down or presses > 0 then h.last, h.quiet = t, 0 else h.quiet += 1 end
		if h.mute then
			h.by_vise, h.by_asi, h.sent = 0, 0, 0
			if not down then h.mute = false end
		elseif math.max(h.by_vise, h.by_asi) > h.sent then
			if h.by_asi > h.by_vise and not told.asi_pad then
				told.asi_pad = true
				log("the pad: Vice Living's own reader had a press first")
			end
			while h.sent < math.max(h.by_vise, h.by_asi) do
				h.sent += 1
				to_host({ t = "pad", b = btn.b })
			end
			h.next = t + REPEAT_DELAY
		elseif down and btn.rep and t >= h.next then
			h.next = t + REPEAT_EVERY
			to_host({ t = "pad", b = btn.b, r = true })
		end
	end
	table.clear(asi_presses)
end
local function forget_buttons()
	asi_pad.bits, asi_pad.old, asi_pad.ask, asi_pad.n = 0, -1, -1, asi_pad.n + 1
	table.clear(asi_presses)
	for _, h in held do h.vise, h.mute = true, true end -- a button still held when an app opens doesn't press in it
end

-- ---- the tick -------------------------------------------------------------------------------------------------------
local function tick(dt: number)
	local now = clock()
	if status_asked < 0 or (status == nil and now - status_asked > 5) or (status and not status.asi and now - status_asked > 15) then
		status_asked = now
		to_host({ t = "status" })
	end
	if hello_at < 0 or (next(apps) == nil and next(wanted) == nil and host_ok and now - hello_at > 10) then
		hello_at = now
		to_host({ t = "hello" })
	end
	if next(wanted) ~= nil and now >= next_try then
		next_try = now + 3
		try_tiles()
	end
	if status and status.asi == false and now > 60 and not told.asi then
		say_once("asi", "Vice Living's phone apps are here, but ViceLiving.asi isn't running. " .. status.advice)
	end
	if not N.available() then
		if open_app then close("game not available") end
		return
	end
	local moved = game_moved()
	if moved and #notes_waiting > 0 and now >= next_note then
		next_note = now + NOTE_GAP
		show_note(table.remove(notes_waiting, 1))
	end
	local polled = {}
	for tile, id in tile_app do
		local n = phone.app_poll(tile) -- always read, so a press while closing is not kept for later
		if type(n) == "number" and n > 0 then polled[id] = true end
	end
	if now < block_until then
		for _, c in BLOCK do call("PAD::DISABLE_CONTROL_ACTION", "i32,u32,b->", 0, c, false) end
	end
	if moved then
		retry_releases()
		if closing and give_back() then closing = false end
		free_old_rts()
		if not closing then free_frames() end -- until the screen went back the game may draw the last one
	end
	if phone.is_open() then
		for id in polled do
			open(id)
			forget_buttons()
			break
		end
	end
	if not open_app then return end
	if not phone.is_open() then
		close("phone put away")
		return
	end
	for _, c in BLOCK do call("PAD::DISABLE_CONTROL_ACTION", "i32,u32,b->", 0, c, false) end
	read_buttons()
	for id, c in calls do
		if now - c.at > 5 then
			calls[id] = nil
			to_host({ t = "reply", id = id, ok = false, v = "no script answered" })
		end
	end
	if moved then
		load_newest()
		render(dt)
	end
end

local last_error = nil
vise.on_tick(function(dt)
	local ok, err = pcall(tick, dt or 1 / 30)
	if not ok then
		if open_app then
			close("error: " .. tostring(err))
		elseif err ~= last_error then
			log(tostring(err))
		end
		last_error = err
	end
end)

-- ---- the map's list: "Vice Living" (issue #9) -----------------------------------------------------------------------
-- ViceLiving.asi puts the markers up and names them; it says which are yours here, and they move to a row of their own.
local EV_PLACES = "vice_living.map.places"
local MAP_STYLE = vise.joaat("blip_style_safehouse")
local map_row = nil -- our row; false: this VISE has none
local map_styles = {} -- icon -> style in our row
local map_todo, map_done = {}, {} -- marker -> "icon:name" (icon 0: it only gets its name)
local map_names = {} -- words -> the label VISE gave us for them; false: it has none
local map_parts = {}

local function map_style(icon: number)
	if map_row == nil then
		local m = vise.gameui.map
		if not (m and m.row_add and m.style_add) then
			map_row = false
			return nil
		end
		local row, err = m.row_add("vl_places", { label = "Vice Living", image = "vl_map_homes.png", glyph = true })
		map_row = row or false
		log(row and "the map's list has a Vice Living section" or ("no section in the map's list: " .. tostring(err)))
	end
	if not map_row then return nil end
	if map_styles[icon] == nil then
		map_styles[icon] = vise.gameui.map.style_add(string.format("vl_%08x", icon), { parent = MAP_STYLE, sprite = icon, category = map_row }) or false
	end
	return map_styles[icon] or nil
end

vise.events.on(EV_PLACES, function(msg)
	if type(msg) ~= "table" or type(msg.list) ~= "string" then return end
	if msg.part == 1 then map_parts = {} end
	map_parts[msg.part] = msg.list
	local all = {}
	for i = 1, msg.of do
		if not map_parts[i] then return end
		for id, what in string.gmatch(map_parts[i], "(%-?%d+):(%d+:[^;]*);") do all[tonumber(id)] = what end
	end
	map_parts = {}
	map_todo = {}
	for id in map_done do
		if not all[id] then map_done[id] = nil end
	end
	for id, what in all do
		if map_done[id] ~= what then map_todo[id] = what end
	end
end)

local function set_marker(id: number, style: number, icon: number)
	call("MAP::_BLIP_SET_STYLE", "i32,u32->", id, style)
	call("MAP::SET_BLIP_SPRITE", "i32,u32,b->", id, icon, true)
end
-- What the marker says. A label the game doesn't know shows as a blank, so only one VISE gave us is ever used.
local function name_marker(id: number, words: string)
	if words == "" then return end
	if map_names[words] == nil then
		local g = vise.gameui
		local ok, hash = pcall(function() return g.text_key(words) end)
		map_names[words] = ok and type(hash) == "number" and hash ~= 0 and hash or false
	end
	if map_names[words] then call("MAP::_BLIP_SET_TEXT_BY_HASH", "i32,u32->", id, map_names[words]) end
end
vise.on_tick(function()
	local id, what = next(map_todo)
	if not id then return end
	map_todo[id] = nil -- one a tick, once: a marker that fails stays where the game had it
	local ok, err = pcall(function()
		local icon, words = string.match(what, "^(%d+):(.*)$")
		icon = tonumber(icon)
		local style = icon ~= 0 and map_row ~= false and map_style(icon)
		if style then set_marker(id, style, icon) end
		name_marker(id, words)
	end)
	if ok then map_done[id] = what else log("map marker: " .. tostring(err)) end
end)

vise.on_unload(function(reason)
	if reason ~= "shutdown" then -- the news goes to the corner of the screen from here on
		pcall(vise.events.emit, "vice_living.phone.notes", { v = 1, ok = false })
		for _, msg in notes_waiting do pcall(notice, tostring(msg.plain or msg.body)) end
	end
	if reason ~= "shutdown" and map_row then
		for id, what in map_done do
			local icon = tonumber(string.match(what, "^%d+"))
			if icon ~= 0 then pcall(set_marker, id, MAP_STYLE, icon) end
		end
		pcall(vise.gameui.map.row_remove, map_row)
	end
	if open_app then close("unloading") end
	-- The handset gets its own screen back; ours isn't freed, as nothing here ticks on to wait until the game is done with
	-- it (3 MB, on a reload while an app is open). VISE lets the pictures go itself.
	if not rt.restoring then pcall(give_back) end
	if reason ~= "shutdown" then
		for tile in tile_app do pcall(phone.app_remove, tile) end
		for _, a in apps do
			if a.icon_key then pcall(vise.gameui.picture_release, a.icon_key) end
		end
	end
end)

log(VERSION .. " loaded")
