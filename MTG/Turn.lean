import MTG.Loop

/-!
# State-based actions, priority, and the turn

`advance` performs one small step of the game: a turn-based action, one check of state-based actions,
one decision by the player with priority, or one resolution.  A game is played by repeating it.
-/

namespace MTG

open M

/-! ## State-based actions (704) -/

/-- Is this object the source of a triggered ability that hasn't left the stack yet? -/
@[cr "704.5s" "704.5v"]
def Game.hasUnfinishedTrigger (g : Game) (o : ObjId) : Bool :=
  g.pending.any (·.ctx.source == o) ||
    g.stack.any fun s => match (g.obj s).text with
      | some t => t.triggered && t.ctx.source == o
      | none => false

def groupBy {α β} [BEq β] (key : α → β) (l : List α) : List (List α) :=
  ((l.map key).eraseDups).map fun k => l.filter fun a => key a == k

/-- Permanents that the state-based actions put into the graveyard without destroying them, except by
the legend rule, which involves a choice. -/
@[cr "704.5f" "704.5i" "704.5k" "704.5m" "704.5v" "704.5w" "704.5z" "303.4c" "306.9" "310.7" "310.8"]
def Env.sbaGraveyard (e : Env) : List ObjId :=
  let field := e.visible .battlefield
  let worlds := field.filter fun o => (e.chars o).supertypes.contains .world
  let newest := worlds.foldl (fun n o => max n (e.g.obj o).timestamp) 0
  field.filter fun o =>
    let c := e.chars o
    let ob := e.g.obj o
    (c.isCreature && (c.toughness.getD 0) ≤ 0) ||
    (c.hasType .planeswalker && ob.counter .loyalty == 0 && !c.quality .survivesNoLoyalty) ||
    (c.hasType .battle && ob.counter .defense == 0 &&
      (!c.hasSubtype (.battle .siege) || !e.g.hasUnfinishedTrigger o)) ||
    (worlds.length > 1 && worlds.contains o && ob.timestamp != newest) ||
    -- a creature that's also an Aura comes off first and is put into the graveyard after that (303.4d)
    (c.isAura && !ob.cast.tags.contains "bestowed" && match ob.attachedTo with
      | none => true
      | some t => !c.isCreature && !e.canAttach o t (staying := true)) ||
    (c.hasSubtype (.enchantment .role) && field.any fun o' =>
      (e.chars o').hasSubtype (.enchantment .role) && e.controller o' == c.controller
        && (e.g.obj o').attachedTo == ob.attachedTo && (e.g.obj o').timestamp > ob.timestamp)

/-- Creatures that have been dealt lethal damage. -/
@[cr "704.5g" "704.5h" "120.6" "702.2b" "702.12b"]
def Env.sbaDestroy (e : Env) : List ObjId :=
  (e.visible .battlefield).filter fun o =>
    let c := e.chars o
    let ob := e.g.obj o
    let t := c.toughness.getD 0
    c.isCreature && t > 0 && !c.hasKeyword .indestructible &&
      ((ob.damage > 0 && (ob.damage : Int) ≥ t) || ob.deathtouched)

/-- Players who lose the game (704.5a–c, 704.6c). -/
@[cr "704.5a" "704.5b" "704.5c" "704.6c" "122.1f" "104.3b" "104.3c" "104.3d" "104.3j" "119.6"
     "121.4" "903.10a"]
def Env.sbaLosers (e : Env) : List PlayerId :=
  e.g.livingPlayers.filter fun p =>
    let q := e.g.player p
    (q.life ≤ 0 && !e.playerHas p .survivesNoLife || q.drewFromEmpty || getCount q.counters .poison ≥ 10 ||
      (e.g.format.commander && q.commanderDamage.any (·.2 ≥ 21))) && !e.playerHas p .cantLose

/-- Attachments that come off without going to the graveyard (704.5n, 704.5p). -/
@[cr "704.5n" "704.5p" "301.5c" "301.5d" "310.10"]
def Env.sbaUnattach (e : Env) : List ObjId :=
  (e.visible .battlefield).filter fun o =>
    match (e.g.obj o).attachedTo with
    | none => false
    | some t =>
      let c := e.chars o
      !(c.isAura && !c.isCreature) && !e.canAttach o t (staying := true)

/-- The sector designations (702.158b). -/
@[cr "702.158b"]
def sectors : List String := ["alpha sector", "beta sector", "gamma sector"]

/-- Check state-based actions once and perform all that apply, simultaneously (704.3).  Returns whether
any were performed. -/
@[cr "704.1" "704.2" "704.3" "704.4" "704.5" "704.5d" "704.5e" "704.5j" "704.5q" "704.5s" "704.5x"
     "704.5y" "704.5r" "704.5u" "702.158a" "702.158c" "122.4" "704.5aa" "704.6d" "704.8" "704.7" "111.7" "122.3" "702.131b" "702.179a" "715.4"
     "310.11" "903.9a" "702.103f" "702.195a" "702.195b"]
def checkSBA : M Bool := do
  let e := (← get).env
  let g := e.g
  let field := e.visible .battlefield
  let losers := e.sbaLosers
  -- legend rule: each player keeps one of each name
  let legends := field.filter fun o => (e.chars o).isLegendary && !e.playerHas (e.controller o) .noLegendRule
  let mut extra : List ObjId := []
  for o in legends do
    let grp := legends.filter fun x => !extra.contains x && e.controller x == e.controller o &&
      (e.chars o).sameName (e.chars x)
    if grp.length > 1 && grp.contains o then
      let keep ← chooseObjects (e.controller o) .legendRule grp 1 1
      extra := extra ++ grp.filter (!keep.contains ·)
  let dying := (e.sbaGraveyard ++ extra).eraseDups
  let dead ← doomed (e.sbaDestroy.filter (!dying.contains ·)) false false
  let saved := !dead.isEmpty || !(e.sbaDestroy.filter (!dying.contains ·)).isEmpty
  -- Sagas that are finished
  let sagas := field.filter fun o =>
    let c := e.chars o
    c.hasSubtype (.enchantment .saga) && c.finalChapter > 0
      && (g.obj o).counter .lore ≥ c.finalChapter && !g.hasUnfinishedTrigger o && !dying.contains o
  -- tokens and copies where they can't exist
  let ghosts := (g.zone .graveyard ++ g.zone .hand ++ g.zone .library ++ g.exile ++ g.command).filter
    fun o => let ob := g.obj o
      (ob.kind == .token || ob.kind == .copy) &&
        -- the copy of a prepare spell stays while its permanent is prepared (723.3c)
        !(ob.kind == .copy && ob.zone == .exile && ob.exiledBy.any fun x =>
          (g.obj x).live && (g.obj x).designations.contains "prepared")
  let finished := g.command.filter fun o => match Dungeon.ofCard (g.obj o).card with
    | some d => ((d.rooms[(g.obj o).room]?).map (·.next)).getD [] == [] && !g.hasUnfinishedTrigger o
    | none => false
  let loose := e.sbaUnattach
  -- "can't have more than N counters" (704.5r)
  let crowded := field.flatMap fun o => (e.chars o).qualities.filterMap fun
    | (.maxCounters k n, _) => if (g.obj o).counter k > n then some (o, k, (g.obj o).counter k - n) else none
    | _ => none
  -- a bestowed Aura that isn't attached to anything legal is a creature again
  let fallen := field.filter fun o => (g.obj o).cast.tags.contains "bestowed" && (e.chars o).isAura
    && !(g.obj o).attachedTo.any (e.canAttach o)
  let opposed := field.filter fun o => (g.obj o).counter .p1p1 > 0 && (g.obj o).counter .m1m1 > 0
  -- everyone who tried to draw from an empty library has been dealt with
  modify fun g => { g with
    players := g.players.map fun p => { p with drewFromEmpty := false }
    objs := g.objs.map fun ob => if ob.deathtouched then { ob with deathtouched := false } else ob }
  for o in opposed do
    let n := min ((g.obj o).counter .p1p1) ((g.obj o).counter .m1m1)
    let _ ← removeCounters o .p1p1 n
    let _ ← removeCounters o .m1m1 n
  for (o, k, n) in crowded do let _ ← removeCounters o k n
  unattachObjs loose
  for o in fallen do modify fun g => g.modifyObj o fun ob => ob.unbestow
  for o in ghosts do cease o
  for o in finished do completeDungeon o
  let moves : List Move :=
    dying.map (fun o => { obj := o, dest := .graveyard, cause := .rule }) ++
    dead.map (fun o => { obj := o, dest := .graveyard, cause := .destroy }) ++
    sagas.map fun o => { obj := o, dest := .graveyard, cause := .sacrifice }
  let _ ← moveAll moves
  -- what happens instead of the destruction of something
  manaAct.follow
  playersLeave losers
  -- battles need a protector
  let mut other := false
  for o in field do
    let ob := (← get).obj o
    if ob.live && (e.chars o).hasType .battle then
      let ctrl := e.controller o
      let siege := (e.chars o).hasSubtype (.battle .siege)
      let ok := ob.chosenPlayer.any fun p => !(g.player p).lost && (p != ctrl || !siege)
      if !ok then
        let opts := if siege then g.opponents ctrl else [ctrl]
        if let some p ← chooseOne ctrl .asEnters (opts.map fun p => (.player p, p)) then
          modify fun g => g.modifyObj o fun ob => { ob with chosenPlayer := some p }
          other := true
  -- creatures get a sector designation while there is a space sculptor (704.5u)
  let sculptors := field.filter fun o => (e.chars o).hasKeyword .spaceSculptor
  let bare := field.filter fun o => (e.chars o).isCreature &&
    !sectors.any (g.obj o).designations.contains
  if !sculptors.isEmpty && !bare.isEmpty then
    let sculpts (p : PlayerId) := sculptors.any fun o => e.controller o == p
    for p in g.apnap.filter (!sculpts ·) ++ g.apnap.filter sculpts do
      for o in bare do
        if e.controller o == p then
          if let some s ← chooseOne p (.choose o) (sectors.map fun s => (.label s, s)) then
            modify fun g => g.modifyObj o fun ob => { ob with designations := s :: ob.designations }
    other := true
  -- commanders may return to the command zone
  for o in g.zone .graveyard ++ g.exile do
    let ob := (← get).obj o
    if ob.isCommander && ob.live && !ob.designations.contains "left behind" then
      if ← yesNo ob.owner .commandZone then
        let _ ← moveAll [{ obj := o, dest := .command }]
      else modify fun g => g.modifyObj o fun ob =>
        { ob with designations := ob.designations ++ ["left behind"] }
      other := true
  -- designations that players gain by controlling something
  for p in g.livingPlayers do
    let mine := field.filter fun o => e.controller o == p
    let has (k : KeywordKind) := mine.any fun o => (e.chars o).hasKeyword k
    let gain (tag : String) : M Unit := modify fun g => g.modifyPlayer p fun q =>
      { q with designations := q.designations ++ [tag] }
    let d := (g.player p).designations
    if has .ascend && mine.length ≥ 10 && !d.contains "city's blessing" then gain "city's blessing"
    let historic := (mine.filter fun o => (e.chars o).hasType .artifact || (e.chars o).isLegendary
      || (e.chars o).hasSubtype (.enchantment .saga)).length
    if has .storied && historic ≥ 3 && !d.contains "enduring story" then gain "enduring story"
    if has .startYourEngines && getCount (g.player p).counters (.named "speed") == 0 then
      putPlayerCounters p (.named "speed") 1
      other := true
  return other || !losers.isEmpty || !moves.isEmpty || saved || !ghosts.isEmpty || !loose.isEmpty
    || !opposed.isEmpty || !crowded.isEmpty || !fallen.isEmpty || !finished.isEmpty

/-! ## Putting triggered abilities on the stack -/

/-- Put waiting triggered abilities on the stack: the active player's first, in an order that player
chooses, then each other player's (603.3b). -/
@[cr "603.3" "603.3b" "101.4" "405.3"]
def putPending : M Unit := do
  let g ← get
  let waiting := g.pending
  set { g with pending := [] }
  for p in g.apnap do
    let mine := waiting.filter (·.ctx.you == p)
    for t in ← order p .orderTriggers (mine.map fun t => (.object t.ctx.source, t)) do putTriggered t

/-- State triggers (603.8): they trigger when their condition is true, but not again while the ability
is waiting or on the stack. -/
@[cr "603.8"]
def noticeStates : M Unit := do
  let g ← get
  let e := g.env
  for (a, c, t) in e.triggers do
    for part in t.event.parts do
      if let .state q := part then
        let busy := g.pending.any (·.key == a.key) ||
          g.stack.any fun s => (g.obj s).text.any (·.key == a.key)
        if !busy && (e.withCtx c).cond q && (e.withCtx c).cond t.cond then
          modify fun g => { g with pending := g.pending ++
            [{ body := t.body, ctx := c, condition := t.cond, key := a.key : Pending }] }

/-! ## Bookkeeping between events -/

/-- Is a permanent still being attacked, given what it was when that began?  One that was both a planeswalker
and a battle may lose one of these types (506.4e). -/
@[cr "506.4" "506.4e"]
def Env.stillPrey (e : Env) (d : ObjId) : Bool × Bool × PlayerId → Bool
  | (walker, battle, p) =>
    let ob := e.g.obj d
    let isWalker := (e.chars d).hasType .planeswalker
    let isBattle := (e.chars d).hasType .battle
    ob.live && ob.zone == .battlefield && !ob.phasedOut && e.controller d == p &&
      if walker && battle then isBattle || isWalker && ob.chosenPlayer == some (e.controller d)
      else if walker then isWalker else isBattle

/-- Notice changes of control: a creature that changes controllers is summoning sick again and leaves
combat.  Effects that last only while their source remains end here too. -/
@[cr "702.95e" "603.10d" "723.3" "723.3a" "723.3c" "302.6" "506.4" "611.2b" "702.145b" "702.145c" "702.145d" "702.145e" "702.145f" "702.145g"]
def noteChanges : M Unit := do
  let e := (← get).env
  for o in e.g.battlefield do
    let c := e.controller o
    if c != (e.g.obj o).heldBy then
      -- the player who had it has lost control of it: look at it as it was then (603.10d)
      let who := (e.g.obj o).heldBy
      let was : Env := { e with v := { e.v with map := e.v.map.insert o { e.chars o with controller := who } } }
      notice was [.did .loseControl who (some o) none 0 []]
      -- the new controller of a face-down permanent may look at it (708.5)
      if (e.g.obj o).faceDown then modify (·.learn [c] [o])
      modify fun g => g.modifyObj o fun ob => { ob with
        heldBy := c, sick := true
        designations := ob.designations.filter fun d => d != "held since upkeep" && d != "ring-bearer" }
      removeFromCombat o
  for a in e.g.combat.attackers do
    if !(e.chars a.obj).isCreature then removeFromCombat a.obj
    for b in a.blockers do if !(e.chars b).isCreature then removeFromCombat b
    -- an attacked planeswalker or battle that has changed is removed from combat too
    if let .object d := a.defender then
      let kinds := ((e.chars d).hasType .planeswalker, (e.chars d).hasType .battle, e.controller d)
      let gone := a.prey.any (!e.stillPrey d ·)
      if a.prey.isNone || gone then
        modify fun g => { g with combat.attackers := g.combat.attackers.map fun x =>
          if x.obj == a.obj then { x with prey := some (x.prey.getD kinds), gone := x.gone || gone } else x }
  -- sector designations go away with the last space sculptor (702.158b)
  if e.g.battlefield.any fun o => sectors.any (e.g.obj o).designations.contains then
    let sculpts (o : ObjId) := (e.chars o).hasKeyword .spaceSculptor
    if !(e.visible .battlefield).any sculpts &&
        !e.g.stack.any fun s => (e.g.obj s).text.any (sculpts ·.ctx.source) then
      for o in e.g.battlefield do modify fun g => g.modifyObj o fun ob =>
        { ob with designations := ob.designations.filter (!sectors.contains ·) }
  modify fun g => { g with lasting := g.lasting.filter fun l =>
    match l.duration with
    | .whileSourceRemains => (g.obj l.ctx.source).live
    | .whileYouControlSource => (g.obj l.ctx.source).live && e.controller l.ctx.source == l.ctx.you
    | .whileSourceTapped => (g.obj l.ctx.source).live && (g.obj l.ctx.source).tapped
    | _ => true }
  -- creatures stop being paired if either isn't a creature you control any more (702.95e)
  for o in e.g.battlefield do
    if let some x := (e.g.obj o).pairedWith then
      let fine := (e.g.obj x).live && (e.chars o).isCreature && (e.chars x).isCreature &&
        e.controller o == e.controller x
      if !fine then
        for y in [o, x] do modify fun g => g.modifyObj y fun ob => { ob with pairedWith := none }
  -- a prepared permanent has a copy of its prepare spell in exile that may be cast (723.3c)
  for o in e.g.battlefield do
    let ob := e.g.obj o
    if ob.designations.contains "prepared" && !ob.phasedOut &&
        !(e.g.exile.any fun x => (e.g.obj x).kind == .copy && (e.g.obj x).exiledBy == some o) then
      if let some spell := (e.g.current o).toCopy.prepare then
        let who := e.controller o
        let (g, x) := (← get).newObj fun id => { id, kind := .copy, owner := who, controller := who
                                                 zone := .exile, card := { front := spell }
                                                 exiledBy := some o, timestamp := id }
        set g
        modify (·.learn [who] [x])
  -- day and night
  let dn := e.g.battlefield.filter fun o => (e.chars o).hasKeyword .dayboundAndNightbound
  if !dn.isEmpty then
    let front := dn.filter fun o => !(e.g.obj o).back
    if e.g.night.isNone then setNight front.isEmpty
    let night := (← get).night == some true
    let turn := dn.filter fun o => (e.g.obj o).back != night
    let _ ← transformObjs turn

/-! ## Steps -/

/-- The steps of a normal turn after the untap step.  The extra first-strike step is inserted when it
is needed. -/
@[cr "500.1" "501.1" "505.1" "506.1" "512.1"]
def turnSteps : List Step :=
  [.upkeep, .draw, .main1] ++ combatPhase ++ [.main2, .endStep, .cleanup]

/-- A triggered ability that comes from the rules and has no source. -/
@[cr "113.8"]
def inherent (p : PlayerId) (e : Effect) : M Unit :=
  modify fun g => { g with pending := g.pending ++
    [{ body := Body.of e, ctx := { you := p, source := g.objs.size }, key := { obj := g.objs.size } }] }

/-- The untap step: phasing, day and night, untapping (502). -/
@[cr "502.1" "502.2" "502.3" "502.4" "703.4a" "703.4b" "703.4c" "610.4a" "702.26a" "702.26c" "732.2" "732.2a"
     "732.2b" "732.2c"]
def untapStep : M Unit := do
  let e := (← get).env
  let p := e.g.active
  let mine := e.g.battlefield.filter fun o => (e.g.obj o).heldBy == p
  let back := mine.filter fun o => (e.g.obj o).phasedOut && !(e.g.obj o).phasedOutIndirectly &&
    (e.g.obj o).phasedUntil.isNone && e.canPhaseIn o
  let out := mine.filter fun o => !(e.g.obj o).phasedOut && (e.chars o).hasKeyword .phasing
  modify fun g => (g.phaseIn back).phaseOut out
  let now ← get
  notice e ((e.g.battlefield.filter fun o => (now.obj o).phasedOut && !(e.g.obj o).phasedOut).map fun o =>
    .did .phaseOut (e.controller o) (some o) none 0 [])
  match now.night with
  | some false => if now.lastTurnSpells == 0 && now.turn > 1 then setNight true
  | some true => if now.lastTurnSpells ≥ 2 then setNight false
  | none => pure ()
  let e := (← get).env
  -- exerted permanents stay tapped during this untap step only (701.43)
  let exerted := s!"exerted by {p}"
  let os := (e.visible .battlefield).filter fun o =>
    e.controller o == p && !(e.chars o).quality .staysTapped
      && !(e.g.obj o).designations.contains exerted
  modify fun g => { g with objs := g.objs.map fun ob =>
    if ob.designations.contains exerted then
      { ob with designations := ob.designations.filter (· != exerted) } else ob }
  -- some may be left tapped
  let choosy := os.filter fun o => (e.g.obj o).tapped && (e.chars o).quality .mayStayTapped
  let left ← choose p .stayTapped (choosy.map fun o => (.object o, o)) 0 choosy.length
  let _ ← untapObjs (os.filter (!left.contains ·))

/-- The cleanup step (514). -/
@[cr "514.1" "514.2" "514.3a" "703.4n" "703.4p" "402.2" "120.7" "611.2a"]
def cleanupStep : M Unit := do
  let e := (← get).env
  let p := e.g.active
  let hand := (e.g.player p).hand
  -- of several effects that set the maximum hand size, the newest one counts (613.7, 613.11)
  let most := (e.playerQualities p).foldl (init := (0, some 7)) fun (t, most) (q, c) =>
    let t' := if e.g.lasting.any fun l => l.ctx == c then c.began else (e.g.obj c.source).timestamp
    match q with
    | .noMaxHandSize => if t' ≥ t then (t', none) else (t, most)
    | .maxHandSize n => if t' ≥ t then (t', some n) else (t, most)
    | _ => (t, most)
  let most := most.2.getD hand.length
  if hand.length > most && !(e.g.player p).lost then
    let n := hand.length - most
    let _ ← discardCards (← chooseObjects p .discard hand n n)
  modify fun g => { g with
    objs := g.objs.map fun ob => if ob.zone == .battlefield && ob.movedTo.isNone then
        { ob with damage := 0, deathtouched := false, regenerationShields := 0
                  designations := ob.designations.filter fun d =>
                    d != "attacked this turn" && d != "saddled" } else ob
    lasting := g.lasting.filter fun l => match l.duration with
      | .endOfTurn => false
      | .endOfYourNextTurn => !(g.active == l.ctx.you && l.turn < g.turn)
      | _ => true }

/-- What happens as a step begins, before anyone gets priority. -/
@[cr "500.2" "500.3" "500.6" "503.1" "503.1a" "504.1" "504.2" "505.4" "505.6" "507.1" "507.2" "508.2"
     "508.8" "509.2" "510.3" "511.1" "511.2" "513.1" "513.1a" "514.3" "514.3a" "703.4d" "703.4f"
     "103.8a" "103.8c" "614.10b" "715.3c" "726.2" "729.1" "506.1" "614.10" "614.10a" "727.2"]
def beginStep : M Unit := do
  let g ← get
  let p := g.active
  if (g.player p).skips.contains g.step || g.env.playerHas p (.skips g.step) then
    let later := if g.step == Step.beginCombat then
        (g.upcoming.dropWhile (· != Step.endCombat)).drop 1 else g.upcoming
    let g := g.modifyPlayer p fun q => { q with skips := q.skips.erase g.step }
    set { g with stage := .stepEnds, upcoming := later }
    return
  modify fun g => { g with history := g.history ++ [g.step], busy := 0, choices := []
                           players := g.players.map fun q => { q with stats.drawnThisStep := 0 } }
  let go : M Unit := modify fun g => if g.outcome.isSome then g else { g with stage := .settle p }
  let announce (s : Step) : M Unit := do notice (← get).env [.began s]
  match g.step with
  | .untap =>
    -- first of all, what was to happen because an earlier turn was skipped (614.10b)
    for (c, e) in g.atNextTurn do
      modify fun g => { g with atNextTurn := [] }
      let _ ← exec c e
    untapStep
    modify fun g => { g with stage := .stepEnds }
  | .upkeep =>
    announce .upkeep
    -- remembered for echo (702.30a)
    modify fun g => { g with objs := g.objs.map fun ob =>
      if ob.zone == .battlefield && ob.live && ob.heldBy == p
        && !ob.designations.contains "held since upkeep" then
        { ob with designations := "held since upkeep" :: ob.designations } else ob }
    if (g.player p).designations.contains "initiative" then
      inherent p (.venture (some Dungeon.undercity.name))
    go
  | .draw =>
    announce .draw
    if g.turn > 1 || g.numPlayers > 2 || g.format.firstPlayerDraws then let _ ← draw p 1
    go
  | .main1 =>
    announce .main1
    let e := (← get).env
    for o in e.visible .battlefield do
      let c := e.chars o
      if c.controller == p && c.hasSubtype (.enchantment .saga) && c.finalChapter > 0 then
        putCounters p [o] .lore 1
    let rads := getCount (g.player p).counters .rad
    if rads > 0 then
      inherent p .radiation
    go
  | .declareAttackers =>
    declareAttackers
    if (← get).combat.attackers.isEmpty then
      -- without attackers, the declare blockers and combat damage steps are skipped (508.8)
      modify fun g => { g with
        upcoming := g.upcoming.dropWhile fun s => s == .declareBlockers || s == .combatDamage }
    go
  | .declareBlockers => declareBlockers; go
  | .combatDamage =>
    if g.combat.struckFirst.isEmpty && g.env.needsFirstStrikeStep then
      modify fun g => { g with step := .firstStrikeDamage, upcoming := .combatDamage :: g.upcoming }
    combatDamage
    manaAct.follow
    go
  | .endStep =>
    modify fun g => { g with lasting := g.lasting.filter fun l =>
      !(l.duration == .untilYourNextEndStep && l.ctx.you == p) }
    announce .endStep
    if g.monarch == some p then inherent p (.draw .you 1)
    go
  | .cleanup =>
    cleanupStep
    noteChanges
    let acted ← checkSBA
    let g ← get
    if g.outcome.isSome then return
    if acted || !g.pending.isEmpty then
      set { g with upcoming := [.cleanup], stage := .settle p }
    else set { g with stage := .stepEnds }
  | s => announce s; go

/-- The player who takes the next turn: extra turns come first (500.7), then turn order goes on from
the last player who had a regular turn.  A player who is to skip a turn does so now (614.10). -/
@[cr "500.7" "614.10" "614.10a" "724.1b"]
def Game.whoIsNext (g : Game) : Nat → Game × PlayerId
  | 0 => (g, g.nextPlayer g.regularTurn)
  | fuel + 1 =>
    let extra := g.extraTurns.filter fun p => !(g.player p).lost
    let (g, p) := match extra with
      | p :: ps => ({ g with extraTurns := ps }, p)
      | [] => let p := g.nextPlayer g.regularTurn
        ({ g with extraTurns := [], regularTurn := p }, p)
    if (g.player p).skipTurns > 0 then
      (g.modifyPlayer p fun q => { q with skipTurns := q.skipTurns - 1 }).whoIsNext fuel
    else ({ g with extraNow := match extra with | _ :: ps => some (ps.length + 1) | [] => none }, p)

/-- Whose turn is next (500.7), and a clean slate for everything that is counted per turn. -/
@[cr "500.7" "102.1" "302.6" "800.4k" "800.4m" "305.2"]
def nextTurn (g : Game) : Game :=
  let spells := (g.player g.active).stats.spellsCast
  let last := g.regularTurn
  let rules := (g.keepTurns fun p => !(g.player p).lost).turnRules
  let (g, p) := g.whoIsNext 100
  -- what holds during this extra turn
  let now := rules.filter fun (k, _) => g.extraNow == some k
  -- players who have left and whose turn would have begun in between (800.4m)
  let absent := if g.regularTurn == last then [] else
    ((List.range g.numPlayers).map fun i => (last + 1 + i) % g.numPlayers).takeWhile (· != g.regularTurn)
      |>.filter fun q => (g.player q).lost
  -- someone may control this player during the turn (724.1)
  let control := (g.player p).nextController.bind fun c => if (g.player c).lost then none else some (p, c)
  let g := g.modifyPlayer p fun q => { q with
    nextController := none
    designations := if g.extraNow.isSome then q.designations.insert "began an extra turn" else q.designations }
  { g with
    lastTurnSpells := spells, control
    active := p, turn := g.turn + 1, step := .untap, upcoming := turnSteps
    stage := .stepBegins, combat := {}, damageLog := [], creaturesDied := 0, permanentsDied := 0
    uses := [], deeds := [], arrivals := [], attacks := [], acted := [], modesThisTurn := [], history := [], lastMemory := g.memory, memory := [], ignoring := []
    resolutions := [], typesPlayed := [], endingTurn := false
    players := g.players.map fun q => { q with stats := {} }
    objs := g.objs.map fun ob =>
      if ob.zone == .battlefield && ob.movedTo.isNone && ob.heldBy == p then { ob with sick := false }
      else ob
    turnRules := rules.filter fun (k, _) => g.extraNow.any (k < ·)
    clock := g.clock + now.length
    lasting := (g.lasting.filter fun l => !(l.duration == .untilYourNextTurn && (p :: absent).contains l.ctx.you)) ++
      now.mapIdx fun i (_, c, rule) => { id := g.clock + i, kind := .rule rule, ctx := c, timestamp := g.clock + i
                                         duration := .endOfTurn, turn := g.turn + 1 } }

/-- A step ends: unspent mana disappears, and the next step or turn begins. -/
@[cr "500.4" "500.5" "106.4" "106.4a" "703.4q" "511.2" "511.3" "500.9" "500.10" "500.11" "614.10b"]
def finishStep : M Unit := do
  if (← get).upcoming.isEmpty then
    -- whoever is about to begin a turn may skip it for some benefit
    for _ in List.range 20 do
      let g ← get
      let (_, p) := g.whoIsNext 100
      let e := g.env
      let mut skipped := false
      for (a, c, s) in e.g.statics e.v do
        if let .maySkipTurn eff := s then
          if c.you == p && !skipped then
            if ← yesNo p (.may a.key.obj) then
              skipped := true
              modify fun g => { g.modifyPlayer p fun q => { q with skipTurns := q.skipTurns + 1 } with
                atNextTurn := g.atNextTurn ++ [(c, eff)] }
      if !skipped then break
  modify fun g =>
    let keep (u : ManaUnit) : Bool :=
      (u.rider.untilEndOfTurn && g.step != .cleanup) ||
      (u.rider.untilEndOfCombat && g.step.isCombat && g.step != .endCombat)
    let g : Game := { g with players := g.players.map fun p => { p with mana := p.mana.filter keep } }
    let g : Game := if g.step == .endCombat then
        { g with combat := {}, lasting := g.lasting.filter (·.duration != .endOfCombat) }
      else g
    match g.upcoming with
    | s :: rest => { g with step := s, upcoming := rest, stage := .stepBegins }
    | [] => nextTurn g

/-! ## Priority -/

/-- The costs with which a face-down permanent can be turned face up: that of morph or disguise, and the
mana cost of a creature card that was manifested or cloaked. -/
@[cr "702.37e" "702.168d" "708.7" "701.40b" "701.40c" "701.40g" "701.58b" "701.58c"]
def Env.faceUpCosts (e : Env) (o : ObjId) : List (List Cost) :=
  let ob := e.g.obj o
  if !ob.faceDown then [] else
  let ob := e.g.current o
  let f := ob.copyOf.getD ob.printedFace
  (f.abilities.filterMap fun
    | .keyword k => if k.kind == .morph || k.kind == .disguise then some k.cost else none
    | _ => none) ++
  (if f.line.types.contains .creature &&
      (ob.designations.contains "manifested" || ob.designations.contains "cloaked") then
    (f.manaCost.map fun m => [.mana m]).toList else [])

/-- The ways to exile this card from hand with a special action: suspend, foretell, plot. -/
@[cr "116.2f" "116.2h" "116.2k" "702.62a" "702.62c" "702.143a" "702.170a" "702.170f"]
def Env.asides (e : Env) (p : PlayerId) (o : ObjId) :
    List (String × List Cost × List (CounterKind × Nat) × Option Permission) :=
  if (e.g.obj o).owner != p then [] else
  let zone := (e.g.obj o).zone
  let allowed (name : String) : Bool := zone == .hand || (e.g.statics e.v).any fun (_, c, s) => match s with
    | .asideFrom n z f => n == name && z == zone && c.you == p && (e.withCtx c).sat f o
    | _ => false
  (e.abilities o).filterMap fun a => match a.ability with
    | .static (.setAside name cost timing counters later) .. =>
      if !allowed name then none else
      let ok := match timing with
        | .whenCastable => e.canCast p o { zone := .hand, cost := .free }
        | .yourTurn => e.g.active == p
        | .sorcery => e.g.sorceryTiming p
      if ok then some (name, cost, counters, later) else none
    | _ => none

/-- Everything the player with priority may start to do.  Passing is always possible. -/
@[cr "117.1" "117.1a" "117.1b" "117.1c" "117.1d" "116.1" "116.2" "116.2a" "116.2b" "116.2c" "116.2d" "116.2e" "116.2g" "116.3" "104.3a"]
def Env.actions (e : Env) (p : PlayerId) : List Action :=
  let g := e.g
  let playable := (g.player p).hand ++ g.zone .graveyard ++ g.exile ++ g.command ++
    -- a card outside the game, if something lets its owner play it from there
    (if (e.g.statics e.v).any (fun (_, _, s) => match s with | .permission q => q.zone == .outside | _ => false) ||
        g.lasting.any (fun l => match l.kind with
          | .permission _ q | .permissionFor _ q => q.zone == .outside
          | _ => false) then (g.player p).outside else []) ++
    (g.players.toList.flatMap fun q => q.library.take 1)
  let plays := playable.flatMap fun o =>
    (e.permissions p o).zipIdx.filterMap fun (q, i) =>
      if e.canPlayLand p o q then some (Action.playLand o i)
      else if e.canCast p o q then some (.cast o i) else none
  let acts := (e.activatable p).map fun (i, _) => Action.activate i.key
  let ups := (e.visible .battlefield).filterMap fun o =>
    if e.controller o == p && !(e.faceUpCosts o).isEmpty then some (Action.turnFaceUp o) else none
  let asides := ((g.player p).hand ++ (g.player p).graveyard ++ (g.player p).library.take 1 ++
      g.exile).flatMap fun o =>
    (List.range (e.asides p o).length).map fun i => Action.setAside o i
  let doors := if !g.sorceryTiming p then [] else (e.visible .battlefield).flatMap fun o =>
    let ob := g.obj o
    if e.controller o != p || ob.card.layout != .room || ob.faceDown then [] else
    (if ob.designations.contains "left unlocked" then [] else [Action.unlock o false]) ++
      if ob.designations.contains "right unlocked" then [] else [.unlock o true]
  let stops := (g.lasting.filterMap fun l => l.stop.bind fun (w, _, group) =>
    if ((e.withCtx l.ctx).players w).contains p then some (Action.stopEffect group) else none).eraseDups
  let ignorable := (e.g.statics e.v).filterMap fun (_, c, s) => match s with
    | .ignorable _ w _ => if ((e.withCtx c).players w).contains p && !g.ignoring.contains (p, c.source)
        then some (Action.ignoreEffect c.source) else none
    | _ => none
  let tosses := ((g.player p).hand.filter fun o =>
    (e.abilities o).any fun a => a.ability matches .static .discardAnyTime ..).map Action.discardThis
  let friend := if g.sorceryTiming p && (g.player p).companion.isSome then [Action.companion] else []
  -- whoever controls another player can't make them concede (724.6)
  .pass :: plays ++ acts ++ ups ++ asides ++ doors ++ stops ++ ignorable ++ tosses ++ friend ++ if g.decider p == p then [.concede] else []

/-- The value of X in the cost of a special action is chosen just before it's paid (107.3d). -/
@[cr "107.3d"]
def askX (p : PlayerId) (o : ObjId) (cost : List Cost) : M Nat :=
  if cost.any fun | .mana m => m.hasX | _ => false then number p (.valueOfX o) 0 99 else pure 0

/-- Do what the player chose. -/
@[cr "116.2c" "116.2d" "116.2e" "116.2g" "702.139a" "702.139c" "702.139d" "702.37f" "702.168e" "116.2m" "709.5e" "116.2b" "702.37e" "708.7" "708.8" "104.3a" "116.2a" "116.2f" "116.2h" "116.2k" "701.40b" "701.40c"
     "701.58b" "701.58c" "702.62a" "702.143a" "702.143b" "702.170a" "702.170b" "702.170e" "702.37b"]
def perform (p : PlayerId) : Action → M Unit
  | .pass => return
  | .playLand o i => do
    let some q := ((← get).env.permissions p o)[i]? | illegal "no permission"
    playLand p o q
  | .cast o i => do
    let some q := ((← get).env.permissions p o)[i]? | illegal "no permission"
    let _ ← castSpell manaAct p o q
  | .activate k => do
    let some (i, a) := ((← get).env.activatable p).find? (·.1.key == k) | illegal "no such ability"
    if a.isMana then manaAct p k
    else let _ ← activateAbility manaAct p i a
  | .turnFaceUp o => do
    let e := (← get).env
    let some cost ← chooseOne p .whichCost ((e.faceUpCosts o).zipIdx.map fun (cs, i) => (.mode i, cs))
      | illegal "can't be turned face up"
    let x ← askX p o cost
    let _ ← payAll manaAct p { ctxFor e.g p o with cast := { x } } cost .other
    -- other abilities of the permanent may refer to X (702.37f, 702.168e)
    modify fun g => g.modifyObj o fun ob => { ob with cast := { ob.cast with x } }
    turnUp o
    if ((← get).obj o).faceDown then return
    -- megamorph is written as morph with `n := 1`
    if ((← get).env.chars o).keywords.any fun k => k.kind == .morph && k.n == 1 && k.cost == cost then
      putCounters p [o] .p1p1 1
    notice e [.turnedFaceUp o]
  | .setAside o i => do
    let e := (← get).env
    let some (name, cost, counters, later) := (e.asides p o)[i]? | illegal "not now"
    let x ← askX p o cost
    let _ ← payAll manaAct p { ctxFor e.g p o with cast := { x } } cost .other
    -- "suspend X": as many counters as X
    let counters := counters.map fun (k, n) => (k, if n == 0 then x else n)
    -- a foretold card is exiled face down, and its owner may look at it (702.143b)
    let hidden := if name == "foretold" then some [p] else none
    let r ← moveAll [{ obj := o, dest := .exile, counters, marks := [name], cause := .rule, by_ := some p, hidden }]
    if let (some q, [some n]) := (later, r) then
      addLasting (.permission [n] q) { you := p, source := n } .forever
    if let [some n] := r then
      let deed : List Deed := if name == "plotted" then [.plot] else if name == "foretold" then [.foretell]
        else []
      notice e (deed.map fun d => .did d p (some n) none 0 [])
  | .unlock o right => do
    let ob := (← get).obj o
    let f := if right then ob.card.back.getD {} else ob.card.front
    let some m := f.manaCost | illegal "no mana cost"
    let _ ← payAll manaAct p (ctxFor (← get) p o) [.mana m] .other
    unlockHalf p o right
  | .stopEffect group => do
    let g ← get
    let mine (l : Lasting) := l.stop.any (·.2.2 == group)
    let some l := g.lasting.find? mine | illegal "nothing to stop"
    let _ ← payAll manaAct p { l.ctx with you := p } ((l.stop.map (·.2.1)).getD []) .other
    modify fun g => { g with lasting := g.lasting.filter (!mine ·) }
  | .ignoreEffect o => do
    let e := (← get).env
    let some cost := (e.g.statics e.v).findSome? (fun (_, c, s) => match s with
        | .ignorable cost .. => if c.source == o then some cost else none
        | _ => none)
      | illegal "nothing to ignore"
    let _ ← payAll manaAct p (ctxFor e.g p o) cost .other
    modify fun g => { g with ignoring := g.ignoring ++ [(p, o)] }
  | .discardThis o => do
    let _ ← discardCards [o]
  | .companion => do
    let some o := ((← get).player p).companion | illegal "no companion"
    let _ ← payAll manaAct p (ctxFor (← get) p o) [.mana [.generic 3]] .other
    modify fun g => g.modifyPlayer p fun q => { q with companion := none }
    let _ ← moveAll [{ obj := o, dest := .hand, by_ := some p }]
  | .concede => playersLeave [p]

/-- While a special action is being taken, the top card of a library that changes isn't shown (401.5). -/
@[cr "401.5"]
def acting (m : M Unit) : M Unit := do
  modify fun g => { g with acting := true }
  m
  modify fun g => { g with acting := false }

/-- The player with priority acts or passes (117.3, 117.4).  After an action that player gets priority
again; when all players pass in succession the top of the stack resolves, or the step ends. -/
@[cr "724.6" "117.3" "117.3b" "117.3c" "117.3d" "117.4" "117.7" "405.5" "500.2" "601.2" "734.1"]
def takePriority (p : PlayerId) (passed : Nat) : M Unit := do
  let g ← get
  -- a player may concede even while somebody else makes their decisions (724.6)
  if g.decider p != p then
    if ← yesNo p .concede then
      playersLeave [p]
      modify fun g => if g.outcome.isSome then g else { g with stage := .settle (g.nextPlayer p) }
      return
  -- after a lot of actions, positions are compared in order to recognize loops (733.3)
  let now := if g.busy < 6 then none else some (g.snapshot (some (p, passed)))
  let worn := (now.map (g.exhausted p)).getD []
  let actions := (g.env.actions p).filter fun a => worn.isEmpty || !worn.contains (a.sight g.env)
  let some a ← chooseOne p .priority (actions.map fun a => (.action a, a)) | return
  if let some s := now then
    modify fun g' => { g' with choices := ((s, p, a.sight g.env) :: g'.choices).take 100 }
  match a with
  | .pass =>
    let g ← get
    if passed + 1 ≥ g.livingPlayers.length then
      set { g with stage := if g.stack.isEmpty then .stepEnds else .resolveTop }
    else set { g with stage := .priority (g.nextPlayer p) (passed + 1) }
  | a =>
    match ← attempt (acting (perform p a)) with
    | .ok _ =>
      modify fun g => { g with idle := 0, seen := [], busy := g.busy + 1 }
      modify fun g => if g.outcome.isSome then g else
        { g with stage := .settle (if (g.player p).lost then g.nextPlayer p else p) }
    -- an illegal action is undone, and the player may choose again
    | .error _ => return

/-- A player would receive priority (117.5): state-based actions are performed until there are none,
then triggered abilities are put on the stack, and this repeats until nothing happens. -/
@[cr "800.4j" "117.5" "704.3" "603.3b"]
def settle (next : PlayerId) : M Unit := do
  noteChanges
  checkTops
  if ← checkSBA then watchForLoop; return
  if (← get).outcome.isSome then return
  noticeStates
  let g ← get
  if g.endingTurn then set { g with pending := [], stage := .stepEnds, endingTurn := false }
  else if !g.pending.isEmpty then putPending
  else
    let next := if (g.player next).lost then g.nextPlayer next else next
    set { g with stage := .priority next 0 }
    -- with an empty stack, nothing goes on by itself
    if g.stack.isEmpty then modify fun g => { g with idle := 0, seen := [] } else watchForLoop

/-! ## Starting the game (103) -/

/-- Mulligans (103.5): each player who hasn't kept a hand decides, then those who mulligan do so
together. A player who keeps puts one card on the bottom for each mulligan taken. -/
@[cr "103.5" "103.5b" "103.5c" "800.6"]
def mulliganRound : M Bool := do
  let g ← get
  let undecided := g.apnap.filter fun p => !(g.player p).designations.contains "kept"
  let mut again : List PlayerId := []
  for p in undecided do
    -- some cards offer something else at this time (103.5b)
    for o in ((← get).player p).hand do
      for a in (← get).env.abilities o do
        if let .static (.whenMulligan eff) .. := a.ability then
          if ((← get).obj o).live && (← yesNo p (.may o)) then
            let _ ← execWith manaAct (ctxFor (← get) p o) eff
    let q := (← get).player p
    let m ← if q.mulligans < g.format.handSize then yesNo p .mulligan else pure false
    if m then again := again ++ [p]
    else
      -- in a multiplayer game the first mulligan is free
      let n := if g.numPlayers > 2 then q.mulligans - 1 else q.mulligans
      let os ← chooseObjects p .bottomCards q.hand n n
      let _ ← moveAll (os.map fun o => { obj := o, dest := .library, atBottom := true, cause := .rule })
      modify fun g => g.modifyPlayer p fun q => { q with designations := "kept" :: q.designations }
  for p in again do
    let hand := ((← get).player p).hand
    let _ ← moveAll (hand.map fun o => { obj := o, dest := .library, cause := .rule })
    shuffleLibrary p
    let _ ← draw p g.format.handSize
    modify fun g => g.modifyPlayer p fun q => { q with mulligans := q.mulligans + 1 }
  return !again.isEmpty

/-- Does a starting deck, together with any commanders, fulfill the condition of a companion? -/
@[cr "702.139a" "702.139b"]
def Env.fulfills (e : Env) (p : PlayerId) (d : DeckCond) : Bool :=
  let deck := (e.g.player p).library ++ e.g.command.filter fun o => (e.g.obj o).owner == p
  match d with
  | .each among f => deck.all fun o => !e.sat among o || e.sat f o
  | .differentNames among => ((deck.filter (e.sat among)).map e.chars).Pairwise fun a b => !a.sameName b
  | .extraCards n => deck.length ≥ (if e.g.format.commander then 100 else e.g.format.minDeck) + n
  | .sameType among =>
    let cs := (deck.filter (e.sat among)).map fun o => (e.chars o).types
    match cs with
    | [] => true
    | c :: cs => c.any fun t => cs.all (·.contains t)

/-- Players may reveal a companion they own from outside the game (103.2b). -/
@[cr "103.2b" "702.139a"]
def revealCompanions : M Unit := do
  let e := (← get).env
  for p in e.g.livingPlayers do
    let opts := (e.g.player p).outside.filter fun o => (e.abilities o).any fun a => match a.ability with
      | .static (.companion d) .. => e.fulfills p d
      | _ => false
    let os ← choose p .openingHand (opts.map fun o => (.object o, o)) 0 1
    modify fun g => g.learn (List.range g.numPlayers) os
    modify fun g => g.modifyPlayer p fun q => { q with companion := os.head? }

@[cr "103.1" "103.3" "103.4" "103.5" "103.6" "103.6a" "103.6b" "103.8" "607.2n" "607.2p" "903.6"]
def setupStage (n : Nat) : M Unit := do
  let g ← get
  match n with
  | 0 =>
    -- what is done before the game begins (607.2n, 607.2p)
    for q in g.livingPlayers do
      modify (·.learn [q] (g.player q).library)
      for o in (g.player q).library ++ g.command.filter fun o => (g.obj o).owner == q do
        for a in (← get).env.abilities o do
          match a.ability with
          | .static (.beforeShuffle eff) .. =>
            if (g.obj o).zone == .library then
              if ← yesNo q (.may o) then let _ ← execWith manaAct (ctxFor (← get) q o) eff
          | .static (.beforeGame c) .. =>
            if (g.obj o).zone == .command then
              let r ← chooseAs q c
              modify fun g => g.modifyObj o fun ob => { ob with chosenColor := r.color, chosenEarly := true }
          | _ => pure ()
    -- decide who goes first, and shuffle
    let some p ← (match g.first with | some p => pure (some p) | none => randomOne g.livingPlayers) | return
    modify fun g => { g with active := p, regularTurn := p, stage := .setup 1 }
    revealCompanions
    for q in g.livingPlayers do shuffleLibrary q
  | 1 =>
    for p in g.apnap do let _ ← draw p g.format.handSize
    modify fun g => { g with stage := .setup 2 }
  | 2 =>
    if !(← mulliganRound) then modify fun g => { g with stage := .setup 3 }
  | _ =>
    for p in g.apnap do
      let e := (← get).env
      let opts := (e.g.player p).hand.filter fun o =>
        (e.abilities o).any fun a => a.ability matches .static .beginOnBattlefield ..
      let os ← choose p .openingHand (opts.map fun o => (.object o, o)) 0 opts.length
      let _ ← moveAll (os.map fun o => { obj := o, dest := .battlefield, cause := .rule })
      -- other cards can be revealed (103.6b)
      for o in ((← get).player p).hand do
        for a in (← get).env.abilities o do
          if let .static (.revealOpening eff) .. := a.ability then
            if ← yesNo p (.may o) then
              reveal [o]
              let _ ← execWith manaAct (ctxFor (← get) p o) eff
    modify fun g => { g with
      turn := 1, step := .untap, upcoming := turnSteps, stage := .stepBegins
      pending := [], uses := [], memory := []
      players := g.players.map fun p => { p with stats := {} } }
    -- the rest of the effect that restarted the game (728.4)
    for (c, e) in (← get).beforeFirst do let _ ← exec c e
    modify fun g => { g with
      beforeFirst := []
      objs := g.objs.map fun ob => if ob.zone == .battlefield && ob.heldBy == g.active then
        { ob with sick := false } else ob }

/-- Give a player a card outside the game, as in a sideboard. -/
@[cr "108.3b" "400.11" "400.11a"]
def Game.addOutside (g : Game) (p : PlayerId) (card : Card) : Game :=
  let (g, id) := g.newObj fun id => { id, owner := p, controller := p, zone := .outside, card, timestamp := g.clock }
  g.modifyPlayer p fun q => { q with outside := q.outside ++ [id] }

/-! ## Restarting the game (728) -/

/-- Every card in a zone of the game, including those that are part of a merged or melded permanent. -/
def Game.cardsInPlay (g : Game) : List ObjId :=
  let zones := g.battlefield ++ g.stack ++ g.exile ++ g.command ++
    g.players.toList.flatMap fun p => p.library ++ p.hand ++ p.graveyard
  (zones ++ zones.flatMap fun o => (g.obj o).components).eraseDups.filter fun o =>
    (g.obj o).kind == .card && !(g.obj o).card.front.line.types.contains .dungeon

/-- The new game after a restart.  Nobody has won, lost or drawn the old one.  All cards that took part in it
are in their owners' decks, except those that the effect leaves out: they are in exile. -/
@[cr "104.6" "728.1" "728.1a" "728.2" "728.3" "728.4" "728.5" "728.5a"]
def Game.restarted (g : Game) (without : List ObjId) (c : Ctx) (eff : Effect) : Game :=
  let fresh : Game := {
    format := g.format, oracle := g.oracle, first := some c.you
    players := g.players.map fun p =>
      { life := p.startingLife, startingLife := p.startingLife, lost := p.lost } }
  let playing (o : ObjId) : Bool := !(g.player (g.obj o).owner).lost
  let fresh := g.players.toList.zipIdx.foldl (init := fresh) fun f (p, i) =>
    p.outside.foldl (init := f) fun f o => f.addOutside i (g.obj o).card
  let (fresh, kept) := (g.cardsInPlay.filter playing).foldl (init := (fresh, [])) fun (f, kept) o =>
    let ob := g.obj o
    let zone : ZoneKind := if without.contains o then .exile else if ob.isCommander then .command else .library
    let (f, new) := f.newObj fun id =>
      { id, owner := ob.owner, controller := ob.owner, zone, card := ob.card, isCommander := ob.isCommander
        origin := ob.origin, timestamp := f.clock }
    (f, if without.contains o then kept ++ [new] else kept)
  { fresh with beforeFirst := [({ you := c.you, source := fresh.objs.size, it := kept }, eff)] }

/-! ## Playing -/

/-- One small step of the game. -/
@[cr "500.1" "500.2" "608.1"]
def advance : M Unit := do
  let g ← get
  if g.outcome.isSome then set { g with stage := .over } else
  if let some (.restart without c e) := g.request then set (g.restarted without c e) else
  match g.stage with
  | .setup n => setupStage n
  | .stepBegins => beginStep
  | .settle p => settle p
  | .priority p passed => takePriority p passed
  | .resolveTop => do
    resolveTop
    modify fun g => if g.outcome.isSome then g else
      { g with stage := .settle (if (g.player g.active).lost then g.nextPlayer g.active else g.active) }
  | .stepEnds => finishStep
  | .over => return

/-- The decision tree of one small step. -/
def Game.tick (g : Game) : Prog Game (Except Stop Game) :=
  Prog.bind (advance g).run fun
    | .ok (_, g') => .pure (.ok g')
    | .error e => .pure (.error e)

/-- `g'` can follow `g` after one small step, for some legal decisions. -/
def Game.Next (g g' : Game) : Prop := Prog.Reaches g.tick (.ok g')

/-- Positions that can arise from `g`. -/
inductive Game.Reachable (g : Game) : Game → Prop where
  | refl : Reachable g g
  | tick {g₁ g₂ : Game} : Reachable g g₁ → g₁.Next g₂ → Reachable g g₂

/-- Play up to `fuel` small steps against an agent. -/
def Game.play {τ : Type} (agent : Prog.Agent Game τ) : Nat → Game → τ → Except Stop Game × τ
  | 0, g, t => (.ok g, t)
  | fuel + 1, g, t =>
    if g.stage == .over then (.ok g, t) else
    match g.tick.run agent t with
    | (.ok g', t') => play agent fuel g' t'
    | (.error e, t') => (.error e, t')

/-- A game about to begin, with a deck (and perhaps a commander) for each player (103). -/
@[cr "702.124b" "103.2c" "103.3" "103.4" "103.4c" "100.2" "108.3" "401.1" "903.3" "903.6" "903.7"]
def Game.start (decks : List (List Card × List Card)) (format : Format := {})
    (sideboards : List (List Card) := []) : Game :=
  let life : Int := if format.commander then 40 else format.startingLife
  let g : Game := { format, players := (decks.map fun _ =>
    ({ life, startingLife := life } : Player)).toArray }
  let g := sideboards.zipIdx.foldl (init := g) fun g (cards, p) => cards.foldl (·.addOutside p ·) g
  decks.zipIdx.foldl (init := g) fun g ((deck, commanders), p) =>
    let add (zone : ZoneKind) (isCommander : Bool) (g : Game) (card : Card) : Game :=
      (g.newObj fun id => { id, owner := p, controller := p, zone, card, isCommander
                            timestamp := g.clock }).1
    commanders.foldl (add .command true) (deck.foldl (add .library false) g)

end MTG
