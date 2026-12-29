import MTG.Cast
import MTG.Dungeons

/-!
# Carrying out instructions

`execWith` is the meaning of the card language: it carries out one instruction and returns the
context in which the next one is read ("it", "that much").  It is defined by recursion on the
instruction, so it always finishes.
-/

namespace MTG

open M

/-! ## Losing, winning, leaving -/

/-- Players leave the game: everything they own goes with them (800.4a), and the game is over when at
most one player is left. -/
@[cr "726.4" "727.4" "104.2" "104.2a" "104.3" "104.4a" "800.4" "800.4a" "800.4d" "104.5"]
def playersLeave (ps : List PlayerId) : M Unit := do
  if ps.isEmpty then return
  let e := (← get).env
  notice e (ps.map .lostGame)
  modify fun g =>
    let owned := (g.battlefield ++ g.stack ++ g.exile ++ g.command).filter fun o =>
      ps.contains (g.obj o).owner || (ps.contains (g.obj o).controller && g.stack.contains o)
    let g := owned.foldl (init := g) fun g o =>
      (g.removeFromZone o (g.obj o).owner (g.obj o).zone).modifyObj o fun ob =>
        { ob with zone := .outside, lki := some (e.chars o) }
    let g := ps.foldl (init := g) fun g p => g.modifyPlayer p fun q => { q with lost := true }
    -- effects that give a leaving player control of something end (800.4a)
    let g := g.keepTurns (!ps.contains ·)
    let g := { g with
      lasting := g.lasting.filter fun l => !(ps.contains l.ctx.you && match l.kind with
        | .modify _ ms => ms.any fun | .control _ => true | _ => false
        | _ => false)
      pending := g.pending.filter fun t => !ps.contains t.ctx.you
      monarch := if g.monarch.any ps.contains then
          some (if ps.contains g.active then g.nextPlayer g.active else g.active) else g.monarch }
    -- so does the initiative (727.4)
    let g := if ps.any fun p => (g.player p).designations.contains "initiative" then
        g.modifyPlayer (if ps.contains g.active then g.nextPlayer g.active else g.active) fun q =>
          { q with designations := "initiative" :: q.designations }
      else g
    match g.livingPlayers with
    | [] => { g with outcome := some .draw, stage := .over }
    | [p] => if g.numPlayers > 1 then { g with outcome := some (.winner p), stage := .over } else g
    | _ => g

@[cr "104.3b" "104.3e" "101.2"]
def loseGame (ps : List PlayerId) : M Unit := do
  let e := (← get).env
  playersLeave (ps.filter fun p => !(e.g.player p).lost && !e.playerHas p .cantLose)

/-- Some players win and some lose at the same moment: whoever does both loses (104.3f). -/
@[cr "104.3f"]
def winAndLose (winners losers : List PlayerId) (win : PlayerId → M Unit) : M Unit := do
  let e := (← get).env
  loseGame losers
  for p in winners do
    if !losers.contains p || e.playerHas p .cantLose then
      if (← get).outcome.isNone then win p

@[cr "104.2b" "101.2"]
def winGame (p : PlayerId) : M Unit := do
  let e := (← get).env
  if !e.playerHas p .cantWin && !(e.g.player p).lost then
    modify fun g => { g with outcome := some (.winner p), stage := .over }

/-! ## Helpers -/

namespace Ctx

/-- Fix what "it" and the targets mean before the current effect finishes, so that a delayed ability
can still find objects that this effect moved. -/
@[cr "603.7c" "603.7d" "603.7e" "400.7j"]
def settle (c : Ctx) (g : Game) : Ctx :=
  let e : Env := { g, v := {}, c }
  let f := e.follow
  { c with
    it := c.it.map f
    current := c.current.map f
    notes := c.notes.map fun (i, os) => (i, os.map f)
    targets := c.targets.map (·.map fun | .object o => .object (f o) | t => t)
    began := g.clock }

end Ctx

/-- Amounts in a continuous effect from a resolving spell are computed once (608.2h, 611.2). -/
@[cr "608.2h" "611.2"]
def Mod.freeze (e : Env) : Mod → Mod
  | .modPT p t => .modPT (.lit (e.amount p)) (.lit (e.amount t))
  | .setPT p t => .setPT (p.map fun a => .lit (e.amount a)) (t.map fun a => .lit (e.amount a))
  | m => m

/-- Abilities of emblems function in the command zone (114.4). -/
@[cr "114.4" "113.6p"]
def Ability.inCommandZone : Ability → Ability
  | .static s c _ => .static s c [.command]
  | .triggered t => .triggered { t with zones := [.command] }
  | .activated a => .activated { a with zone := .command }
  | a => a

def addLasting (kind : LastingKind) (c : Ctx) (duration : Duration) : M Unit :=
  modify fun g => { g with
    clock := g.clock + 1
    lasting := g.lasting ++ [{
      id := g.clock, kind, ctx := c.settle g, timestamp := g.clock, duration, turn := g.turn }] }

/-- Cipher: you may exile the card encoded on a creature you control; when that creature deals combat
damage to a player, you may cast a copy of the card. -/
@[cr "702.99a" "702.99b" "702.99c"]
def chooseCipher (you : PlayerId) (o : ObjId) : M Bool := do
  let e := (← get).env
  let mine := (e.visible .battlefield).filter fun x => e.controller x == you && (e.chars x).isCreature
  match ← choose you (.may o) (mine.map fun x => (.object x, x)) 0 1 with
  | [x] =>
    let r ← moveAll [{ obj := o, dest := .exile }]
    addLasting (.trigger (.dealsDamage (.is (.noted 0)) none (some .each) (some true))
        (Body.of (.castCopy .it)) false)
      { you, source := o, it := r.filterMap id, notes := [(0, [x])] } .forever
    return true
  | _ => return false

/-- Where a resolving or countered spell goes when it leaves the stack without becoming a permanent. -/
@[cr "702.50a" "702.50b" "702.88a" "702.88b" "702.192a" "608.2n" "702.27a" "702.34a" "716.3d" "721.3d" "701.6a"]
def leaveStack (o : ObjId) (resolved : Bool) (dest : ZoneKind := .graveyard) : M Unit := do
  let g ← get
  let ob := g.obj o
  if !ob.live then return
  let has (k : KeywordKind) := resolved && (g.env.chars o).hasKeyword k
  let you := ob.controller
  -- paradigm: the first spell with this name that you control, which may be a copy, makes copies of itself
  if has .paradigm then
    let mark := s!"paradigm: {(g.env.chars o).name}"
    if !(g.player you).designations.contains mark then
      modify fun g => g.modifyPlayer you fun p => { p with designations := mark :: p.designations }
      addLasting (.trigger (.begins .main1 .you) (Body.of (.castCopy .self)) false) { you, source := o } .forever
  if ob.kind != .card then cease o else
  -- epic: a copy at each of your upkeeps, and no more spells
  if has .epic then
    addLasting (.trigger (.begins .upkeep .you) (Body.of (.copySpell .self 1)) false)
      { you, source := o } .forever
    addLasting (.player [you] (.cantCast .any)) { you, source := o } .forever
  if has .rebound && ob.cast.zone == some .hand then
    let r ← moveAll [{ obj := o, dest := .exile }]
    addLasting (.trigger (.begins .upkeep .you) (Body.of (.castFree (.ref .it) 1)) true)
      { you, source := o, it := r.filterMap id } .forever
  else if has .paradigm then
    let _ ← moveAll [{ obj := o, dest := .exile }]
  else if ← andThen (has .cipher) (chooseCipher you o) then return
  else
  if ob.cast.exileAfter then
    let _ ← moveAll [{ obj := o, dest := .exile }]
  else if resolved && ob.cast.tags.contains "buyback" then
    let _ ← moveAll [{ obj := o, dest := .hand }]
  else if resolved && ob.back && ob.card.layout == .adventure then
    let r ← moveAll [{ obj := o, dest := .exile }]
    addLasting (.permission (r.filterMap id) { zone := .exile, frontOnly := true })
      { you := ob.controller, source := o }
      .forever
  else if resolved && ob.back && ob.card.layout == .omen then
    let _ ← moveAll [{ obj := o, dest := .library, shuffle := true }]
  else
    let _ ← moveAll [{ obj := o, dest, cause := if resolved then .resolve else .effect }]

/-- Counter spells and abilities (701.6). -/
@[cr "701.6" "701.6a" "701.6b" "101.2" "603.10e"]
def counterObjs (os : List ObjId) (by_ : PlayerId := 0) (dest : ZoneKind := .graveyard) : M (List ObjId) := do
  let e := (← get).env
  let os := os.filter fun o => (e.g.obj o).live && (e.g.obj o).zone == .stack
    && !(e.chars o).quality .cantBeCountered
  for o in os do leaveStack o false dest
  notice e (os.map fun o => .did .counter by_ (some o) none 0 [])
  return os

@[cr "106.6a" "106.12b" "106.3" "106.4" "106.5" "106.7" "605.3b" "605.5"]
def addMana (who : PlayerId) (c : Ctx) (ms : List ManaType) (rider : ManaRider) : M Nat := do
  let e := (← get).env
  -- a permanent that is tapped for mana may produce more (106.12b); all of it gets the riders (106.6a)
  let more := if !c.tappedForMana || ms.isEmpty then [] else e.waiting.filterMap fun w => match w.r with
    | .mana ws f ch =>
      let ew := e.withCtx w.c
      if (ew.players ws).contains who && ew.sat f c.source then some (w.c.source, ch) else none
    | _ => none
  let n ← applyChanges who ms.length more
  let ms := (List.range n).map fun i => ms[i % ms.length]?.getD .colorless
  let snow := (e.chars c.source).supertypes.contains .snow
  modify fun g => g.modifyPlayer who fun p => { p with
    mana := p.mana ++ ms.map fun m => { type := m, source := some c.source, snow, rider } }
  return n

/-- The mana that a symbol stands for when it's added rather than paid. -/
@[cr "106.8" "106.9" "106.10"]
def manaOfSymbol (who : PlayerId) (src : ObjId) (s : ManaSymbol) : M (List ManaType) := do
  let pick (opts : List (Choice × List ManaType)) : M (List ManaType) :=
    return (← chooseOne who (.choose src) opts).getD []
  let col (c : Color) : Choice × List ManaType := (.color c, [.color c])
  match s with
  | .colored c | .phyrexian c => return [.color c]
  | .colorless => return [.colorless]
  | .generic n => return List.replicate n .colorless
  | .hybrid a b | .hybridPhyrexian a b => pick [col a, col b]
  | .monoHybrid n c => pick [col c, (.label "generic", List.replicate n .colorless)]
  | .colorlessHybrid c => pick [col c, (.mana .colorless, [.colorless])]
  | _ => return []

/-! ## Dice and coins (705, 706) -/

/-- The result of a die roll whose natural result is `n`: first effects that reroll it, then effects that
add to it or subtract from it. -/
@[cr "706.2" "706.2a" "706.2b" "706.4"]
def dieResult (act : ManaActivator) (who : PlayerId) (src sides : Nat) (n : Nat) : M Int := do
  let qs := (← get).env.playerQualities who
  let agrees (c : Ctx) (cost : List Cost) : M Bool := do
    if !(← yesNo who (.optionalCost "change the die roll")) then return false
    match ← attempt (payAll act who { c with you := who } cost .other) with
    | .ok _ => return true
    | .error _ => return false
  let mut n : Int := n
  for (q, c) in qs do
    if let .mayReroll cost := q then
      if ← agrees c cost then n := (← ask (.random (sides - 1))).val + 1
  for (q, c) in qs do
    if let .dieModifier k cost := q then
      let yes ← match cost with
        | none => pure true
        | some cost => agrees c cost
      if yes then n := n + k
  let _ := src
  return n

/-- Roll dice, leaving out the lowest `ignore` of them, which count as never rolled (706.6). -/
@[cr "706.1" "706.1a" "706.6"]
def rollDice (act : ManaActivator) (who : PlayerId) (src n sides ignore : Nat) :
    M (List (Nat × Int)) := do
  let mut rolls : List Nat := []
  for _ in List.range n do rolls := rolls ++ [(← ask (.random (sides - 1))).val + 1]
  for _ in List.range ignore do
    if let some low := rolls.min? then rolls := rolls.erase low
  let mut out : List (Nat × Int) := []
  for r in rolls do out := out ++ [(sides, ← dieResult act who src sides r)]
  notice (← get).env (out.map fun r => .did .rollDie who none none r.2 [])
  return out

/-- Flip a coin (705).  Effects may say who wins the flip, whatever the coin shows (705.3). -/
@[cr "705.1" "705.2" "705.3"]
def flipCoin (who : PlayerId) : M Bool := do
  let heads := (← ask (.random 1)).val == 1
  let won := heads || (← get).env.playerHas who .winsFlips
  notice (← get).env [.did (if won then .winFlip else .loseFlip) who none none 0 []]
  return won

/-- Flip coins without anybody winning or losing; how many come up heads? -/
@[cr "705.2" "705.3"]
def countHeads (who : PlayerId) (n : Nat) : M Nat := do
  let mut heads := 0
  for _ in List.range n do
    let up := (← ask (.random 1)).val == 1
    if up || (← get).env.playerHas who .winsFlips then heads := heads + 1
  return heads

/-- Make it night or day.  If the other designation is lost by that, abilities may trigger (732.1a). -/
@[cr "732.1" "732.1a"]
def setNight (night : Bool) : M Unit := do
  let g ← get
  set { g with night := some night }
  if g.night == some !night then notice g.env [.dayNight night]

/-- Put cards from the top of a library somewhere; `pos` says how the ones going to the library are
arranged. -/
def arrange (owner : PlayerId) (os : List ObjId) (pos : LibraryPos) : M (List Move) := do
  match pos with
  | .top =>
    -- the last card moved ends up on top
    return (← order owner .orderCards (os.map fun o => (.object o, o))).reverse.map fun o =>
      { obj := o, dest := .library }
  | .bottom =>
    return (← order owner .orderCards (os.map fun o => (.object o, o))).map fun o =>
      { obj := o, dest := .library, atBottom := true }
  | .bottomRandom => return (← randomOrder os).map fun o =>
      { obj := o, dest := .library, atBottom := true, blind := os.length ≥ 2 }
  | .shuffled => return os.map fun o => { obj := o, dest := .library, shuffle := true }
  | .nth n => return os.map fun o => { obj := o, dest := .library, nth := some n }
  | .ownersChoice => os.mapM fun o => do
      let top ← choose owner .orderCards [(.label "top", true), (.label "bottom", false)] 1 1
      return { obj := o, dest := .library, atBottom := !top.headD true }

/-- The rest of the current phase, and what comes after it. -/
def splitPhase (step : Step) (upcoming : List Step) : List Step × List Step :=
  if step.isCombat then (upcoming.takeWhile (·.isCombat), upcoming.dropWhile (·.isCombat))
  else ([], upcoming)

def combatPhase : List Step :=
  [.beginCombat, .declareAttackers, .declareBlockers, .combatDamage, .endCombat]

/-- End the turn (725.1): exile everything on the stack, remove everything from combat, and go to the
cleanup step. -/
@[cr "725.1" "725.1a" "725.1b" "725.1c" "725.1d"]
def endTheTurn : M Unit := do
  modify fun g => { g with pending := [] }
  let g ← get
  for o in g.stack do
    if (g.obj o).kind == .card then
      let _ ← moveAll [{ obj := o, dest := .exile }]
    else cease o
  modify fun g => { g with combat := {}, upcoming := [.cleanup], endingTurn := true }

/-- End the combat phase (725.2). -/
@[cr "725.2" "725.2a" "725.2b" "725.2d" "725.2e" "725.2g"]
def endCombatPhase : M Unit := do
  let g ← get
  if !g.step.isCombat then return
  modify fun g => { g with pending := [] }
  for o in g.stack do
    if (g.obj o).kind == .card then
      let _ ← moveAll [{ obj := o, dest := .exile }]
    else cease o
  let later := (splitPhase g.step g.upcoming).2
  modify fun g => { g with
    combat := {}, upcoming := later, endingTurn := true
    lasting := g.lasting.filter (·.duration != .endOfCombat) }

/-! ## Rooms, pairs, merged permanents, dungeons -/

/-- Unlock a door of a Room. -/
@[cr "709.5f" "709.5h" "709.5i" "709.5j"]
def unlockHalf (p : PlayerId) (o : ObjId) (right : Bool) : M Unit := do
  let e := (← get).env
  let ds := (e.g.obj o).designations
  let tag (r : Bool) := if r then "right unlocked" else "left unlocked"
  if (e.g.obj o).card.layout != .room || ds.contains (tag right) then return
  modify fun g => g.modifyObj o fun ob => { ob with designations := tag right :: ob.designations }
  notice e [.unlocked p o right (ds.contains (tag !right))]

/-- Can these two creatures become paired? -/
@[cr "702.95c" "702.95d"]
def Env.canPair (e : Env) (who : PlayerId) (a b : ObjId) : Bool :=
  a != b && [a, b].all fun o => let ob := e.g.obj o
    ob.live && ob.zone == .battlefield && !ob.phasedOut && ob.pairedWith.isNone &&
      (e.chars o).isCreature && e.controller o == who

/-- A mutating creature spell merges with its target (702.140c). -/
@[cr "702.140c" "702.140d" "702.140e" "702.140f" "731.2d" "731.2e" "731.1" "731.2" "731.2a" "731.2b" "731.2c"]
def merge (who : PlayerId) (spell target : ObjId) : M Unit := do
  let e := (← get).env
  let top ← choose who (.choose spell) [(.label "on top", true), (.label "on the bottom", false)] 1 1
  let onTop := top.headD true
  let new := (e.g.current spell).copiable
  modify fun g =>
    let g := g.removeFromZone spell (g.obj spell).owner .stack
    let g := g.modifyObj spell fun ob => { ob with
      movedTo := some target, lki := some (e.chars spell), kind := if ob.kind == .copy then .token else ob.kind }
    let g := g.modifyObj target fun ob =>
      let pile := if ob.pile.isEmpty then [target] else ob.pile
      { ob with
        ownCopy := if ob.pile.isEmpty then ob.copyOf else ob.ownCopy
        pile := if onTop then spell :: pile else pile ++ [spell]
        faceDown := ob.faceDown && !onTop
        under := if ob.faceDown && !onTop then ob.under ++ new.abilities else []
        components := ob.components ++ [spell] }
    g.remerge target
  notice e [.mutated target]

/-- Put the venture marker of a dungeon into a room, whose ability triggers. -/
@[cr "309.4c" "309.5"]
def enterRoom (p : PlayerId) (o : ObjId) (d : Dungeon) (i : Nat) : M Unit := do
  let some r := d.rooms[i]? | return
  modify fun g =>
    let g := g.modifyObj o fun ob => { ob with room := i }
    { g with pending := g.pending ++
      [{ body := r.body, ctx := { you := p, source := o }, key := { obj := o, index := i } }] }

/-- Remove a dungeon card from the game, completing the dungeon. -/
@[cr "309.7" "704.5t" "309.6"]
def completeDungeon (o : ObjId) : M Unit := do
  let ob := (← get).obj o
  cease o
  modify fun g => g.modifyPlayer ob.owner fun q => { q with
    designations := (["completed a dungeon", s!"completed {ob.card.name}"] ++ q.designations).eraseDups }

/-- Venture into the dungeon (701.49).  `into` names a dungeon to start if there isn't one in progress. -/
@[cr "701.49a" "701.49b" "701.49c" "701.49d" "309.3" "309.4a" "309.5a" "309.5b"]
def ventureInto (p : PlayerId) (into : Option String) : M Unit := do
  let g ← get
  let start : M Unit := do
    let ds := Dungeon.all.filter fun d => match into with
      | some n => d.name == n
      | none => d.name != Dungeon.undercity.name
    let some d ← chooseOne p (.choose g.objs.size) (ds.map fun d => (.label d.name, d)) | return
    let (g, o) := (← get).newObj fun id =>
      { id, owner := p, controller := p, zone := .command, card := d.card, timestamp := id }
    set g
    enterRoom p o d 0
  let mine := g.command.find? fun o => (g.obj o).owner == p && (Dungeon.ofCard (g.obj o).card).isSome
  match mine.bind fun o => (Dungeon.ofCard (g.obj o).card).map (o, ·) with
  | none => start
  | some (o, d) =>
    let next := ((d.rooms[(g.obj o).room]?).map (·.next)).getD []
    match ← chooseOne p (.choose o) (next.filterMap fun i =>
        (d.rooms[i]?).map fun r => (.label r.name, i)) with
    | some i => enterRoom p o d i
    | none => completeDungeon o; start

/-- These players look at cards.  When several cards of a library are looked at, the others can't tell which
of them is which any more. -/
@[cr "701.20e"]
def lookAt (ps : List PlayerId) (os : List ObjId) : M Unit := modify fun g =>
  let inLibrary := os.filter fun o => (g.obj o).zone == .library
  (if inLibrary.length ≥ 2 then g.forget ps inLibrary else g).learn ps os

/-- Everyone sees these cards. -/
@[cr "701.20a"]
def reveal (os : List ObjId) : M Unit := modify fun g => g.learn (List.range g.numPlayers) os

/-- Look at the top cards of a library: some go to the bottom or graveyard, the rest go back on top in
any order. -/
@[cr "701.22" "701.22a" "701.22b" "701.25" "701.25a" "701.25b" "701.25c"]
def scryOrSurveil (who : PlayerId) (n : Nat) (surveil : Bool) (of : PlayerId := who) : M Unit := do
  let g ← get
  let top := (g.player of).library.take n
  if n == 0 then return
  lookAt [who] top
  let away ← choose who (if surveil then .surveilGraveyard else .scryBottom)
    (top.map fun o => (.object o, o)) 0 top.length
  let keep := top.filter (!away.contains ·)
  let keep ← order who .orderCards (keep.map fun o => (.object o, o))
  modify fun g => g.modifyPlayer of fun p => { p with
    library := if surveil then keep ++ away ++ p.library.drop top.length
      else keep ++ p.library.drop top.length ++ away }
  let e := (← get).env
  if surveil then
    let _ ← moveAll (away.map fun o => { obj := o, dest := .graveyard })
  if who == of then notice e [if surveil then .surveiled who else .scried who]

/-! ## The interpreter -/

/-- What the creature was attacking that was returned to hand to pay for this.  What a spell cast with sneak
does is free to attack anything; only the permanent it becomes isn't (`itself`, 702.190b). -/
def replacedAttack (g : Game) (c : Ctx) (itself : Bool) : Option Defender :=
  if c.cast.tags.contains "sneak" && !itself then none
  else (g.combat.departed.find? fun a => c.cast.paid.contains a.obj).map (·.defender)

/-- What a creature "put onto the battlefield attacking" may be attacking: what the creature that was
returned to hand to pay for it was attacking (702.49c, 702.190b), the player that the effect names, or else
anything that its controller's creatures could attack (508.4). -/
@[cr "506.3a" "506.3b" "506.3c" "508.4b" "506.4d" "508.4" "508.4a" "702.49c" "702.190b"]
def attackPlaces (c : Ctx) (itself : Bool := false) : M (List Defender) := do
  let g ← get
  -- nothing can start attacking outside combat, or for anyone but the active player (506.3b, 506.3c)
  if !g.step.isCombat || c.you != g.active then return []
  return match replacedAttack g c itself, c.currentPlayer with
    | some d, _ => [d]
    | none, some p => [.player p]
    | none, none => g.env.defenders c.you

/-- Did nothing say what a creature that enters attacking is attacking? -/
def attackIsFree (g : Game) (c : Ctx) : Bool :=
  (replacedAttack g c false).isNone && c.currentPlayer.isNone

/-- Create a copy of a card outside the game, which the player may cast.  A copy of a split card has both
halves, and either can be cast (709.3c). -/
@[cr "707.12" "707.13" "707.14" "709.3c"]
def offerCopy (act : ManaActivator) (c : Ctx) (card : Card) (free : Bool) : M Ctx := do
  let (g, copy) := (← get).newObj fun id =>
    { id, kind := .copy, owner := c.you, controller := c.you, zone := .exile, card, timestamp := (id : Nat) }
  set g
  let ways := g.env.waysToCast c.you copy { zone := .exile, cost := if free then .free else .normal }
  let mut done : List ObjId := []
  if ← andThen (!ways.isEmpty) (yesNo c.you (.may copy)) then
    if let some q ← chooseWay c.you copy ways then
      match ← attempt (castSpell act c.you copy q) with
      | .ok s => done := [s]
      | .error _ => pure ()
  if done.isEmpty then cease copy
  return { c with it := done, num := done.length }

/-- The rules text of an object, with the text-changing effects that apply to it. -/
@[cr "612.5"]
def _root_.MTG.Game.textOf (g : Game) (o : ObjId) : List Ability :=
  g.lasting.foldl (init := (g.current o).copiable.abilities) fun as l => match l.kind with
    | .modify os ms => if !os.contains o then as else ms.foldl (init := as) fun as m => match m with
      | .reword r => as.map (·.reword r)
      | .rulesText new => new
      | _ => as
    | _ => as

/-- One player searches their library for up to `n` cards that match.  Something may make them search only
its top cards, or let somebody else make their choices. -/
@[cr "701.23" "701.23a" "701.23b" "701.23d" "701.23e" "701.23f" "701.23h" "701.23i" "724.2"]
def lookFor (e : Env) (p : PlayerId) (f : Filter) (n : Nat) (already : List ObjId) : M (List ObjId) := do
  let qs := e.playerQualities p
  let lib := (e.g.player p).library
  let lib := qs.foldl (init := lib) fun l (q, _) => match q with | .searchesTop k => l.take k | _ => l
  let who := (qs.findSome? fun (q, c) => if q == .controlledWhileSearching then some c.you else none).getD p
  lookAt [p, who].eraseDups lib
  let opts := lib.filter fun o => e.sat f o && !already.contains o
  -- cards with a stated quality needn't be found, but "a card" must be (701.23b, 701.23d)
  let lo := if f matches .any then min n opts.length else 0
  let os ← choose who .search (opts.map fun o => (.object o, o)) lo n
  -- effects that look for a certain kind of card have it revealed
  if !(f matches .any) then reveal os
  return os

/-- The player chooses up to `n` of these cards that all have different names; a card without a name has none in
common with anything, but it can't be shown to differ either.  Having found the first, they go on until there
are enough. -/
@[cr "201.2b" "701.23b" "701.23h"]
def pickDifferent (e : Env) (p : PlayerId) (opts : List ObjId) (n : Nat) : M (List ObjId) := do
  let mut opts := opts
  let mut mine : List ObjId := []
  let different (os : List ObjId) : Nat := (os.foldl (init := ([] : List Chars)) fun seen o =>
    let ch := e.chars o
    if ch.names.isEmpty || seen.any ch.sameName then seen else ch :: seen).length
  if different opts ≥ n then
    for i in List.range n do
      let some o := (← choose p .search (opts.map fun o => (.object o, o)) (min i 1) 1).head? | break
      mine := mine ++ [o]
      opts := opts.filter fun x => !(e.chars x).names.isEmpty && !(e.chars x).sameName (e.chars o)
  return mine

/-- An object became another one, and what refers to it follows it there (400.7c, 400.7k). -/
@[cr "400.7c" "400.7k"]
def _root_.MTG.Game.rename (g : Game) (old new : ObjId) : Game :=
  let one (o : ObjId) := if o == old then new else o
  let target : Target → Target
    | .object o => .object (one o)
    | t => t
  let ctx (c : Ctx) : Ctx := { c with
    it := c.it.map one, targets := c.targets.map (·.map target)
    notes := c.notes.map fun (i, os) => (i, os.map one)
    event := { c.event with object := c.event.object.map one, newObject := c.event.newObject.map one
                            source := c.event.source.map one } }
  { g with
    lasting := g.lasting.map fun l => { l with ctx := ctx l.ctx }
    pending := g.pending.map fun t => { t with ctx := ctx t.ctx }
    objs := g.stack.foldl (init := g.objs) fun a s => a.modify s fun ob =>
      { ob with text := ob.text.map fun t => { t with ctx := ctx t.ctx } } }

/-- The player attacked by, or defending against, this attacker (508.5). -/
@[cr "508.5" "508.5a" "310.9d"]
def Env.defendingPlayer (e : Env) (d : Defender) : PlayerId :=
  match d with
  | .player p => p
  | .object o => if (e.chars o).hasType .battle then ((e.g.obj o).chosenPlayer).getD (e.controller o)
      else e.controller o

/-- Attackers that become blocked take the rest of their band with them (702.22h, 702.22i).  Nothing
happens to what is blocked already. -/
@[cr "702.22h" "702.22i" "509.1h"]
def becomeBlocked (as : List ObjId) (blocker : Option ObjId) : M Unit := do
  let e := (← get).env
  let hit := e.g.combat.attackers.filter fun a => as.contains a.obj
  let band := e.g.combat.attackers.filter fun a => as.contains a.obj ||
    a.band.isSome && hit.any (·.band == a.band)
  let block (a : Attacker) : Attacker :=
    { a with blocked := true, blockers := (a.blockers ++ blocker.toList).eraseDups }
  modify fun g => { g with
    combat.attackers := g.combat.attackers.map fun a => if band.contains a then block a else a }
  notice e (band.flatMap fun a =>
    if !a.blocked then [.blocked a.obj blocker.toList]
    else (blocker.toList.filter (!a.blockers.contains ·)).map fun b => .blockerJoined a.obj b)

/-- A creature that was put onto the battlefield blocking (509.4).  It isn't a blocking creature if the
attacker isn't attacking its controller, or if it's a battle as well. -/
@[cr "506.3e" "506.3f" "506.3g" "509.4" "509.4a" "509.4b"]
def startBlocking (o : ObjId) (which : Option (List ObjId)) : M Unit := do
  let e := (← get).env
  let c := e.chars o
  if !e.g.step.isCombat || !c.isCreature || c.hasType .battle then return
  let mine := (e.g.combat.attackers.filter fun a => e.defendingPlayer a.defender == c.controller).map (·.obj)
  let opts := match which with
    | some os => mine.filter os.contains
    | none => mine
  if let some a ← chooseOne c.controller (.choose o) (opts.map fun a => (.object a, a)) then
    becomeBlocked [a] (some o)

/-- Exchange an Aura with an Aura card in its controller's hand (702.65).  Nothing happens if either half
can't be done. -/
@[cr "702.65a" "702.65b"]
def auraSwap (you : PlayerId) (a : ObjId) : M Unit := do
  let e := (← get).env
  let ob := e.g.obj a
  if !ob.live || ob.zone != .battlefield || ob.owner != you || e.controller a != you then return
  let some host := ob.attachedTo | return
  let opts := (e.g.player you).hand.filter fun o => (e.chars o).isAura && e.canAttach o host
  if let [new] ← choose you (.may a) (opts.map fun o => (.object o, o)) 0 1 then
    let _ ← moveAll [{ obj := a, dest := .hand }, { obj := new, dest := .battlefield, attachTo := some host }]

/-- Carry out an instruction (608.2c).  Each case sets `it` to the objects it affected and `num` to how
much it did, which is what "if you do" and "that much" ask about. -/
@[cr "701.27f" "701.28f" "508.7" "508.7a" "508.7b" "508.7c" "702.158d" "608.2" "608.2c" "608.2d" "608.2e" "608.2f" "608.2g" "608.2h" "609.3" "118.12" "118.12a" "603.12"
     "701.2" "701.10" "701.12" "701.14" "701.14a" "701.14b" "701.18" "701.20" "701.23" "701.23a"
     "701.23d" "701.23b" "701.27" "701.34" "701.34a" "701.36" "702.26a" "114.1" "114.2" "726.1" "732.1" "500.7"
     "500.8" "610.3" "610.3b" "101.3" "101.4" "613.7b" "701.15a" "701.15c" "701.30a" "701.30b" "701.30c"
     "701.30d" "701.38a" "701.38b" "701.56a" "701.57a" "701.69a" "702.85a" "705.1" "705.2" "706.1"
     "706.1a" "706.3a" "706.3c" "706.8" "706.8a" "706.8b" "701.10f" "106.13" "118.8c" "118.12b" "500.10a" "603.12a" "603.2h" "701.24d" "702.85b" "729.1" "729.1a" "707.12" "707.12a" "104.4c" "701.12a" "701.12b" "701.12c" "701.42a" "701.42b"
     "701.42c" "713.5c" "713.6" "724.1" "724.1a" "614.10" "614.10a" "727.1" "727.2" "727.3" "727.5"
     "121.7" "400.11c" "609.7" "609.7a" "610.4b" "610.4c" "615.11" "111.11" "201.4a" "309.2d" "612.2" "701.12h" "707.4" "707.14" "709.5g" "903.4f" "614.15" "616.1a" "700.8d" "701.12d" "701.12e" "701.12f" "701.12g"
     "701.23g" "701.23j" "701.29a" "701.38d" "800.4f" "800.4i"]
def execWith (act : ManaActivator) (c : Ctx) : Effect → M Ctx
  | .skip => return c
  | .seq a b => do
    let c ← execWith act c a
    act.follow
    execWith act c b
  | .ite q a b => do
    if (← get).env.withCtx c |>.cond q then execWith act c a else execWith act c b
  | .mayDo w e yes no => do
    let who := ((← get).env.withCtx c).player? w |>.getD c.you
    if !(← yesNo who (.may c.source)) then execWith act c no else
    let c' ← execWith act { c with it := [], num := 0 } e
    -- choosing to search counts, even if nothing is done with what was found (118.12b)
    let searched := e.has fun | .search .. | .searchToTop _ => true | _ => false
    if c'.it.isEmpty && c'.num == 0 && !searched then execWith act { c' with it := c.it, num := c.num } no
    else execWith act c' yes
  | .eachMay w e => do
    let mut agreed : List PlayerId := []
    for p in ((← get).env.withCtx c).players w do
      if ← yesNo p (.may c.source) then agreed := agreed ++ [p]
    let mut it : List ObjId := []
    for p in agreed do
      it := it ++ (← execWith act { c with currentPlayer := some p, it := [], num := 0 } e).it
    return { c with it, num := agreed.length }
  | .mayPay w cost yes no => do
    let who := ((← get).env.withCtx c).player? w |>.getD c.you
    -- a player who has left the game doesn't pay (800.4f)
    if ((← get).player who).lost || !(← yesNo who (.may c.source)) then execWith act c no else
    -- "you may pay {X}": the player chooses X
    let c ← if cost.any (fun | .mana m => m.hasX | _ => false) then
        pure { c with cast := { c.cast with x := ← number who (.valueOfX c.source) 0 99 } } else pure c
    match ← attempt (payAll act who { c with you := who } cost .other) with
    | .ok p => execWith act { c with it := p.objs } yes
    | .error _ => execWith act c no
  | .mayPayOften w cost yes => do
    let who := ((← get).env.withCtx c).player? w |>.getD c.you
    let mut times := 0
    for _ in List.range 100 do
      if ((← get).player who).lost || !(← yesNo who (.may c.source)) then break
      match ← attempt (payAll act who { c with you := who } cost .other) with
      | .ok _ => times := times + 1
      | .error _ => break
    if times == 0 then return { c with it := [], num := 0 }
    execWith act { c with num := (times : Nat) } yes
  | .onceEachTurn e => do
    if (← get).acted.contains c.key then return { c with it := [], num := 0 }
    let c' ← execWith act { c with it := [], num := 0 } e
    if !c'.it.isEmpty || c'.num != 0 then modify fun g => { g with acted := c.key :: g.acted }
    return c'
  | .deed d what to => do
    let e := (← get).env.withCtx c
    let tos := (to.map e.refs).getD []
    if d == .assimilate then
      for o in tos do modify fun g => g.modifyObj o fun ob => { ob with linkedTo := some c.source }
    notice e [.did d c.you (e.refs what).head? tos.head? c.num c.cast.paid]
    return c
  | .noteNumber r n => do
    let e := (← get).env.withCtx c
    for o in e.refs r do modify fun g => g.modifyObj o fun ob => { ob with noted := some (e.amount n) }
    return c
  | .eachPlayer w e => do
    let ps := ((← get).env.withCtx c).players w
    let mut it : List ObjId := []
    let mut num : Int := 0
    for p in ps do
      let c' ← execWith act { c with currentPlayer := some p, it := [], num := 0 } e
      it := it ++ c'.it
      num := num + c'.num
    return { c with it, num }
  | .eachObject s e => do
    let os := ((← get).env.withCtx c).select s
    let mut it : List ObjId := []
    let mut num : Int := 0
    for o in os do
      let c' ← execWith act { c with current := some o, it := [], num := 0 } e
      it := it ++ c'.it
      num := num + c'.num
    return { c with it, num }
  | .times n e => do
    let k := ((← get).env.withCtx c).nat n
    let mut c := c
    for _ in List.range k do c ← execWith act c e
    return c
  | .choose w la a lb b => do
    let who := ((← get).env.withCtx c).player? w |>.getD c.you
    let first ← choose who (.choose c.source) [(.label la, true), (.label lb, false)] 1 1
    if first.headD true then execWith act c a else execWith act c b
  | .choosePlayer w e => do
    let ps := ((← get).env.withCtx c).players w
    match ← chooseOne c.you (.choose c.source) (ps.map fun p => (.player p, p)) with
    | some p => return { ← execWith act { c with currentPlayer := some p } e with
        currentPlayer := c.currentPlayer }
    | none => return c
  | .as w e => do
    let ps := ((← get).env.withCtx c).players w
    let mut c := c
    let you := c.you
    for p in ps do c := { ← execWith act { c with you := p } e with you }
    return c
  | .note i => return { c with notes := (i, c.it) :: c.notes.filter (·.1 != i) }
  | .oneOf s => do
    let os := ((← get).env.withCtx c).select s
    let o ← chooseOne c.you (.choose c.source) (os.map fun o => (.object o, o))
    return { c with it := o.toList, num := o.toList.length }
  | .backup below => do
    addLasting (.modify (((← get).env.withCtx c).refs (.target 0)) (below.map .addAbility)) c .endOfTurn
    return c
  | .restartGame s e => do
    let os := ((← get).env.withCtx c).select s
    modify fun g => { g with request := some (.restart os c e) }
    return c
  | .playSubgame e => do
    modify fun g => { g with request := some (.subgame c e) }
    return c
  | .consider s => do
    let os := ((← get).env.withCtx c).select s
    return { c with it := os, num := os.length }
  | .lookAt s => do
    let os := ((← get).env.withCtx c).select s
    lookAt [c.you] os
    return { c with it := os, num := os.length }
  | .reveal s => do
    let os := ((← get).env.withCtx c).select s
    reveal os
    return { c with it := os, num := os.length }
  -- life, damage and cards
  | .damage src objs players n => do
    let e := (← get).env.withCtx c
    let os := (objs.map e.acting).getD []
    let ps := (players.map e.players).getD []
    -- several sources deal damage at the same time, each as much as it says for that one
    let ds := (e.refs src).flatMap fun s =>
      let n := (if c.current.isSome then e else e.withCtx { c with current := some s }).nat n
      os.map (fun o => { src := s, to := .object o, n : Damage }) ++
        ps.map fun p => { src := s, to := .player p, n : Damage }
    if ds.isEmpty then return { c with num := 0, excess := 0, it := [] }
    let (total, excess) ← dealDamage ds
    return { c with num := total, excess, it := os }
  | .damageParts src parts => do
    let e := (← get).env.withCtx c
    match (e.refs src).head? with
    | none => return { c with num := 0, excess := 0, it := [] }
    | some s =>
      let ds := parts.flatMap fun (objs, players, n) =>
        ((objs.map e.acting).getD []).map (fun o => { src := s, to := .object o, n := e.nat n : Damage }) ++
          ((players.map e.players).getD []).map fun p => { src := s, to := .player p, n := e.nat n : Damage }
      let (total, excess) ← dealDamage ds
      return { c with num := total, excess, it := ds.filterMap fun d => match d.to with
        | .object o => some o
        | .player _ => none }
  | .damageDivided src slot => do
    let e := (← get).env.withCtx c
    match (e.refs src).head? with
    | none => return c
    | some s =>
      let ds := ((c.targets.getD slot []).zip (c.division.getD slot [])).map fun (t, n) =>
        { src := s, to := t, n : Damage }
      let (total, excess) ← dealDamage ds
      return { c with num := total, excess }
  | .fight a b => do
    let e := (← get).env.withCtx c
    match e.acting a, e.acting b with
    | [x], [y] =>
      let ok (o : ObjId) := (e.g.obj o).zone == .battlefield && (e.chars o).isCreature
      if !(ok x && ok y) then return c else
      let pow (o : ObjId) := ((e.chars o).power.getD 0).toNat
      let (total, excess) ← dealDamage [{ src := x, to := .object y, n := pow x },
        { src := y, to := .object x, n := pow y }]
      return { c with num := total, excess, it := [x, y] }
    | _, _ => return c
  | .gainLife w n => do
    let e := (← get).env.withCtx c
    let mut total := 0
    for p in e.players w do total := total + (← gainLife p (e.nat n))
    return { c with num := total }
  | .loseLife w n => do
    let e := (← get).env.withCtx c
    return { c with num := ← loseLife (e.players w) (e.nat n) }
  | .setLife w n => do
    let e := (← get).env.withCtx c
    for p in e.players w do setLife p (e.amount n)
    return c
  | .draw w n => do
    let e := (← get).env.withCtx c
    let mut all : List ObjId := []
    for p in e.players w do all := all ++ (← draw p (e.nat n))
    return { c with it := all, num := all.length }
  | .discard w n f how => do
    let e := (← get).env.withCtx c
    let mut all : List ObjId := []
    for p in e.players w do
      let hand := (e.g.player p).hand.filter (e.sat f)
      let k := min (e.nat n) hand.length
      let os ← match how with
        | .theyChoose => chooseObjects p .discard hand k k
        | .youChoose => chooseObjects c.you .discard hand k k
        | .random => pure ((← randomOrder hand).take k)
      all := all ++ os
    let _ ← discardCards all (some c.you)
    return { c with it := all, num := all.length }
  | .discardHand w => do
    let e := (← get).env.withCtx c
    let all := (e.players w).flatMap fun p => (e.g.player p).hand
    let _ ← discardCards all (some c.you)
    return { c with it := all, num := all.length }
  | .revealHand w => do
    let e := (← get).env.withCtx c
    let os := (e.players w).flatMap fun p => (e.g.player p).hand
    reveal os
    return { c with it := os }
  | .mill w n => do
    let e := (← get).env.withCtx c
    let mut all : List ObjId := []
    for p in e.players w do all := all ++ (← mill p (e.nat n))
    return { c with it := all, num := all.length }
  | .scry n => do
    scryOrSurveil c.you (((← get).env.withCtx c).nat n) false
    return c
  | .fateseal n => do
    let e := (← get).env.withCtx c
    if let some p ← chooseOne c.you (.choose c.source) ((e.players .opponents).map fun p => (.player p, p)) then
      scryOrSurveil c.you (e.nat n) false p
    return c
  | .surveil n => do
    scryOrSurveil c.you (((← get).env.withCtx c).nat n) true
    return c
  | .dig n f m dest rest pos tapped openly => do
    let e := (← get).env.withCtx c
    let top := (e.g.player c.you).library.take (e.nat n)
    if openly then reveal top else lookAt [c.you] top
    let picked ← choose c.you .search ((top.filter (e.sat f)).map fun o => (.object o, o)) 0 (e.nat m)
    -- a card that has to be of a certain kind is revealed
    if !(f matches .any) then reveal picked
    let others := top.filter (!picked.contains ·)
    let restMoves ← if rest == .library then arrange c.you others pos
      else pure (others.map fun o => { obj := o, dest := rest })
    let r ← moveAll (picked.map fun o => { obj := o, dest, tapped, under := some c.you })
    let _ ← moveAll restMoves
    return { c with it := r.filterMap id, num := picked.length }
  | .digKeepTop n => do
    let g ← get
    let top := (g.player c.you).library.take n
    lookAt [c.you] top
    let keep ← choose c.you .search (top.map fun o => (.object o, o)) 0 1
    let _ ← moveAll ((top.filter (!keep.contains ·)).map fun o => { obj := o, dest := .graveyard })
    return { c with it := keep, num := top.length }
  | .revealUntil w f dest rest tapped => do
    let e := (← get).env.withCtx c
    let mut found : List ObjId := []
    for p in e.players w do
      let lib := (e.g.player p).library
      let before := lib.takeWhile fun o => !e.sat f o
      let hit := (lib.drop before.length).take 1
      reveal (before ++ hit)
      let others := if dest == rest then [] else before
      let r ← moveAll (hit.map fun o => { obj := o, dest, tapped, under := some p })
      found := found ++ r.filterMap id
      let _ ← if dest == rest then moveAll (before.map fun o => { obj := o, dest })
        else if rest == .library then moveAll (← arrange p others .bottomRandom)
        else moveAll (others.map fun o => { obj := o, dest := rest })
    return { c with it := found, num := found.length }
  | .piles n => do
    let g ← get
    let top := (g.player c.you).library.take n
    lookAt [c.you] top
    let faceDown ← choose c.you (.choose c.source) (top.map fun o => (.object o, o)) 0 top.length
    let faceUp := top.filter (!faceDown.contains ·)
    reveal faceUp
    match ← chooseOne c.you (.choose c.source) ((g.opponents c.you).map fun p => (.player p, p)) with
    | none => return c
    | some opp =>
      let down ← choose opp (.choose c.source)
        [(.label "face-down pile", true), (.label "face-up pile", false)] 1 1
      let (hand, yard) := if down.headD true then (faceDown, faceUp) else (faceUp, faceDown)
      let _ ← moveAll (hand.map (fun o => { obj := o, dest := .hand }) ++
        yard.map fun o => { obj := o, dest := .graveyard })
      return { c with num := top.length }
  | .search w f n dest tapped differentNames => do
    let e := (← get).env.withCtx c
    -- everybody chooses, then all the cards move (701.23i)
    let mut picked : List ObjId := []
    for p in e.players w do
      if differentNames then
        let lib := (e.g.player p).library
        lookAt [p] lib
        let mine ← pickDifferent e p (lib.filter (e.sat f)) (e.nat n)
        reveal mine
        picked := picked ++ mine
      else picked := picked ++ (← lookFor e p f (e.nat n) [])
    let r ← moveAll (picked.map fun o =>
      { obj := o, dest, tapped, exiledVia := c.granter, exiledBy := if dest == .exile then some c.source else none })
    for p in e.players w do shuffleLibrary p
    return { c with it := r.filterMap id, num := (r.filterMap id).length }
  | .searchMany w parts => do
    let e := (← get).env.withCtx c
    let mut moves : List Move := []
    for p in e.players w do
      let mut mine : List ObjId := []
      for (f, n, dest, tapped) in parts do
        let os ← lookFor e p f (e.nat n) mine
        mine := mine ++ os
        moves := moves ++ os.map fun o =>
          { obj := o, dest, tapped, exiledVia := c.granter, exiledBy := if dest == .exile then some c.source else none }
    let r ← moveAll moves
    for p in e.players w do shuffleLibrary p
    return { c with it := r.filterMap id, num := (r.filterMap id).length }
  | .searchToTop f => do
    let e := (← get).env.withCtx c
    lookAt [c.you] (e.g.player c.you).library
    let opts := (e.g.player c.you).library.filter (e.sat f)
    let picked ← choose c.you .search (opts.map fun o => (.object o, o)) 0 1
    if !(f matches .any) then reveal picked
    shuffleLibrary c.you (found := picked)
    return { c with it := picked, num := picked.length }
  | .find w f n => do
    let e := (← get).env.withCtx c
    let mut found : List ObjId := []
    for p in e.players w do found := found ++ (← lookFor e p f (e.nat n) [])
    return { c with it := found, num := found.length }
  | .findAnywhere w f n zones => do
    let e := (← get).env.withCtx c
    let mut found : List ObjId := []
    for p in e.players w do
      let q := e.g.player p
      if zones.contains .library then lookAt [p] q.library
      let opts := zones.flatMap fun
        | .library => q.library
        | .outside => q.outside
        | .graveyard => q.graveyard
        | .hand => q.hand
        | _ => []
      found := found ++ (← pickDifferent e p (opts.filter (e.sat f)) n)
    return { c with it := found, num := found.length }
  | .turnOver w done exile => do
    let mut all : List ObjId := []
    for p in ((← get).env.withCtx c).players w do
      let lib := ((← get).player p).library
      let mut mine : List ObjId := []
      for o in lib do
        if ((← get).env.withCtx { c with currentPlayer := some p, it := mine, num := mine.length }).cond done then break
        if exile then
          let r ← moveAll [{ obj := o, dest := .exile, exiledBy := some c.source, exiledVia := c.granter }]
          mine := mine ++ r.filterMap id
        else
          reveal [o]
          mine := mine ++ [o]
      all := all ++ mine
    return { c with it := all, num := all.length }
  | .shuffle w => do
    for p in ((← get).env.withCtx c).players w do shuffleLibrary p
    return { c with num := 1 }
  | .shuffleGraveyardIntoLibrary w => do
    for p in ((← get).env.withCtx c).players w do
      let os := ((← get).player p).graveyard
      if os.isEmpty then shuffleLibrary p
      else let _ ← moveAll (os.map fun o => { obj := o, dest := .library, shuffle := true })
    return c
  | .exileTop w n => do
    let e := (← get).env.withCtx c
    let os := (e.players w).flatMap fun p => (e.g.player p).library.take (e.nat n)
    let r ← moveAll (os.map fun o => { obj := o, dest := .exile, exiledBy := some c.source, exiledVia := c.granter })
    return { c with it := r.filterMap id, num := os.length }
  -- objects changing zones
  | .destroy s noRegen => do
    let os ← destroyObjs (((← get).env.withCtx c).acting s) noRegen
    return { c with it := os, num := os.length }
  | .sacrifice w n f => do
    let e := (← get).env.withCtx c
    let mut moves : List (PlayerId × List ObjId) := []
    for p in e.players w do
      let mine := (e.visible .battlefield).filter fun o => e.canSacrifice p o && e.sat f o
      let k := min (e.nat n) mine.length
      moves := moves ++ [(p, ← chooseObjects p .sacrifice mine k k)]
    let all := moves.flatMap (·.2)
    let _ ← moveAll (all.map fun o => { obj := o, dest := .graveyard, cause := .sacrifice })
    return { c with it := all, num := all.length }
  | .sacrificeThose s => do
    let e := (← get).env.withCtx c
    let os := (e.acting s).filter fun o => e.canSacrifice (e.controller o) o
    let _ ← moveAll (os.map fun o => { obj := o, dest := .graveyard, cause := .sacrifice })
    return { c with it := os, num := os.length }
  | .exile s => do
    let os := ((← get).env.withCtx c).acting s
    let _ ← moveAll (os.map fun o => { obj := o, dest := .exile, exiledBy := some c.source, exiledVia := c.granter })
    return { c with it := os, num := os.length }
  | .exileUntilLeaves s => do
    let e := (← get).env.withCtx c
    let os := e.acting s
    if !(e.g.obj c.source).live || (e.g.obj c.source).zone != .battlefield then return c
    let r ← moveAll (os.map fun o => { obj := o, dest := .exile, exiledBy := some c.source, exiledVia := c.granter })
    addLasting (.returnWhenLeaves (r.filterMap id)) c .forever
    return { c with it := os, num := os.length }
  | .exileFaceDown s ps => do
    let e := (← get).env.withCtx c
    let os := e.acting s
    let hidden := some ((ps.map e.players).getD [])
    let r ← moveAll (os.map fun o => { obj := o, dest := .exile, exiledBy := some c.source, exiledVia := c.granter, hidden, by_ := some c.you })
    return { c with it := r.filterMap id, num := os.length }
  | .wish w f n dest => do
    let e := (← get).env.withCtx c
    let mut all : List ObjId := []
    for p in e.players w do
      -- a dungeon card stays outside unless someone ventures into it (309.2d)
      let opts := (e.g.player p).outside.filter fun o => e.sat f o && !(e.chars o).hasType .dungeon
      let os ← choose p .search (opts.map fun o => (.object o, o)) 0 n
      if !(f matches .any) then reveal os
      all := all ++ (← moveAll (os.map fun o => { obj := o, dest, by_ := some p })).filterMap id
    return { c with it := all, num := all.length }
  | .exchangeCards a za b zb => do
    let e := (← get).env.withCtx c
    let pick (s : Sel) (z : ZoneKind) := (e.acting s).filter fun o => (e.g.obj o).zone == z
    let (xs, ys) := (pick a za, pick b zb)
    -- all the cards have to belong to the same player
    if ((xs ++ ys).map fun o => (e.g.obj o).owner).eraseDups.length != 1 then return { c with num := 0 }
    let host (os : List ObjId) := os.findSome? fun o => (e.g.obj o).attachedTo
    let go (os : List ObjId) (dest : ZoneKind) (attachTo : Option Target) : List Move :=
      os.map fun o => { obj := o, dest, attachTo := if dest == .battlefield then attachTo else none }
    let _ ← moveAll (go xs zb (host ys) ++ go ys za (host xs))
    return { c with num := xs.length + ys.length }
  | .exchangeZones w za zb => do
    let e := (← get).env.withCtx c
    for p in e.players w do
      let cards (z : ZoneKind) := (e.g.zone z).filter fun o => (e.g.obj o).owner == p
      let _ ← moveAll ((cards za).map (fun o => ({ obj := o, dest := zb } : Move)) ++
        (cards zb).map fun o => { obj := o, dest := za })
    return c
  | .chooseParty w => do
    let e := (← get).env.withCtx c
    let mut all : List ObjId := []
    for p in e.players w do
      for t in [CreatureType.cleric, .rogue, .warrior, .wizard] do
        let opts := (e.visible .battlefield).filter fun o => let ch := e.chars o
          ch.isCreature && ch.controller == p && ch.hasSubtype (.creature t)
        all := all ++ (← choose p (.choose c.source) (opts.map fun o => (.object o, o)) 0 1)
    return { c with it := all.eraseDups, num := all.eraseDups.length }
  | .giveUpMadness => do
    let os := ((← get).env.withCtx c).acting (.ref .event)
    let r ← moveAll (os.map fun o => { obj := o, dest := .graveyard })
    for (o, new) in os.zip r do if let some new := new then modify (·.rename o new)
    return c
  | .exileGraveyard w => do
    let e := (← get).env.withCtx c
    let os := (e.players w).flatMap fun p => (e.g.player p).graveyard
    let _ ← moveAll (os.map fun o => { obj := o, dest := .exile, exiledBy := some c.source, exiledVia := c.granter })
    return { c with it := os, num := os.length }
  | .toHand s => do
    let os := ((← get).env.withCtx c).acting s
    let r ← moveAll (os.map fun o => { obj := o, dest := .hand, by_ := some c.you })
    let g ← get
    -- what went somewhere else wasn't returned to a hand
    return { c with it := os, num := (r.filterMap id).countP fun o => (g.obj o).zone == .hand }
  | .toLibrary s pos => do
    let g ← get
    let os := (g.env.withCtx c).acting s
    let mut moves : List Move := []
    for p in (os.map fun o => (g.obj o).owner).eraseDups do
      moves := moves ++ (← arrange p (os.filter fun o => (g.obj o).owner == p) pos)
    let _ ← moveAll (moves.map fun m => { m with by_ := some c.you })
    -- a library is shuffled even if there was nothing to shuffle into it (701.24d)
    if os.isEmpty && pos == .shuffled then
      let owners := (((g.env.withCtx c).select s).map fun o => (g.obj o).owner).eraseDups
      for p in if owners.isEmpty then [c.you] else owners do shuffleLibrary p
    return { c with it := os, num := os.length }
  | .toGraveyard s => do
    let os := ((← get).env.withCtx c).acting s
    let _ ← moveAll (os.map fun o => { obj := o, dest := .graveyard })
    return { c with it := os, num := os.length }
  | .putOnto s how => do
    let e := (← get).env.withCtx c
    let os := (e.acting s).filter fun o => how.faceDown || (e.chars o).isPermanentCard
    let free := attackIsFree (← get) c
    let places ← if how.attacking then attackPlaces c else pure []
    let attacks ← os.mapM fun o => if places.isEmpty then pure none else chooseDefender c.you o places
    let counters := how.counters.map fun (k, n) => (k, e.nat n)
    let under := if how.underYou then some c.you else none
    let r ← moveAll ((os.zip attacks).map fun (o, attacking) =>
      { obj := o, dest := .battlefield, under, tapped := how.tapped, counters, mods := how.mods
        attachTo := (how.attachedTo.bind fun r => (e.refs r).head?).map .object
        back := how.back && (e.g.obj o).card.back.isSome, faceDown := how.faceDown
        marks := how.marks, attacking, attackFree := free })
    if let some which := how.blocking then
      for o in r.filterMap id do startBlocking o (which.map e.refs)
    return { c with it := r.filterMap id, num := os.length }
  | .counterSpell s dest => do
    let os ← counterObjs (((← get).env.withCtx c).acting s) c.you dest
    return { c with it := os, num := os.length }
  | .create w n t tapped attacking => do
    let e := (← get).env.withCtx c
    let places ← if attacking then attackPlaces c else pure []
    let mut all : List ObjId := []
    for p in e.players w do all := all ++ (← createTokens p (e.nat n) t tapped places)
    return { c with it := all, num := all.length }
  | .createAttached w t to => do
    let e := (← get).env.withCtx c
    let some host := (e.refs to).head? | return { c with it := [], num := 0 }
    let mut all : List ObjId := []
    for p in e.players w do all := all ++ (← createTokens p 1 t (attachTo := some (.object host)))
    return { c with it := all, num := all.length }
  | .createDoubleFaced w n front back counters => do
    let e := (← get).env.withCtx c
    let cs := if e.nat counters == 0 then [] else [(CounterKind.p1p1, e.nat counters)]
    let mut all : List ObjId := []
    for p in e.players w do
      all := all ++ (← createTokens p (e.nat n) front (back := some back) (counters := cs))
    return { c with it := all, num := all.length }
  | .copyToken w n r exceptions tapped attacking => do
    let e := (← get).env.withCtx c
    let places ← if attacking then attackPlaces c else pure []
    -- "that player or a planeswalker they control" (702.116a)
    let places := places ++ match c.currentPlayer with
      | some p => (e.defenders c.you).filter fun d => !places.isEmpty && match d with
        | .object o => (e.chars o).hasType .planeswalker && e.controller o == p
        | _ => false
      | none => []
    -- copies of several things are created at the same time
    let kinds := (e.refs r).map fun o => e.g.tokenFaces o (exceptions.map (Mod.freeze e))
    let mut all : List ObjId := []
    for p in e.players w do all := all ++ (← createKinds p (e.nat n) kinds tapped places)
    return { c with it := all, num := all.length }
  | .copySpell r n => do
    let e := (← get).env.withCtx c
    match (e.refs r).head? with
    | none => return c
    | some s =>
      let os ← copyOnStack c.you s (e.nat n)
      return { c with it := os, num := os.length }
  | .changeTarget r how => do
    for s in ((← get).env.withCtx c).acting r do rechooseTargets c.you s how
    return c
  | .copyForEach r f ps => do
    let e := (← get).env.withCtx c
    let some s := (e.refs r).head? | return { c with it := [], num := 0 }
    let all := (e.visible .battlefield).filter (fun o => f.any (e.sat · o)) |>.map Target.object
    let os ← copyAimedAt c.you s (((ps.map e.players).getD []).map Target.player ++ all)
    return { c with it := os, num := os.length }
  | .copyTargeting r to => do
    let e := (← get).env.withCtx c
    let (some s, some t) := ((e.refs r).head?, (e.refs to).head?) | return { c with it := [], num := 0 }
    let os ← copyAimedAt c.you s [.object t]
    return { c with it := os, num := os.length }
  -- counters and status
  | .putCounters s k n => do
    let e := (← get).env.withCtx c
    let os := e.acting s
    putCounters c.you os k (e.nat n)
    return { c with it := os, num := if os.isEmpty then 0 else e.nat n }
  | .removeCounters s k n => do
    let e := (← get).env.withCtx c
    let os := e.acting s
    let mut total := 0
    for o in os do total := total + (← removeCounters o k (e.nat n))
    return { c with num := total, it := if total == 0 then [] else os }
  | .takeCounters s any => do
    let e := (← get).env.withCtx c
    let os := e.acting s
    let mut total := 0
    for o in os do
      for (k, n) in (e.g.obj o).counters do
        let n ← if any then number c.you (.costObjects o s!"{reprStr k} counters to remove") 0 n else pure n
        total := total + (← removeCounters o k n)
    return { c with num := total, it := if total == 0 then [] else os }
  | .doubleCounters s k => do
    let g ← get
    let os := (g.env.withCtx c).acting s
    for o in os do
      for (k', n) in (g.obj o).counters do
        if k.isNone || k == some k' then putCounters c.you [o] k' n
    return { c with it := os }
  | .putSameCounters s r => do
    let e := (← get).env.withCtx c
    let os := e.acting s
    for o in e.refs r do
      for (k, n) in (e.g.obj o).counters do putCounters c.you os k n
    return { c with it := os }
  | .moveCounters r to k n => do
    let e := (← get).env.withCtx c
    match e.acting (.ref r), e.acting (.ref to) with
    | [a], [b] =>
      if a == b || (e.chars b).quality .cantHaveCounters then return { c with it := [], num := 0 }
      let mut total := 0
      for (k', have_) in (e.g.obj a).counters do
        if k.all (· == k') then
          let m ← removeCounters a k' (min have_ (e.nat n))
          putCounters c.you [b] k' m
          total := total + m
      return { c with it := if total == 0 then [] else [b], num := total }
    | _, _ => return { c with it := [], num := 0 }
  | .removeAmong s lo hi => do
    let e := (← get).env.withCtx c
    let os := e.acting s
    let have_ := ((os.flatMap fun o => (e.g.obj o).counters).map (·.2)).sum
    let mut lost : List ObjId := []
    let mut total := 0
    for i in List.range (min (e.nat hi) have_) do
      let g ← get
      let opts := os.flatMap fun o => ((g.obj o).counters.filter (·.2 > 0)).map fun (k, _) => (o, k)
      let [o] ← choose c.you (.costObjects c.source "remove a counter") ((opts.map (·.1)).eraseDups.map fun o => (.object o, o))
          (if i < e.nat lo then 1 else 0) 1 | break
      let some k ← chooseOne c.you (.costObjects c.source "which counter")
          ((opts.filter (·.1 == o)).map fun x => (.counter x.2, x.2)) | break
      total := total + (← removeCounters o k 1)
      lost := (lost ++ [o]).eraseDups
    return { c with it := lost, num := total }
  | .addEachCounter s w => do
    let e := (← get).env.withCtx c
    let os := e.acting s
    for o in os do for (k, n) in (e.g.obj o).counters do if n > 0 then putCounters c.you [o] k 1
    for p in (w.map e.players).getD [] do
      for (k, n) in (e.g.player p).counters do if n > 0 then putPlayerCounters p k 1
    return { c with it := os, num := os.length }
  | .anotherCounter s => do
    let e := (← get).env.withCtx c
    let mut more : List ObjId := []
    for o in e.acting s do
      if let some k ← chooseOne c.you (.costObjects c.source "which counter")
          (((e.g.obj o).counters.filter (·.2 > 0)).map fun (k, _) => (.counter k, k)) then
        putCounters c.you [o] k 1
        more := more ++ [o]
    return { c with it := more, num := more.length }
  | .distributeCounters slot k => do
    for (t, n) in (c.targets.getD slot []).zip (c.division.getD slot []) do
      if let .object o := t then putCounters c.you [o] k n
    return c
  | .playerCounters w k n => do
    let e := (← get).env.withCtx c
    for p in e.players w do putPlayerCounters p k (e.nat n)
    return { c with num := e.nat n }
  | .proliferate => do
    let e := (← get).env
    let perms := (e.visible .battlefield).filter fun o => !(e.g.obj o).counters.isEmpty
    let ps := e.g.livingPlayers.filter fun p => !(e.g.player p).counters.isEmpty
    let picked ← choose c.you (.choose c.source)
      (perms.map (fun o => (Choice.object o, Target.object o)) ++
        ps.map fun p => (Choice.player p, Target.player p)) 0 (perms.length + ps.length)
    for t in picked do
      match t with
      | .object o => for (k, _) in (e.g.obj o).counters do putCounters c.you [o] k 1
      | .player p => for (k, _) in (e.g.player p).counters do putPlayerCounters p k 1
    return { c with num := picked.length }
  | .tap s => do
    let os ← tapObjs (((← get).env.withCtx c).acting s)
    return { c with it := os, num := os.length }
  | .untap s => do
    let os ← untapObjs (((← get).env.withCtx c).acting s)
    return { c with it := os, num := os.length }
  | .attach what to => do
    let e := (← get).env.withCtx c
    if let some t := (e.acting to).head? then
      for a in e.acting what do attach a (.object t)
    return c
  | .attachAnyway what to => do
    let e := (← get).env.withCtx c
    if let some t := (e.acting to).head? then
      for a in e.acting what do attach a (.object t) true
    return c
  | .auraSwap => do auraSwap c.you c.source; return c
  | .becomeBlocked s => do
    let os := ((← get).env.withCtx c).acting s
    becomeBlocked os none
    return { c with it := os }
  | .reselectAttack s => do
    let e := (← get).env.withCtx c
    for o in e.acting s do
      if e.g.combat.attackers.any (·.obj == o) then
        let opts := (e.defenders (e.controller o)).map fun d => (Choice.attack o d, d)
        if let some d ← chooseOne c.you (.choose c.source) opts then
          let turn (a : Attacker) : Attacker :=
            if a.obj == o then { a with defender := d, prey := none, gone := false } else a
          modify fun g => { g with combat.attackers := g.combat.attackers.map turn }
    return c
  | .chooseSector => do
    let s ← chooseOne c.you (.choose c.source)
      (["alpha sector", "beta sector", "gamma sector"].map fun s => (.label s, s))
    let e := (← get).env
    let os := (e.visible .battlefield).filter fun o =>
      (e.chars o).isCreature && s.any (e.g.obj o).designations.contains
    return { c with it := os, num := os.length }
  | .unattach s => do
    unattachObjs (((← get).env.withCtx c).acting s)
    return c
  | .regenerate s => do
    let os := ((← get).env.withCtx c).acting s
    for o in os do modify fun g => g.modifyObj o fun ob =>
      { ob with regenerationShields := ob.regenerationShields + 1 }
    return { c with it := os }
  | .transform s => do
    let e := (← get).env.withCtx c
    -- an ability doesn't transform its own permanent if that has happened since it was put on the stack
    let os ← transformObjs ((e.acting s).filter fun o => !(o == c.source && match (e.g.obj o).transformedAt, c.put with
      | some t, some p => t ≥ p
      | _, _ => false))
    return { c with it := os, num := os.length }
  | .flip s => do
    -- flipping is a one-way process (710.4)
    let e := (← get).env.withCtx c
    let os := (e.acting s).filter fun o => let ob := e.g.obj o
      ob.live && ob.zone == .battlefield && !ob.faceDown && (o :: ob.components).any fun x =>
        (e.g.obj x).card.layout == .flip && !(e.g.obj x).back
    for o in os do modify fun g =>
      let turn (g : Game) (x : ObjId) : Game := g.modifyObj x fun ob =>
        if ob.card.layout == .flip then { ob with back := true } else ob
      ((o :: (g.obj o).components).foldl turn g).remerge o
    return { c with it := os, num := os.length }
  | .removeFromCombat s => do
    for o in ((← get).env.withCtx c).acting s do removeFromCombat o
    return c
  | .phaseOutUntilLeaves s => do
    let e := (← get).env.withCtx c
    -- nothing happens if the source has left already (610.4b, 610.4c)
    if !(e.g.obj c.source).live || (e.g.obj c.source).zone != .battlefield then return c
    let os := (e.acting s).filter fun o => !(e.g.obj o).phasedOut
    let until_ := e.g.clock
    addLasting (.phaseInWhenLeaves os) c .forever
    phaseOutObjs os
    for o in os do modify fun g => g.modifyObj o fun ob =>
      { ob with phasedUntil := if ob.phasedOut then some until_ else none }
    return { c with it := os, num := os.length }
  | .phaseIn f => do
    let e := (← get).env.withCtx c
    let os := e.g.battlefield.filter fun o =>
      (e.g.obj o).phasedOut && !(e.g.obj o).phasedOutIndirectly && e.sat f o && e.canPhaseIn o
    modify (·.phaseIn os)
    return { c with it := os, num := os.length }
  | .turnFaceDown s => do
    let os ← turnDown (((← get).env.withCtx c).acting s)
    return { c with it := os, num := os.length }
  | .turnFaceUp s => do
    let e := (← get).env.withCtx c
    let os := (e.acting s).filter fun o => (e.g.obj o).faceDown && (e.g.obj o).zone == .battlefield
    for o in os do turnUp o
    let now ← get
    let up := os.filter fun o => !(now.obj o).faceDown
    notice e (up.map .turnedFaceUp)
    return { c with it := up, num := up.length }
  | .phaseOut s => do
    let os := ((← get).env.withCtx c).acting s
    phaseOutObjs os
    return { c with it := os }
  | .designate s tag => do
    let e := (← get).env.withCtx c
    -- only something with a prepare spell can become prepared (723.3a)
    let os := (e.acting s).filter fun o => tag != "prepared" || (e.g.current o).toCopy.prepare.isSome
    let new := os.filter fun o => !(e.g.obj o).designations.contains tag
    for o in new do modify fun g => g.modifyObj o fun ob => { ob with designations := ob.designations ++ [tag] }
    notice e (new.map (.designated · tag))
    return { c with it := os }
  | .undesignate s tag => do
    let os := ((← get).env.withCtx c).acting s
    for o in os do modify fun g => g.modifyObj o fun ob =>
      { ob with designations := ob.designations.filter (· != tag) }
    return c
  | .heal s => do
    let os := ((← get).env.withCtx c).acting s
    for o in os do modify fun g => g.modifyObj o fun ob =>
      { ob with damage := 0, deathtouched := false }
    return { c with it := os }
  | .goad s => do
    let os := ((← get).env.withCtx c).acting s
    if !os.isEmpty then addLasting (.modify os [.quality (.goadedBy c.you)]) c .untilYourNextTurn
    return { c with it := os }
  | .mustAttack s w => do
    let e := (← get).env.withCtx c
    let os := e.acting s
    if let some p := e.player? w then
      if !os.isEmpty then addLasting (.modify os [.quality (.mustAttackPlayer p)]) c .endOfTurn
    return { c with it := os }
  | .mustBlock s a => do
    let e := (← get).env.withCtx c
    let os := e.acting s
    if let some a := (e.refs a).head? then
      if !os.isEmpty then addLasting (.modify os [.quality (.mustBlock a)]) c .endOfTurn
    return { c with it := os }
  | .playerDesignate w tag => do
    for p in ((← get).env.withCtx c).players w do
      modify fun g => g.modifyPlayer p fun q =>
        { q with designations := if q.designations.contains tag then q.designations
                                 else q.designations ++ [tag] }
    return c
  -- continuous and delayed effects
  | .modify s mods d => do
    let e := (← get).env.withCtx c
    let os := e.acting s
    if !os.isEmpty then addLasting (.modify os (mods.map (Mod.freeze e))) c d
    return { c with it := os, num := os.length }
  | .playerGets w q d => do
    let ps := ((← get).env.withCtx c).players w
    addLasting (.player ps q) c d
    return c
  | .chooseSource f => do
    let g ← get
    let e := g.env.withCtx c
    -- what abilities on the stack and effects that wait for something refer to (609.7a)
    let about (x : Ctx) : List ObjId := x.source :: x.it ++ x.event.object.toList ++
      x.event.source.toList ++ x.targets.flatten.filterMap fun
        | .object o => some o
        | .player _ => none
    let named := (g.stack.flatMap fun s => ((g.obj s).text.map fun t => about t.ctx).getD [] ++
        ((g.obj s).cast.modes.flatMap (·.targets.flatten)).filterMap fun
          | .object o => some o
          | .player _ => none) ++
      g.lasting.flatMap fun l => match l.kind with
        | .replacement .. | .trigger .. => about l.ctx
        | _ => []
    let opts := (e.visible .battlefield ++ g.stack ++ g.command ++ named).eraseDups.filter fun o =>
      o < g.objs.size && e.sat f o
    let o ← chooseOne c.you (.choose c.source) (opts.map fun o => (.object o, o))
    return { c with it := o.toList, num := o.toList.length }
  | .shield s r d => do
    let os := ((← get).env.withCtx c).acting s
    if !os.isEmpty then addLasting (.replacement (some os) r) c d
    return { c with it := os }
  | .replace r d => do
    addLasting (.replacement none r) c d
    return c
  | .delayed t b once d => do
    addLasting (.trigger t b once) c d
    return c
  | .whenYouDo b => do
    modify fun g => { g with pending := g.pending ++
      [{ body := b, ctx := c.settle g, key := { obj := c.source, index := 997 } : Pending }] }
    return c
  | .emblem w abilities => do
    for p in ((← get).env.withCtx c).players w do
      modify fun g => (g.newObj fun id =>
        { id, kind := .emblem, owner := p, controller := p, zone := .command, timestamp := g.clock
          -- "the chosen type" is the one chosen for what created the emblem
          chosenType := (g.obj c.source).chosenType, chosenColor := (g.obj c.source).chosenColor
          card := { front := { name := "Emblem", abilities := abilities.map Ability.inCommandZone } }
        }).1
    return c
  | .mayPlay s p d => do
    let os := ((← get).env.withCtx c).acting s
    if !os.isEmpty then addLasting (.permission os p) c d
    return { c with it := os }
  | .mayPlayAny f p d => do
    addLasting (.permissionFor f p) c d
    return c
  | .castFree s n how => do
    let e := (← get).env.withCtx c
    let mut left := e.acting s
    let mut done : List ObjId := []
    for _ in List.range (e.nat n) do
      let g ← get
      let e := g.env.withCtx c
      let ways (o : ObjId) := e.waysToCast c.you o { how with zone := (g.obj o).zone }
      let opts := left.filter fun o => (g.obj o).live && !(ways o).isEmpty
      let picked ← choose c.you (.may c.source) (opts.map fun o => (.object o, o)) 0 1
      match picked with
      | [o] =>
        left := left.filter (· != o)
        if let some q ← chooseWay c.you o (ways o) then
          match ← attempt (castSpell act c.you o q) with
          | .ok s => done := done ++ [s]
          | .error _ => pure ()
      | _ => break
    return { c with it := done, num := done.length }
  | .castWithin s total => do
    let mut left := (((← get).env.withCtx c).acting s)
    let mut room := ((← get).env.withCtx c).amount total
    let mut done : List ObjId := []
    for _ in left do
      let g ← get
      let e := g.env.withCtx c
      let price (o : ObjId) (q : Permission) : Int := (((g.obj o).faceFor q).manaCost.getD []).manaValue
      let ways (o : ObjId) := (e.waysToCast c.you o { zone := (g.obj o).zone, cost := .free }).filter (price o · ≤ room)
      let opts := left.filter fun o => (g.obj o).live && !(ways o).isEmpty
      let [o] ← choose c.you (.may c.source) (opts.map fun o => (.object o, o)) 0 1 | break
      left := left.filter (· != o)
      if let some q ← chooseWay c.you o (ways o) then
        if let .ok s ← attempt (castSpell act c.you o q) then
          done := done ++ [s]
          room := room - price o q
    return { c with it := done, num := done.length }
  | .copyCards s n => do
    let e := (← get).env.withCtx c
    let mut copies : List ObjId := []
    for o in e.acting s do
      for _ in List.range (e.nat n) do
        let ob := e.g.obj o
        let card : Card := if let some f := ob.copyOf then { front := f } else ob.card
        let (g, copy) := (← get).newObj fun id =>
          { id, kind := .copy, owner := c.you, controller := c.you, zone := .exile, card, timestamp := (id : Nat) }
        set g
        copies := copies ++ [copy]
    return { c with it := copies, num := copies.length }
  | .nextSpellFree f d => do
    addLasting (.nextSpellFree f) c d
    return c
  | .wouldDo d r e => do
    let env := (← get).env.withCtx c
    let some o := (env.refs r).head? | execWith act c e
    -- what replacement effects put in front of it happens first
    let before := env.waiting.filterMap fun w => match w.r with
      | .first d' f x => if d == d' && w.covers env f o then some (w, x) else none
      | _ => none
    for (w, x) in ← order c.you .orderReplacements (before.map fun w => (.object w.1.c.source, w)) do
      modify fun g => { g with followUps := g.followUps ++
        [({ w.c with event := { object := some o, player := some c.you }, began := g.clock }, x)] }
    if !before.isEmpty then act.follow
    let c ← execWith act c e
    notice (← get).env [.did d c.you (some o) none 0 []]
    return c
  | .mustCast r how => do
    let e := (← get).env.withCtx c
    let some o := (e.acting (.ref r)).head? | return { c with it := [], num := 0 }
    let ways := e.waysToCast c.you o { how with zone := (e.g.obj o).zone }
    if ways.isEmpty then return { c with it := [], num := 0 }
    -- nobody has to admit to having the cards for an additional cost (118.8c)
    let hidden : Cost → Bool
      | .discard _ f | .behold f .. => f != .any
      | .beholdKin _ => true
      | _ => false
    let optional := (e.abilities o).any fun a => match a.ability with
      | .static (.additionalCost cs) .. => cs.any hidden
      | _ => false
    if ← andThen optional (return !(← yesNo c.you (.may c.source))) then return { c with it := [], num := 0 }
    let some q ← chooseWay c.you o ways | return { c with it := [], num := 0 }
    match ← attempt (castSpell act c.you o q) with
    | .ok s => return { c with it := [s], num := 1 }
    | .error _ => return { c with it := [], num := 0 }
  | .exileUntilCheaper limit orEqual toHand => do
    let e := (← get).env.withCtx c
    let n := e.amount limit
    let ok (o : ObjId) : Bool := !(e.chars o).isLand &&
      (if orEqual then (e.manaValue o : Int) ≤ n else (e.manaValue o : Int) < n)
    let lib := (e.g.player c.you).library
    let before := lib.takeWhile fun o => !ok o
    let hit := (lib.drop before.length).take 1
    let r ← moveAll ((before ++ hit).map fun o => { obj := o, dest := .exile })
    let ids := r.filterMap id
    -- "as you cascade": after exiling, before anything else is done with the cards (702.85b)
    if !toHand then
      let e := (← get).env
      for (_, sc, s) in e.g.statics e.v do
        if let .asYouCascade eff := s then
          if sc.you == c.you then
            modify fun g => { g with followUps := g.followUps ++ [({ sc with it := ids }, eff)] }
      act.follow
    let mut done : List ObjId := []
    let g ← get
    if let some o := if hit.isEmpty then none else
        ids.getLast?.filter fun o => (g.obj o).live && (g.obj o).zone == .exile then
      -- the resulting spell has to be cheap enough too (702.85a)
      let e := (← get).env.withCtx c
      let ways := (e.waysToCast c.you o { zone := .exile, cost := .free }).filter fun q =>
        let mv : Int := (((e.g.obj o).faceFor q).manaCost.getD []).manaValue
        if orEqual then mv ≤ n else mv < n
      if ← andThen (!ways.isEmpty) (yesNo c.you (.may o)) then
        if let some q ← chooseWay c.you o ways then
          match ← attempt (castSpell act c.you o q) with
          | .ok s => done := [s]
          | .error _ => pure ()
      if done.isEmpty && toHand then let _ ← moveAll [{ obj := o, dest := .hand }]
    let g ← get
    let rest := ids.filter fun o => (g.obj o).live && (g.obj o).zone == .exile
    let _ ← moveAll (← arrange c.you rest .bottomRandom)
    return { c with it := done, num := done.length }
  | .castCopy r => do
    let e := (← get).env.withCtx c
    match (e.refs r).head? with
    | none => return { c with it := [], num := 0 }
    | some o =>
      let ob := e.g.obj o
      -- a spell can still be copied after it has resolved, as it last existed on the stack
      if !(ob.live || ob.zone == .stack || r == .self) then return { c with it := [], num := 0 } else
      offerCopy act c (if let some f := ob.copyOf then { front := f } else ob.card) true
  | .addMana m rider => do
    let e := (← get).env.withCtx c
    let color : M (Option Color) := chooseOne c.you (.choose c.source)
      (Color.all.map fun k => (.color k, k))
    let ms ← match m with
      | .exactly ms => pure ms
      | .oneOf ms => pure (← chooseOne c.you (.choose c.source) (ms.map fun t => (.mana t, t))).toList
      | .many n t => pure (List.replicate (e.nat n) t)
      | .anyOneColor n => do
        if e.nat n == 0 then pure [] else
          let ks := (← color).toList
          pure (ks.flatMap fun k => List.replicate (e.nat n) (ManaType.color k))
      | .manyOf n ms => do
        if e.nat n == 0 then pure [] else
          let t ← chooseOne c.you (.choose c.source) (ms.map fun t => (.mana t, t))
          pure (t.toList.flatMap fun t => List.replicate (e.nat n) t)
      | .chosenColor => pure ((e.g.obj c.source).chosenColor.map ManaType.color).toList
      | .commanderIdentity => do
        pure (← chooseOne c.you (.choose c.source) ((e.g.commanderColors c.you).map fun k => (.color k, ManaType.color k))).toList
      | .symbols ss => pure (← ss.mapM (manaOfSymbol c.you c.source)).flatten
      | .eachColorAmong s =>
        let os := e.select s
        pure ((Color.all.filter fun k => os.any fun o => (e.chars o).colors.contains k).map ManaType.color)
      | .typeProduced => do
        pure (← chooseOne c.you (.choose c.source) (c.event.mana.eraseDups.map fun t => (.mana t, t))).toList
    let n ← addMana c.you c ms rider
    return { c with num := (n : Nat) }
  | .doubleMana t => do
    let pool := ((← get).player c.you).mana
    let have_ := (pool.map (·.type)).filter fun m => t.all (· == m)
    let n ← addMana c.you { c with tappedForMana := false } have_ {}
    return { c with num := (n : Nat) }
  | .drainMana w => do
    let g ← get
    let ps := (g.env.withCtx c).players w
    let units := ps.flatMap fun p => (g.player p).mana
    for p in ps do modify fun g => g.modifyPlayer p fun q => { q with mana := [] }
    modify fun g => g.modifyPlayer c.you fun q => { q with mana := q.mana ++ units }
    return { c with num := units.length }
  | .chooseObjects w z f lo hi => do
    let e := (← get).env.withCtx c
    match e.player? w with
    | none => return { c with it := [] }
    | some who =>
      let opts := (e.visible z).filter (e.sat f)
      let os ← choose who (.choose c.source) (opts.map fun o => (.object o, o)) (e.nat lo) (e.nat hi)
      return { c with it := os, num := os.length }
  | .pick w s lo hi => do
    let e := (← get).env.withCtx c
    match e.player? w with
    | none => return { c with it := [] }
    | some who =>
      let os ← choose who (.choose c.source) ((e.select s).map fun o => (.object o, o)) (e.nat lo) (e.nat hi)
      return { c with it := os, num := os.length }
  | .atRandom s n => do
    let e := (← get).env.withCtx c
    let os := (← randomOrder (e.select s)).take (e.nat n)
    return { c with it := os, num := os.length }
  | .keepOneOfEachType w => do
    let e := (← get).env.withCtx c
    let mut doomed : List ObjId := []
    for p in e.players w do
      let mine := (e.visible .battlefield).filter fun o => e.controller o == p
      let mut kept : List ObjId := []
      for t in [CardType.artifact, .battle, .creature, .enchantment, .land, .planeswalker] do
        kept := kept ++ (← chooseObjects p (.choose c.source)
          (mine.filter fun o => (e.chars o).hasType t) 1 1)
      doomed := doomed ++ mine.filter fun o => !kept.contains o && e.canSacrifice p o
    let _ ← moveAll (doomed.map fun o => { obj := o, dest := .graveyard, cause := .sacrifice })
    return { c with it := doomed, num := doomed.length }
  -- the game itself
  | .extraTurn w => do
    for p in ((← get).env.withCtx c).players w do
      modify fun g => { g with extraTurns := p :: g.extraTurns }
    return c
  | .extraTurnWith w rule => do
    for p in ((← get).env.withCtx c).players w do
      modify fun g => { g with
        extraTurns := p :: g.extraTurns
        turnRules := g.turnRules ++ [(g.extraTurns.length + 1, c.settle g, rule)] }
    return c
  | .extraCombat withMain => do
    modify fun g =>
      let (now, later) := splitPhase g.step g.upcoming
      { g with upcoming := now ++ combatPhase ++ (if withMain then [Step.main2] else []) ++ later }
    return c
  | .extraSteps steps youGet => do
    let g ← get
    if youGet && g.active != c.you then return c
    let (now, later) := splitPhase g.step g.upcoming
    set { g with upcoming := now ++ steps ++ later }
    return c
  | .endTheTurn => do endTheTurn; return c
  | .endCombat => do endCombatPhase; return c
  | .pair a b => do
    let e := (← get).env.withCtx c
    if let (some a, some b) := ((e.refs a).head?, (e.refs b).head?) then
      if e.canPair c.you a b then
        modify fun g => (g.modifyObj a fun ob => { ob with pairedWith := some b }).modifyObj b fun ob =>
          { ob with pairedWith := some a }
    return c
  | .meld a b => do
    let e := (← get).env.withCtx c
    let own (o : ObjId) := (e.g.obj o).live && (e.g.obj o).owner == c.you && e.controller o == c.you
      && (e.g.obj o).kind == .card
    let some x := (e.refs a).find? own | return c
    let some y := (e.select b).find? fun o => own o && o != x | return c
    if (e.g.obj x).card.layout != .meld then return c
    let r ← moveAll [{ obj := x, dest := .exile }, { obj := y, dest := .exile }]
    let g ← get
    if let [some x, some y] := r then
      if (g.obj x).zone == .exile && (g.obj y).zone == .exile then
        if let [some m] ← moveAll [{ obj := x, dest := .battlefield, back := true }] then
          modify fun g => ((g.removeFromZone y (g.obj y).owner .exile).modifyObj y fun ob =>
            { ob with movedTo := some m, lki := some ob.baseChars }).modifyObj m fun ob =>
            { ob with components := [y] }
          return { c with it := [m], num := 1 }
    return c
  | .unlockDoor s => do
    let e := (← get).env.withCtx c
    for o in e.acting s do
      let ds := (e.g.obj o).designations
      let locked := [("left door", false, "left unlocked"), ("right door", true, "right unlocked")].filter
        fun (_, _, tag) => !ds.contains tag
      if let some right ← chooseOne c.you (.choose o) (locked.map fun (l, r, _) => (.label l, r)) then
        unlockHalf c.you o right
    return c
  | .lockDoor s => do
    let e := (← get).env.withCtx c
    for o in e.acting s do
      let ds := (e.g.obj o).designations
      let open_ := [("left door", "left unlocked"), ("right door", "right unlocked")].filter
        fun (_, tag) => ds.contains tag
      if let some tag ← chooseOne c.you (.choose o) (open_.map fun (l, tag) => (.label l, tag)) then
        modify fun g => g.modifyObj o fun ob => { ob with designations := ob.designations.erase tag }
    return c
  | .becomeCopy s r ms d => do
    let e := (← get).env.withCtx c
    let some x := (e.refs r).head? | return { c with it := [], num := 0 }
    let os := e.acting s
    for o in os do
      let now ← get
      addLasting (.copy [o] ((e.g.current x).toCopy.except (ms.map (Mod.freeze e)) (now.current o).copiable)) c d
    return { c with it := os, num := os.length }
  | .changeText s kinds d => do
    let e := (← get).env.withCtx c
    let pairs : List (Choice × WordKind × Nat) := kinds.flatMap fun k => match k with
      | .color => Color.all.zipIdx.map fun (x, i) => (.color x, k, i)
      | .basicLand => LandType.basics.zipIdx.map fun (x, i) => (.label x.1, k, i)
      | .creature => CreatureType.table.zipIdx.map fun ((_, x), i) => (.creatureType x, k, i)
    let some (kind, i) ← chooseOne c.you (.choose c.source) pairs | return c
    let some (_, j) ← chooseOne c.you (.choose c.source) (pairs.filter fun (_, k, j) => k == kind && j != i) | return c
    let change : Option Reword := match kind with
      | .color => return .color (← Color.all[i]?) (← Color.all[j]?)
      | .basicLand => return .land (← LandType.basics[i]?).2 (← LandType.basics[j]?).2
      | .creature => return .creature (← CreatureType.table[i]?).2 (← CreatureType.table[j]?).2
    let os := e.acting s
    if let some r := change then addLasting (.modify os [.reword r]) c d
    return { c with it := os, num := os.length }
  | .exchangeText a b d => do
    let e := (← get).env.withCtx c
    if let (some a, some b) := ((e.refs a).head?, (e.refs b).head?) then
      if (e.g.obj a).live && (e.g.obj b).live && a != b then
        let (ta, tb) := (e.g.textOf a, e.g.textOf b)
        addLasting (.modify [a] [.rulesText tb]) c d
        addLasting (.modify [b] [.rulesText ta]) c d
    return c
  | .createNamed w n name => do
    let e := (← get).env.withCtx c
    let faces := e.g.knownCards.flatMap fun k => k.parts.map (·.copiable)
    let some face := faces.find? (·.name == name) | return { c with it := [], num := 0 }
    let mut all : List ObjId := []
    for p in e.players w do all := all ++ (← createTokens p (e.nat n) face)
    return { c with it := all, num := all.length }
  | .nameCard f among => do
    let e := (← get).env.withCtx c
    let names := (e.g.cardNames e f).filter fun s => among.isEmpty || among.contains s
    if let some s ← chooseOne c.you .nameCard (names.map fun s => (.cardName s, s)) then
      modify fun g => g.modifyObj c.source fun ob => { ob with chosenName := some s }
    return c
  | .chooseValue v => do
    (← chooseAs c.you v).store c.source
    return c
  | .noteCard s on => do
    let e := (← get).env.withCtx c
    if let some x := (e.select s).head? then
      for o in e.acting on do modify fun g => g.modifyObj o fun ob => { ob with notedCard := some (e.g.obj x).card }
    return c
  | .castOracleCopy noted free => do
    let g ← get
    let me := g.obj c.source
    let card := if noted then me.notedCard else
      me.chosenName.bind fun s => g.knownCards.find? fun k => k.parts.any (·.copiable.name == s)
    let some card := card | return { c with it := [], num := 0 }
    offerCopy act c card free
  | .exchangeControl a b => do
    let e := (← get).env.withCtx c
    -- two targets of the same word "target", or one of each
    let pair := if a == b then e.refs a else (e.refs a).take 1 ++ (e.refs b).take 1
    if let [a, b] := pair then
      let ok (o : ObjId) := (e.g.obj o).live && (e.g.obj o).zone == .battlefield
      let (p, q) := (e.controller a, e.controller b)
      if ok a && ok b && p != q then
        addLasting (.modify [a] [.control .you]) { c with you := q } .forever
        addLasting (.modify [b] [.control .you]) { c with you := p } .forever
    return c
  | .exchangeLifeWith w r s => do
    let e := (← get).env.withCtx c
    if let (some p, some o) := (e.player? w, (e.refs r).head?) then
      if let some v := e.readStat s o then
        let life := (e.g.player p).life
        setLife p v
        let set : Mod := if s == .toughness then .setPT none (some (.lit life)) else .setPT (some (.lit life)) none
        addLasting (.modify [o] [set]) c .forever
    return c
  | .exchangeLife w => do
    let e := (← get).env.withCtx c
    if let some p := e.player? w then
      let (mine, theirs) := ((e.g.player c.you).life, (e.g.player p).life)
      setLife c.you theirs
      setLife p mine
    return c
  | .controlNextTurn w => do
    for p in ((← get).env.withCtx c).players w do
      modify fun g => g.modifyPlayer p fun q => { q with nextController := some c.you }
    return c
  | .skipNext w s => do
    for p in ((← get).env.withCtx c).players w do
      modify fun g => g.modifyPlayer p fun q => { q with skips := q.skips ++ [s] }
    return c
  | .skipTurn w => do
    for p in ((← get).env.withCtx c).players w do
      modify fun g => g.modifyPlayer p fun q => { q with skipTurns := q.skipTurns + 1 }
    return c
  | .venture into => do ventureInto c.you into; return c
  | .takeInitiative w => do
    if let some p := ((← get).env.withCtx c).player? w then
      modify fun g =>
        let g : Game := g.apnap.foldl (init := g) fun g p => g.modifyPlayer p fun q =>
          { q with designations := q.designations.filter (· != "initiative") }
        g.modifyPlayer p fun q => { q with designations := "initiative" :: q.designations }
      -- "Whenever a player takes the initiative, that player ventures into Undercity"
      modify fun g => { g with pending := g.pending ++ [{
        body := Body.of (.venture (some Dungeon.undercity.name)), key := { obj := g.objs.size }
        ctx := { you := p, source := g.objs.size } }] }
    return c
  | .stoppable w cost eff => do
    let start := (← get).clock
    let c' ← execWith act c eff
    modify fun g => { g with lasting := g.lasting.map fun l =>
      if l.id ≥ start then { l with stop := some (w, cost, start) } else l }
    return c'
  | .controlDuring w eff => do
    let some p := (((← get).env.withCtx c).players w).head? | return c
    let before := (← get).control
    modify fun g => { g with control := some (p, c.you) }
    let c' ← execWith act c eff
    modify fun g => { g with control := before }
    return c'
  | .dilemma eff => do
    let e := (← get).env.withCtx c
    let p := c.currentPlayer.getD c.you
    let extra := (e.playerQualities p).foldl (fun n (q, _) => match q with | .extraDilemmas k => n + k | _ => n) 0
    let mut r := c
    for _ in List.range (1 + extra) do r ← execWith act { r with currentPlayer := c.currentPlayer } eff
    return r
  | .rule s d => do addLasting (.rule s) c d; return c
  | .nextSpell f ms d => do addLasting (.nextSpell f ms) c d; return c
  | .vote la a lb b => do
    let mut forA := 0
    let mut forB := 0
    for p in (← get).turnOrderFrom c.you do
      -- a player with additional votes casts them all at this time (701.38d)
      let extra := ((← get).env.playerQualities p).foldl (init := 0) fun n (q, _) =>
        match q with | .extraVotes k => n + k | _ => n
      for i in List.range (1 + extra) do
        for v in ← choose p (.choose c.source) [(.label la, true), (.label lb, false)] (if i == 0 then 1 else 0) 1 do
          if v then forA := forA + 1 else forB := forB + 1
    if forA > forB then execWith act { c with num := forA } a else execWith act { c with num := forB } b
  | .clash won => do
    let g ← get
    match ← chooseOne c.you (.choose c.source) ((g.opponents c.you).map fun p => (.player p, p)) with
    | none => return c
    | some opp =>
      let e := g.env
      let tops := (g.apnap.filter fun p => p == c.you || p == opp).flatMap fun p =>
        ((g.player p).library.take 1).map (p, ·)
      reveal (tops.map (·.2))
      let value (p : PlayerId) : Int := match tops.lookup p with
        | some o => e.manaValue o
        | none => -1
      let mut down : List ObjId := []
      for (p, o) in tops do
        if (← choose p .scryBottom [(.object o, o)] 0 1) == [o] then down := down ++ [o]
      let _ ← moveAll (down.map fun o => { obj := o, dest := .library, atBottom := true })
      if value c.you > value opp then execWith act { c with num := 1 } won else return { c with num := 0 }
  | .timeTravel => do
    let e := (← get).env
    let time : CounterKind := .named "time"
    let mine := ((e.visible .battlefield).filter fun o => e.controller o == c.you) ++
      e.g.exile.filter fun o => (e.g.obj o).owner == c.you && (e.chars o).hasKeyword .suspend
    let mine := mine.filter fun o => (e.g.obj o).counter time > 0
    let os ← choose c.you (.choose c.source) (mine.map fun o => (.object o, o)) 0 mine.length
    for o in os do
      let more ← choose c.you (.choose c.source) [(.label "add", true), (.label "remove", false)] 1 1
      if more.headD true then putCounters c.you [o] time 1 else let _ ← removeCounters o time 1
    return { c with it := os }
  | .flipCoins n => do
    return { c with num := ← countHeads c.you (((← get).env.withCtx c).nat n) }
  | .flipCoin won lost => do
    if ← flipCoin c.you then execWith act { c with num := 1 } won
    else execWith act { c with num := 0 } lost
  | .rollDie sides e => do
    let mut c := c
    for _ in List.range 100 do
      let rolls ← rollDice act c.you c.source 1 sides 0
      c ← execWith act { c with num := (rolls.map (·.2)).sum, rolls, rollAgain := false } e
      if !c.rollAgain then break
    return { c with rollAgain := false }
  | .rollDice n sides ignore e => do
    let k := ((← get).env.withCtx c).nat n
    let mut c := c
    for _ in List.range 100 do
      let rolls ← rollDice act c.you c.source k sides ignore
      c ← execWith act { c with num := (rolls.map (·.2)).sum, rolls, rollAgain := false } e
      if !c.rollAgain then break
    return { c with rollAgain := false }
  | .rollAgain => return { c with rollAgain := true }
  | .storeRolls r => do
    for o in ((← get).env.withCtx c).refs r do
      modify fun g => g.modifyObj o fun ob => { ob with stored := ob.stored ++ c.rolls }
    return c
  | .rerollStored r => do
    for o in ((← get).env.withCtx c).refs r do
      let old := ((← get).obj o).stored
      let picked ← choose c.you (.choose c.source) (old.zipIdx.map fun (_, i) => (.mode i, i)) 0 old.length
      let mut new : List (Nat × Int) := []
      for i in picked do
        if let some (sides, _) := old[i]? then
          new := new ++ (← rollDice act c.you c.source 1 sides 0)
      let kept := (old.zipIdx.filter fun (_, i) => !picked.contains i).map (·.1)
      modify fun g => g.modifyObj o fun ob => { ob with stored := kept ++ new }
    return c
  | .drawGame => do
    modify fun g => { g with outcome := some .draw, stage := .over }
    return c
  | .winGame w => do
    for p in ((← get).env.withCtx c).players w do winGame p
    return c
  | .loseGame w => do
    loseGame (((← get).env.withCtx c).players w)
    return c
  | .winAndLose ws ls => do
    let e := (← get).env.withCtx c
    winAndLose (e.players ws) (e.players ls) winGame
    return c
  | .radiation => do
    let you := c.you
    let n := getCount ((← get).player you).counters .rad
    let os ← mill you n
    let e := (← get).env.withCtx { c with it := os }
    let k := (e.select (.only (.ref .it) (~~~(.type .land)))).length
    if e.playerHas you .radiationHeals then let _ ← gainLife you k
    else
      let lost ← loseLife [you] k
      modify fun g => g.modifyPlayer you fun p =>
        { p with stats.lostToRadiation := p.stats.lostToRadiation + lost }
    modify fun g => g.modifyPlayer you fun p =>
      { p with counters := setCount p.counters .rad (getCount p.counters .rad - k) }
    return { c with it := os, num := (k : Nat) }
  | .becomeMonarch w => do
    if let some p := ((← get).env.withCtx c).player? w then
      modify fun g => { g with monarch := some p }
    return c
  | .setDay night => do
    setNight night
    return c

/-! ## Mana abilities -/

/-- Activate a mana ability (605.3).  It doesn't use the stack: costs are paid and its effect happens
at once (605.3b).  Mana abilities can have costs paid with other mana abilities; the first argument
bounds how deeply they are nested. -/
@[cr "605.3" "605.3a" "605.3b" "605.4" "605.4a" "106.11" "106.12"]
def activateMana : Nat → ManaActivator
  | 0 => { run := fun _ _ => throw .tooDeep, follow := throw .tooDeep }
  | depth + 1 => {
  -- what a replacement effect adds to an event follows immediately (615.5)
  follow := do
    for _ in List.range 100 do
      match (← get).followUps with
      | [] => break
      | (c, e) :: rest =>
        modify fun g => { g with followUps := rest }
        let _ ← execWith (activateMana depth) c e
  run := fun who key => do
    let e := (← get).env
    let some (i, a) := (e.activatable who true).find? (·.1.key == key)
      | illegal "can't activate that"
    let c := { ctxFor e.g who key.obj i.granter with cast := {} }
    let hasX := a.cost.any fun | .mana m => m.hasX | .removeXCounters _ => true | _ => false
    let most := a.cost.foldl (init := 99) fun n c => match c with
      | .removeXCounters k => min n ((e.g.obj key.obj).counter k)
      | _ => n
    let x ← if hasX then number who (.valueOfX key.obj) 0 most else pure 0
    let c := { c with cast := { x } }
    let (more, less, lessBy) := e.abilityCostChanges who i a
    let paid ← payAll (activateMana depth) who c a.cost (.activate key.obj (e.keywordOf key)) more less (lessBy := lessBy)
    let c := { c with cast := { (← get).paidWith c.cast paid.objs with manaSpent := paid.mana.map (·.type) }
                      tappedForMana := a.cost.contains .tap
                      began := (← get).clock }
    modify fun g => { g with
      uses := addCount g.uses key 1, spent := if a.once then g.spent ++ [key] else g.spent }
    let some modes ← chooseModes key.obj key.obj key a.body c | illegal "no mode"
    let mut c := c
    let unspent := ((← get).player who).mana.length
    for k in modes do
      if let some m := a.body.modes[k]? then c ← execWith (activateMana depth) c m.effect
    let old := (← get).pending.length
    let made := ((← get).player who).mana.drop unspent
    notice (← get).env (.did .activate who (some key.obj) none 0 [] ::
      if a.cost.contains .tap then [.tappedForMana who key.obj (made.map (·.type))] else [])
    -- triggered mana abilities resolve at once, without using the stack (605.4a)
    let g ← get
    let new := g.pending.drop old
    set { g with pending := g.pending.take old ++ new.filter fun (t : Pending) => !t.body.couldBeMana }
    for t in new.filter (·.body.couldBeMana) do
      for m in t.body.modes do let _ ← execWith (activateMana depth) t.ctx m.effect }

/-- The activator used outside of mana abilities. -/
def manaAct : ManaActivator := activateMana 8

def exec : Ctx → Effect → M Ctx := execWith manaAct

/-! ## Resolving the top object of the stack -/

/-- Keep only the targets that are still legal (608.2b), and the parts of a division that go with
them. -/
@[cr "608.2b" "115.7e"]
def recheckTargets (e : Env) (src about : ObjId) (m : Mode) (mc : ModeChoice) (c : Ctx) :
    ModeChoice :=
  let step := fun (acc : List (List Target) × List (List Nat)) (x : List Target × Nat) =>
    let (ts, slot) := x
    let spec := m.targets[slot]?.getD {}
    let ec := e.withCtx { c with targets := acc.1 }
    let ds := mc.division.getD slot []
    -- "two target creatures controlled by different players": both are illegal if that's no longer so, and
    -- something that has left still counts for the others, as it last was
    let kept := (ts.zipIdx).filter fun (t, i) => ec.canTarget src about spec t &&
      (!spec.grouped || (ts.zipIdx).all fun (u, j) => i == j || ec.compatible spec [u] t)
    -- targets whose total has become too large are all illegal
    let kept : List (Target × Nat) := match spec.totalAtMost, kept.getLast? with
      | some _, some (t, _) => if ec.compatible { spec with sharingType := false, sharingCardType := false }
          ((kept.map (·.1)).dropLast) t then kept else []
      | _, _ => kept
    (acc.1 ++ [kept.map (·.1)], acc.2 ++ [if ds.isEmpty then [] else kept.map fun (_, i) => ds.getD i 0])
  let (targets, division) := mc.targets.zipIdx.foldl step ([], [])
  { mc with targets, division }

/-- Follow the instructions of a spell or ability, mode by mode in printed order. -/
@[cr "608.2a" "608.2b" "608.2c" "700.2h" "603.4"]
def followBody (o about : ObjId) (b : Body) (c : Ctx) : M Bool := do
  let g ← get
  let e := g.env
  let old := (g.obj o).cast.modes
  let c := { c with began := g.clock }
  let now := old.map fun mc => match b.modes[mc.index]? with
    | some m => recheckTargets e o about m mc c
    | none => mc
  let count (ms : List ModeChoice) := (ms.flatMap (·.targets.flatten)).length
  -- if every target is illegal, it doesn't resolve
  if count old > 0 && count now == 0 then return false
  let mut c := c
  for mc in now do
    if let some m := b.modes[mc.index]? then
      if (← get).outcome.isNone then
        c ← exec { c with targets := mc.targets, division := mc.division } m.effect
        manaAct.follow
  return true

/-- What happens at the beginning of the next end step to a permanent that was cast one of these ways. -/
@[cr "702.109a" "702.152a" "702.185a" "702.185b"]
def endOfTurnFates : List (String × Effect) := [
  ("dashed", .toHand (.ref .self)),
  ("blitzed", .sacrificeThose (.ref .self)),
  -- a warped card may be cast from exile on a later turn
  ("warped", .exile (.ref .self) >>
    .mayPlay (.ref .self) { zone := .exile, cond := ~~~(.isA .selfCard .arrivedThisTurn) } .forever)]

/-- Resolve the top object of the stack (608). -/
@[cr "110.2b" "400.7b" "603.7g" "607.2c" "608.1" "608.2" "608.2a" "608.2b" "701.27g" "608.2m" "608.2n" "608.3" "608.3a" "608.3b" "608.3d" "608.3e"
     "608.3f" "608.3g" "303.4a" "405.5" "603.4" "307.1" "304.1" "302.1" "301.1" "303.1" "306.1"
     "310.1" "702.103e" "702.131a" "702.190b" "702.140b"]
def resolveTop : M Unit := do
  let g ← get
  let some o := g.stack.head? | return
  let e := g.env
  let ob := g.obj o
  -- somebody else may control the spell now, and will control the permanent it becomes (110.2b)
  let who := e.controller o
  match ob.text with
  | some t =>
    let k := getCount g.resolutions t.key + 1
    let c := { t.ctx with cast := if t.triggered then { t.ctx.cast with modes := ob.cast.modes }
                                  else ob.cast
                          timesResolved := k }
    set { g with resolutions := setCount g.resolutions t.key k }
    -- the intervening "if" is checked again (603.4)
    if (e.withCtx c).cond t.condition then
      -- a delayed triggered ability counts from when it was created (701.27g)
      let put := if t.key.index < 100000 then some (g.obj o).timestamp else t.ctx.put
      let c := { c with put, key := t.key }
      let _ ← followBody o c.source t.body c
      -- what this ability put onto the battlefield is linked to its source (607.2c)
      modify fun now => { now with objs := now.battlefield.foldl (init := now.objs) fun a x =>
        if x < g.objs.size then a else a.modify x fun ob =>
          { ob with madeBy := ob.madeBy.orElse fun _ => some c.source } }
    if ((← get).obj o).live then cease o
  | none =>
    let ch := e.chars o
    let c : Ctx := { you := who, source := o, cast := ob.cast }
    if ch.isPermanentCard then
      -- a permanent spell becomes a permanent; an Aura needs its target to still be legal
      let b := ch.spellBody
      let host := match ob.cast.modes, b.modes with
        | [mc], [m] => (recheckTargets e o o m mc c).targets.flatten.head?
        | _, _ => none
      let bestowed := ob.cast.tags.contains "bestowed"
      if ch.isAura && host.isNone && ob.cast.wasCast && !bestowed then leaveStack o false
      else
        -- a bestowed Aura spell without a legal target resolves as a creature spell (702.103e)
        if bestowed && host.isNone then modify fun g => g.modifyObj o fun ob => ob.unbestow
        -- a mutating creature spell with a legal target merges with it instead (702.140)
        if ob.cast.tags.contains "mutating" then
          if let some (.object t) := host then
            merge who o t
            return
        -- a spell cast with sneak enters attacking in place of the creature that was returned
        let sneak := ob.cast.tags.contains "sneak"
        let places ← if sneak then attackPlaces c true else pure []
        let attacking := places.head?
        let counters := if ob.cast.wasCast && ch.isCreature then ob.cast.counters else []
        let r ← moveAll [{ obj := o, dest := .battlefield, attachTo := if ch.isAura then host else none
                           tapped := sneak, attacking, counters, by_ := some who }]
        -- dash, blitz and warp: something happens to it at the beginning of the next end step
        if let [some new] := r then
          modify (·.rename o new)
          -- abilities that static abilities gave to the spell stay with the permanent (400.7b)
          for (_, sc, s) in e.g.statics e.v do
            if let .modifyIn .stack f ms := s then
              if (e.withCtx sc).sat f o then
                let given := ms.filter (· matches .addAbility _)
                if !given.isEmpty then addLasting (.modify [new] given) sc .forever
          for (tag, eff) in endOfTurnFates do
            if ob.cast.tags.contains tag then
              addLasting (.trigger (.begins .endStep .each) (Body.of eff) true)
                { you := who, source := new } .forever
        -- if it couldn't enter, it's put into its owner's graveyard (608.3e)
        if ((← get).obj o).live && ((← get).obj o).zone == .stack then leaveStack o false
    else
      -- ascend on an instant or sorcery (702.131a)
      if ch.hasKeyword .ascend then
        let mine := (e.visible .battlefield).filter fun x => e.controller x == who
        if mine.length ≥ 10 then modify fun g => g.modifyPlayer who fun p =>
          { p with designations := ("city's blessing" :: p.designations).eraseDups }
      -- a spell that doesn't resolve can't be bought back, go on an adventure and so on (608.2b)
      let resolved ← followBody o o ch.spellBody c
      leaveStack o resolved

end MTG
