import MTG.Combat
import MTG.Text

/-!
# Loops (104.4b, 733)

Nothing can recognize every loop: whether the mandatory actions in a game ever come to an end is as hard as
the halting problem (Churchill, Biderman and Herrick, "Magic: The Gathering is Turing Complete", 2019).  So
there are two tests.

* A game in which nobody does or chooses anything is a draw once the same things have happened several times
  and every number that changed keeps growing (`Game.looping`).  Numbers count as growing only when they are
  past every number written on a card, so that "if you have 40 or more life" can't end the loop later.
* Otherwise the game is a draw after `Format.patience` such steps in a row.
-/

namespace MTG

/-! ## What the game looks like -/

/-- Everything about an object but its numbers and what it refers to. -/
def Env.sight (e : Env) (o : ObjId) : Sight :=
  let ob := e.g.obj o
  let c := e.chars o
  { name := c.name, controller := e.controller o, owner := ob.owner, zone := ob.zone
    types := c.types, subtypes := c.subtypes, colors := c.colors, abilities := c.abilities.map (·.ability)
    counters := ob.counters.map (·.1)
    flags := [ob.tapped, ob.faceDown, ob.back, ob.phasedOut, ob.sick, ob.deathtouched]
    designations := ob.designations, body := ob.text.map (·.body) }

/-- The numbers of an object. -/
def Env.sizesOf (e : Env) (o : ObjId) : List Int :=
  let ob := e.g.obj o
  let c := e.chars o
  [c.power.getD 0, c.toughness.getD 0, ob.damage] ++ ob.counters.map fun (_, n) => (n : Int)

/-- A picture of the whole game.  Objects that look the same are counted, not listed. -/
def Game.snapshot (g : Game) (who : Option (PlayerId × Nat) := none) : Snapshot :=
  let e := g.env
  let places := g.battlefield ++ g.exile
  let seen := (places ++ g.stack).map fun o => (o, e.sight o)
  let kinds := ((seen.map (·.2)).eraseDups).mergeSort fun a b => a.name ≤ b.name
  let index (o : ObjId) : Option Nat := (seen.find? (·.1 == o)).bind fun (_, s) => kinds.idxOf? s
  let aim (t : Target) : Option Nat := match t with | .object o => index o | .player p => some (100000 + p)
  let look (o : ObjId) (s : Sight) : Sight :=
    let ob := g.obj o
    { s with others := (ob.attachedTo.toList.map aim) ++ ob.linked.map index
        ++ (ob.cast.modes.flatMap (·.targets)).flatten.map aim ++ [ob.text.bind fun t => index t.ctx.source] }
  let full := places.filterMap fun o => (seen.find? (·.1 == o)).map fun (_, s) => (look o s, e.sizesOf o)
  let groups := ((full.map (·.1)).eraseDups).mergeSort fun a b => a.name ≤ b.name
  let summary (s : Sight) : List Int :=
    let rows := (full.filter (·.1 == s)).map (·.2)
    let columns := (List.range (rows.headD []).length).map fun i => rows.map fun r => r.getD i 0
    (rows.length : Int) :: columns.flatMap fun c =>
      [c.sum, c.foldl max (c.headD 0), c.foldl min (c.headD 0)]
  let players := g.players.toList
  { turn := g.turn, step := g.step, who, objects := groups
    stack := g.stack.filterMap fun o => (seen.find? (·.1 == o)).map fun (_, s) => look o s
    cards := players.flatMap fun p => [p.library, p.hand, p.graveyard].map fun l =>
      l.map fun o => (g.obj o).card.name
    marks := players.map fun p =>
      (p.lost, p.designations, p.counters.map (·.1), p.mana.map fun u => reprStr u.type)
    waiting := g.pending.map (·.body)
    numbers := groups.flatMap summary ++ players.flatMap (fun p => p.life :: p.counters.map fun (_, n) => (n : Int))
      ++ ([g.command.length, g.lasting.length, g.combat.attackers.length, g.upcoming.length,
           g.extraTurns.length].map Int.ofNat)
      ++ (match (g.stack.head?.bind fun o => (g.obj o).text) with
          | some t => [t.ctx.event.amount, (t.ctx.cast.x : Int)] | none => [0, 0])
    tallies := ([g.creaturesDied, g.permanentsDied, g.deeds.length, g.damageLog.length, g.arrivals.length] ++
      players.flatMap fun p => [p.stats.lifeGained, p.stats.lifeLost, p.stats.cardsDrawn, p.stats.spellsCast,
        p.stats.descended, p.stats.damageTaken]).map Int.ofNat
    special := players.flatMap fun p => [(.tokensCreated, (p.stats.tokensCreated : Int)),
      (.countersOnCreatures, (p.stats.countersOnCreatures : Int))] }

/-! ## Loops of mandatory actions -/

/-- `b` is an earlier picture than `a`, and the same things are going on.  Whatever is among the lowest `low`
objects on the stack hasn't been touched in the meantime, so it makes no difference. -/
def Snapshot.sameShape (low : Nat) (a b : Snapshot) : Bool :=
  let n := b.stack.length - low
  a.turn == b.turn && a.step == b.step && a.who == b.who && b.stack.length ≤ a.stack.length
    && a.stack.take n == b.stack.take n && a.objects == b.objects && a.cards == b.cards
    && a.marks == b.marks && a.waiting == b.waiting

/-- A number seen at regular intervals, the latest value first: it is always the same, or it is past `bound`
and moves away from zero, never more slowly than before. -/
def steady (bound : Nat) (xs : List Int) : Bool :=
  let steps : List Int := (xs.zip xs.tail).map fun (a, b) => a - b
  steps.all (· == 0) ||
    (xs.all (fun x => x.natAbs > bound) &&
      (steps.all (· > 0) && xs.all (· > 0) || steps.all (· < 0) && xs.all (· < 0)) &&
      (steps.zip steps.tail).all fun (a, b) => a.natAbs ≥ b.natAbs)

/-- Two of these numbers don't get closer to each other, so that comparing them will never give another
result. -/
def apart (xs ys : List Int) : Bool :=
  let gaps : List Int := (xs.zip ys).map fun (x, y) => x - y
  (gaps.all (· ≥ 0) || gaps.all (· ≤ 0)) && (gaps.zip gaps.tail).all fun (a, b) => a.natAbs ≥ b.natAbs

/-- The latest pictures show the same things happening `times` times with a period of `n`. -/
def loopsEvery (bound times n : Nat) (seen : List Snapshot) : Bool :=
  let window := seen.take (times * n + 1)
  n > 0 && window.length == times * n + 1 &&
    let low := (window.map (·.stack.length)).foldl min (window.headD default).stack.length
    ((window.zip (window.drop n)).all fun (a, b) => a.sameShape low b) &&
      let samples := (List.range (times + 1)).map fun i => window.getD (i * n) default
      let rows := samples.map fun s => s.numbers ++ s.tallies
      let columns := (List.range (rows.headD []).length).map fun i => rows.map fun r => r.getD i 0
      let moving := columns.filter fun c => c.any (· != c.headD 0)
      rows.all (fun r => r.length == columns.length) && columns.all (steady bound) &&
        moving.all fun c => columns.all (apart c)

/-- Writes down the greatest number in a text, and which statistics of the turn it asks for. -/
private def numberReader : Words (StateM (Nat × List TurnStat)) where
  color := pure
  subtype := pure
  creature := pure
  land := pure
  symbol := pure
  mana := pure
  number n := do modify fun (m, l) => (max n m, l); return n
  integer n := do modify fun (m, l) => (max n.natAbs m, l); return n
  stat s := do modify fun (m, l) => (m, if l.contains s then l else s :: l); return s
  token _ new := pure new

/-- The greatest number written on anything in the game that could matter for what goes on by itself, and the
statistics of the turn that are read there. -/
def Game.written (g : Game) : Nat × List TurnStat :=
  let e := g.env
  let abilities := (e.visible .battlefield ++ g.stack ++ g.exile ++ g.command).flatMap fun o =>
    (e.chars o).abilities.map (·.ability)
  let bodies := g.stack.filterMap (fun o => (g.obj o).text.map (·.body)) ++ g.pending.map (·.body)
  let read : StateM (Nat × List TurnStat) Unit := do
    for a in abilities.eraseDups do let _ ← a.walk numberReader Reword.depth
    for b in bodies.eraseDups do let _ ← b.walk numberReader Reword.depth
  (read.run (0, [])).2

/-- The same things keep happening, and nothing suggests that they will ever stop. -/
@[cr "104.4b" "733.4"]
def Game.looping (g : Game) : Bool :=
  let seen := g.seen
  let periods := (List.range (seen.length / 3 + 1)).filter fun n =>
    n > 0 && match seen[0]?, seen[n]? with
      | some a, some b => a.objects.length == b.objects.length && a.cards == b.cards && a.step == b.step
      | _, _ => false
  !periods.isEmpty && (
    let (number, stats) := g.written
    -- every number in the rules that a player's life or counters are compared with is at most 21
    let bound := 2 * max 21 number
    let seen := seen.map fun s => { s with
      tallies := s.tallies ++ (s.special.filter fun (t, _) => stats.contains t).map (·.2) }
    periods.any fun n => loopsEvery bound 3 n seen)

/-- Called whenever the game has gone one step further without anybody doing or choosing anything.  If it is
in a loop of mandatory actions, it's a draw.  Pictures are taken only after eight such steps in a row. -/
@[cr "104.4b" "733.4"]
def watchForLoop : M Unit := do
  let g ← get
  if g.outcome.isSome then return
  let g := { g with idle := g.idle + 1 }
  if g.idle > g.format.patience then set { g with outcome := some .draw } else
  if g.idle < 8 then set g else
  let g := { g with seen := (g.snapshot :: g.seen).take 200 }
  set (if g.looping then { g with outcome := some .draw } else g)

/-! ## Loops that players make -/

/-- An action, described so that it can be recognized when the same position comes back. -/
def Action.sight (e : Env) : Action → String × Nat × Nat
  | .pass => ("pass", 0, 0)
  | .playLand o n => ("play " ++ (e.chars o).name, n, 0)
  | .cast o n => ("cast " ++ (e.chars o).name, n, 0)
  | .activate k => ("activate " ++ (e.chars k.obj).name, k.index, 0)
  | .turnFaceUp o => ("turn up", o, 0)
  | .setAside o n => ("set aside " ++ (e.chars o).name, n, 0)
  | .unlock o right => ("unlock " ++ (e.chars o).name, if right then 1 else 0, 0)
  | .stopEffect n => ("stop", n, 0)
  | .ignoreEffect o => ("ignore", o, 0)
  | .discardThis o => ("discard " ++ (e.chars o).name, 0, 0)
  | .companion => ("companion", 0, 0)
  | .concede => ("concede", 0, 0)

/-- Actions that a player may not choose now.  If the same position has come back twice because several
players each did something of their own accord, then the active player, or the first of those players in turn
order, must do something else than before (733.3). -/
@[cr "733.3"]
def Game.exhausted (g : Game) (p : PlayerId) (now : Snapshot) : List (String × Nat × Nat) :=
  let same (s : Snapshot) : Bool := { s with tallies := [], special := [] } == { now with tallies := [], special := [] }
  match g.choices.findIdx? fun (s, _) => same s with
  | none => []
  | some _ =>
    let first := (g.choices.reverse.dropWhile fun (s, _) => !same s)
    let before := first.filter fun (s, _) => same s
    let involved := ((first.filter fun (_, _, a) => a.1 != "pass").map (·.2.1)).eraseDups
    if before.length < 2 || involved.length < 2 || (g.apnap.find? involved.contains) != some p then []
    else (before.map (·.2.2)).filter fun a => a.1 != "pass" && before.countP (·.2.2 == a) ≥ 2

end MTG
