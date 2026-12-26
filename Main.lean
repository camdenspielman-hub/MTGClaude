import MTG.Cards.All
import MTG.Test.Fuzz

/-! # Command line: list the cards, or watch a game between two random players -/

open MTG MTG.Cards

def symbolText : ManaSymbol → String
  | .generic n => s!"\{{n}}"
  | s => (reprStr s).replace "MTG." ""

/-- One face of a card on a line: number, name, cost, types, power, toughness, loyalty, keywords, abilities. -/
def faceLine (n : Nat) (f : Face) : String :=
  let opt {α} [ToString α] (x : Option α) := (x.map toString).getD ""
  let last (s : String) := (s.splitOn ".").getLastD s
  let kinds := f.abilities.filterMap fun | .keyword k => some (last (reprStr k.kind)) | _ => none
  let words := f.line.supertypes.map (last ∘ reprStr) ++ f.line.types.map (last ∘ reprStr) ++
    f.line.subtypes.map fun t => last (reprStr t)
  let cost := match f.manaCost with
    | none => "none"
    | some m => s!"{m.manaValue} {m.map (last ∘ symbolText)}"
  "\t".intercalate [toString n, f.name, cost, ",".intercalate (words.map (·.replace ")" "")),
    opt f.power, opt f.toughness, opt f.loyalty, ",".intercalate kinds, toString f.abilities.length,
    ",".intercalate ((Color.all.filter f.colors.contains).map (last ∘ reprStr))]

/-! ## Watching a random game -/

/-- What an answer looks like to a spectator, if it's worth telling. -/
def tell (g : Game) (q : Query) (answer : List Nat) : Option String :=
  match q with
  | .choose who why opts _ _ =>
    let names := answer.map fun i => (opts[i]?.map (Choice.describe g)).getD "?"
    let what := ", ".intercalate names
    if names.isEmpty then none else
    match why with
    | .priority => if what == "pass" then none else some s!"player {who}: {what}"
    | .attackers | .blockers => some s!"player {who}: {what}"
    | .target s _ => some s!"player {who}: {nameOf g s} targets {what}"
    | .modes s => some s!"player {who}: {nameOf g s}, {what}"
    | _ => none
  | _ => none

/-- Two random players at a table, and a spectator who writes down what happens. -/
def spectated : Prog.Agent Game ((List Rng × Rng) × List String) := fun g q (s, log) =>
  let (a, s) := table (fun _ => randomCore) g q s
  let l : List Nat := match q, a with | .choose .., a => a.1.map (·.val) | _, _ => []
  (a, s, match tell g q l with | some s => s :: log | none => log)

def board (g : Game) : String :=
  let e := g.env
  let perm (o : ObjId) := let c := e.chars o
    s!"{c.name}{match c.power, c.toughness with | some p, some t => s!" {p}/{t}" | _, _ => ""}"
  "\n".intercalate <| (List.range g.numPlayers).map fun p =>
    let mine := (e.visible .battlefield).filter (e.controller · == p)
    let lands := (mine.filter fun o => (e.chars o).isLand).length
    let rest := ((mine.filter fun o => !(e.chars o).isLand).map perm)
    s!"  player {p}: {(g.player p).life} life, {(g.player p).hand.length} cards in hand, {lands} lands; {
      ", ".intercalate rest}"

def watch (seed : Nat) : IO UInt32 := do
  let r : Rng := { state := lcg (seed * 7919 + 13) }
  let (a, r₁) := MTG.Test.randomDeck r
  let (b, r₂) := MTG.Test.randomDeck r₁
  let mut s : List Rng × Rng := ([a.length, b.length].map fun n => { state := lcg (r₂.state + n) }, r₂)
  let mut g := Game.start [(a, []), (b, [])]
  let mut turn := 0
  for _ in List.range 6000 do
    if g.stage == .over then break
    let (res, s', log) := g.tick.run spectated (s, [])
    s := s'
    match res with
    | .error e => IO.println s!"stopped: {reprStr e}"; return 1
    | .ok g' =>
      if g'.turn != turn then
        turn := g'.turn
        IO.println s!"\nTurn {turn}, player {g'.active}\n{board g'}"
      for l in log.reverse do IO.println s!"    {l}"
      g := g'
  IO.println s!"\n{match g.outcome with
    | some (.winner p) => s!"Player {p} wins."
    | some .draw => "The game is a draw."
    | none => "Unfinished."}"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "cards" :: only =>
    for (set, cards) in sets do
      if only.isEmpty || only.contains set then
        for (n, c) in cards do
          IO.println (faceLine n c.front)
          if let some f := c.back then IO.println (faceLine n f)
    return 0
  | ["watch"] => watch 1
  | ["watch", seed] => watch (seed.toNat?.getD 1)
  | _ =>
    IO.println "usage: mtg cards [SET]   list the cards of FDN and ECL, or of one of them\n       mtg watch [SEED]  watch two random players"
    return 1
