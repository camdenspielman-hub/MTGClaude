import MTG.Cards.FDN
import MTG.Agent

/-! # Command line: list the cards, or watch a game between two random players -/

open MTG MTG.Cards

def symbolText : ManaSymbol → String
  | .generic n => s!"\{{n}}"
  | s => (reprStr s).replace "MTG." ""

/-- One card per line: number, name, cost, types, power, toughness, loyalty, keywords, abilities. -/
def cardLine (n : Nat) (c : Card) : String :=
  let f := c.front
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

def main (args : List String) : IO UInt32 := do
  match args with
  | ["cards"] =>
    for (n, c) in FDN do IO.println (cardLine n c)
    return 0
  | _ =>
    IO.println "usage: mtg cards"
    return 1
