import MTG.Theorems
import MTG.Session
import MTG.Commander
import MTG.Cards.Special
import MTG.Cards.All

/-!
# Which rules are formalized where

Run `lake env lean --run MTG/Coverage.lean`, or use `scripts/coverage.py`, which compares this list
with the numbers in `coverage/rules.txt` and the decisions in `coverage/review.tsv`.
-/

open Lean MTG.Rules

/-- Print every citation as `rule <tab> declaration <tab> def or theorem`. -/
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (loadExts := true) #[{ module := `MTG.Theorems }, { module := `MTG.Commander }, { module := `MTG.Cards.Special },
    { module := `MTG.Cards.All }] {}
  for c in citations env do
    let kind := match env.find? c.decl with
      | some (.thmInfo _) => "theorem"
      | _ => "def"
    IO.println s!"{c.rule}\t{c.decl}\t{kind}"
