import MTG.Test.MoreCards
import MTG.Test.Keywords
import MTG.Test.Mechanics
import MTG.Test.MoreKeywords
import MTG.Test.EveryCard
import MTG.Test.Deeds
import MTG.Test.MissingRules
import MTG.Test.MoreCombat
import MTG.Test.Choices
import MTG.Test.Details
import MTG.Test.Copying
import MTG.Test.Whole
import MTG.Test.Remaining
import MTG.Test.Past
import MTG.Test.Order
import MTG.Test.LorwynRulings
import MTG.Test.TMT
import MTG.Test.SOS
import MTG.Test.MSH
import MTG.Test.HOB
import MTG.Test.FRA
import MTG.Test.TRK
import MTG.Test.Sight
import MTG.Test.NewWords

/-!
# The test driver

* `lake test` runs everything below at the same time: all scenarios, all cards, some random games;
* `lake test -- scenarios` runs every scenario, `lake test -- NAME …` the ones named;
* `lake test -- set SET PART PARTS` runs one part of the scenarios for a newer set;
* `lake test -- cards PART PARTS` plays each card once (one part of the list);
* `lake test -- trace NAME` prints every question and answer of one scenario;
* `lake test -- fuzz FIRST COUNT [PLAYERS]` plays random games with the given seeds.
-/

open MTG.Test

/-- The scenarios for each of the newer sets. -/
def setTests : List (String × List Test) :=
  [("TMT", allTMT), ("SOS", allSOS), ("MSH", allMSH), ("HOB", allHOB), ("FRA", allFRA), ("TRK", allTRK)]

def allTests : List Test :=
  ruleTests ++ keywordTests ++ mechanicTests ++ moreKeywordTests ++ cardTests ++ moreCardTests ++
    missingRuleTests ++ deedTests ++ moreCombatTests ++ choiceTests ++ detailTests ++ copyTests ++ wholeTests ++ remainingTests ++ past ++ orderTests ++ sightTests ++ lorwynTests ++ lorwynBlue ++ lorwynBlack ++ lorwynRed ++ lorwynGreen ++ lorwynGold ++ lorwynRulings ++ newWordTests ++
    setTests.flatMap (·.2)

/-- Run the scenarios with these names, or all of them; of those, every `parts`-th one. -/
def scenarios (names : List String) (part : Nat := 0) (parts : Nat := 1) (all := allTests) : IO Bool := do
  let chosen := if names.isEmpty then all else all.filter fun t => names.contains t.name
  let chosen := chosen.zipIdx.filterMap fun (t, i) => if i % parts == part then some t else none
  let mut ok := 0
  for t in chosen do if ← t.run then ok := ok + 1
  IO.println s!"{ok}/{chosen.length} scenarios passed"
  return ok == chosen.length

def fuzz (first count players : Nat) (commander : Bool) : IO Bool := do
  let mut bad := 0
  let mut steps := 0
  let mut finished := 0
  let mut seen : List String := []
  for seed in List.range' first count do
    let r := fuzzGame seed players (commander := commander)
    steps := steps + r.steps
    if r.outcome.isSome then finished := finished + 1
    else if r.problems.isEmpty then IO.println s!"seed {seed}: stopped on turn {r.last.turn} after {r.steps} steps"
    seen := (seen ++ r.seen).eraseDups
    if !r.problems.isEmpty then
      bad := bad + 1
      IO.println s!"seed {seed}: {r.problems}\n{({ game := r.last, left := [] } : Result).describe}"
  IO.println s!"{count} random games ({finished} finished), {steps} steps, {bad} with problems, {
    seen.length} different cards on the stack or battlefield"
  return bad == 0

def cards (part parts : Nat) : IO Bool := do
  let bad := everyCard part parts
  for (n, ps) in bad do IO.println s!"{n}: {ps}"
  IO.println s!"cards, part {part + 1} of {parts}: {bad.length} with problems"
  return bad.isEmpty

def checker : IO Bool := do
  for (n, ok) in corrupted do if !ok then IO.println s!"FAIL invariant checker: {n}"
  return corrupted.all (·.2)

/-- Everything, in parts that run at the same time. -/
def everything : IO Bool := do
  let parts : List (IO Bool) := [checker] ++ (List.range 4).map (scenarios [] · 4) ++ (List.range 4).map (cards · 4) ++
    [fuzz 0 5 2 false, fuzz 200 2 3 false, fuzz 300 3 2 true]
  let tasks ← parts.mapM fun p => IO.asTask (prio := .dedicated) p
  let results ← tasks.mapM fun t => IO.ofExcept t.get
  return results.all id

def main (args : List String) : IO UInt32 := do
  let ok ← match args with
    | ["set", s, a, b] =>
      scenarios [] (a.toNat?.getD 0) (b.toNat?.getD 1) ((setTests.lookup s).getD [])
    | "fuzz" :: a :: b :: rest =>
      fuzz (a.toNat?.getD 0) (b.toNat?.getD 10) ((rest.head?.bind (·.toNat?)).getD 2)
        (rest.contains "commander")
    | "trace" :: names => do
      for t in allTests do if names.contains t.name then t.trace
      pure true
    | ["cards", a, b] => cards (a.toNat?.getD 0) (b.toNat?.getD 1)
    | [] => everything
    | ["scenarios", a, b] => scenarios [] (a.toNat?.getD 0) (b.toNat?.getD 1)
    | ["scenarios"] => do
      let a ← scenarios []
      let b ← checker
      pure (a && b)
    | names => scenarios names
  return if ok then 0 else 1
