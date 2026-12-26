import MTG.Test.Foundations
import MTG.Test.EveryCard

/-!
# The test driver

* `lake test` runs every scenario and a few random games;
* `lake test -- cards PART PARTS` plays each Foundations card once (one part of the list);
* `lake test -- trace NAME` prints every question and answer of one scenario;
* `lake test -- fuzz FIRST COUNT [PLAYERS]` plays random games with the given seeds.
-/

open MTG.Test

def scenarios (names : List String) : IO Bool := do
  let all := ruleTests ++ cardTests
  let chosen := if names.isEmpty then all else all.filter fun t => names.contains t.name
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

def main (args : List String) : IO UInt32 := do
  let ok ← match args with
    | "fuzz" :: a :: b :: rest =>
      fuzz (a.toNat?.getD 0) (b.toNat?.getD 10) ((rest.head?.bind (·.toNat?)).getD 2)
        (rest.contains "commander")
    | "trace" :: names => do
      for t in ruleTests ++ cardTests do if names.contains t.name then t.trace
      pure true
    | ["cards", a, b] => cards (a.toNat?.getD 0) (b.toNat?.getD 1)
    | [] => do
      let a := (← scenarios []) && (← checker) && (← cards 0 1)
      let b ← fuzz 0 5 2 false
      pure (a && b)
    | names => scenarios names
  return if ok then 0 else 1
