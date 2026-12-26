import MTG.Test.Harness

/-!
# Short names for made-up cards

Used by the scenarios for rules that Foundations doesn't exercise.
-/

namespace MTG.Test.Made
open MTG.Cards

def g (n : Nat) : List Cost := [.mana [.generic n]]
def kw (k : KeywordKind) (n : Nat := 0) (cost : List Cost := []) (q : Filter := .any) : Ability :=
  .keyword { kind := k, n, cost, quality := q }
def cr (name : String) (mv : Nat) (p t : Int) (as : List Ability := [])
    (ts : List CreatureType := [.human]) : Card :=
  creature name [.generic mv] { types := [.creature], subtypes := ts.map .creature } p t as
def sorcery (name : String) (mv : Nat) (as : List Ability) : Card :=
  card name [.generic mv] { types := [.sorcery] } as
def instant (name : String) (mv : Nat) (as : List Ability) : Card :=
  card name [.generic mv] { types := [.instant] } as
def wastes (n : Nat) : List Card := List.replicate n forest
def burn (n : Amount) : Ability := spell (damageEach .opponents n)
def bolt (name := "Bolt") (n := 3) : Card := instant name 1 [spell (damageAny n) [anyTarget]]
def kill : Card := instant "Kill" 1 [spell (.destroy T) [tgt .creature]]
/-- A creature that does something for {1}. -/
def doer (name : String) (e : Effect) (ts : List TargetSpec := []) (p t : Int := 2) : Card :=
  cr name 1 p t [act (g 1) e ts]

def k (name : String) (sides : List Side) (script : List (List Say))
    (checks : Result → List (String × Bool)) (unfinished := false) : Test :=
  { name, start := fun _ => position sides, script, checks, unfinished }

def has (r : Result) (z : ZoneKind) (n : String) (p : Option PlayerId := none) : Bool :=
  r.count z n p ≥ 1

end MTG.Test.Made
