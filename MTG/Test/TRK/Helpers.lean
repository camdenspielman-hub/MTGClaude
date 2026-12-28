import MTG.Test.LorwynRulings

/-! # What the scenarios for Star Trek share -/

namespace MTG.Test.TRK
open MTG.Cards

def charge : CounterKind := .named "charge"
def quest : CounterKind := .named "quest"

/-- A Spacecraft that starts with charge counters -/
def charged (n : String) (k : Nat) : Game → Game := withCounters n charge k

/-- Cards that a player owns outside the game -/
def outside (cs : List String) (g : Game) : Game := cs.foldl (fun g n => g.addOutside 0 (c n)) g

/-- Power and toughness of every permanent with this name -/
def pts (r : Result) (n : String) : List (Option Int × Option Int) :=
  (r.named .battlefield n).map fun o => let x := r.game.env.chars o; (x.power, x.toughness)

/-- How many permanents with this name a player controls -/
def controls (r : Result) (p : PlayerId) (n : String) : Nat := r.count .battlefield n (some p)

def isType (r : Result) (n : String) (t : CardType) : Bool :=
  (r.named .battlefield n).any fun o => (r.game.env.chars o).hasType t

/-- This is supposed to be impossible. -/
def cant (t : Test) : Test := { t with unfinished := true }

/-- The end step of the turn it is now -/
def toEnd : List Say := [.wait .endStep]
/-- Your next upkeep -/
def nextUpkeep : List Say := [.wait .endStep, .wait .upkeep true]
/-- The other player attacks with these on their own turn. -/
def theirAttack (names : List String) : List Say := [.wait .main1 true, .attack names]
/-- You wait until the other player has attacked. -/
def attacked : List Say := [.wait .endStep, .wait .upkeep, .wait .declareAttackers]

end MTG.Test.TRK
