import MTG.Test.LorwynRulings

/-! # Scenarios for The Hobbit: what the files of this folder share -/

namespace MTG.Test.HOB
open MTG.Cards

/-- Two artifacts.  Together with a legendary storied creature they are enough for an enduring story. -/
def tale : List String := ["Thrór's Map", "Key to the Side-Door"]
/-- Seven cards, for a graveyard. -/
def seven : List String := List.replicate 7 "Forest"

/-- On to your own next first main phase. -/
def nextMain : List Say := [.wait .endStep, .wait .upkeep true, .wait .main1 true]

/-- Is the card that has this adventure in exile? -/
def away (r : Result) (adventure : String) : Bool :=
  r.game.exile.any fun o => (r.game.obj o).card.back.any (·.name == adventure)
def yours (r : Result) (n : String) : Nat := r.count .battlefield n (some 0)
def theirs (r : Result) (n : String) : Nat := r.count .battlefield n (some 1)
/-- What's in someone's graveyard under this name. -/
def yardOf (r : Result) (n : String) (p : PlayerId) : Nat := r.count .graveyard n (some p)
def yardSize (r : Result) (p : PlayerId) : Nat := (r.game.player p).graveyard.length
/-- What's in exile under this name, face down or not. -/
def inExile (r : Result) (n : String) : Nat := r.game.exile.countP fun o => (r.game.obj o).card.name == n
/-- Unspent mana. -/
def floating (r : Result) (p : PlayerId := 0) : Nat := (r.game.player p).mana.length
def hasStory (r : Result) (p : PlayerId := 0) : Bool := (r.game.player p).designations.contains "enduring story"
def isType (r : Result) (n : String) (t : CardType) : Bool :=
  (r.named .battlefield n).any fun o => (r.game.env.chars o).hasType t
/-- Is the first permanent with this name attached to the first with that one? -/
def on (r : Result) (a b : String) : Bool :=
  (r.named .battlefield a).any fun x => (r.game.obj x).attachedTo == ((r.named .battlefield b).head?.map .object)

/-- The script contains something that can't be done. -/
def impossible (t : Test) : Test := { t with unfinished := true }

end MTG.Test.HOB
