import MTG.Cards.FDN
import MTG.Cards.ECL

/-! # The cards of all sets -/

namespace MTG.Cards

def sets : List (String × List (Nat × Card)) := [("FDN", FDN), ("ECL", ECL)]

/-- Every card once, even if several sets have it. -/
def allCards : List Card :=
  let new := ECL.filter fun (_, c) => !FDN.any (·.2.name == c.name)
  (FDN ++ new).map (·.2)

/-- Look up a card by name. -/
def named (s : String) : Card :=
  (allCards.find? (·.name == s)).getD { front := { name := s!"no card named {s}" } }

end MTG.Cards
