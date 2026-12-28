import MTG.Cards.ECL
import MTG.Cards.TMT.White
import MTG.Cards.TMT.Blue
import MTG.Cards.TMT.Black
import MTG.Cards.TMT.Red
import MTG.Cards.TMT.Green
import MTG.Cards.TMT.Gold
import MTG.Cards.TMT.Other

/-! # Teenage Mutant Ninja Turtles -/

namespace MTG.Cards

/-- Every card in the set, with its collector number. -/
def TMT : List (Nat × Card) := cards_in% TMT

end MTG.Cards
