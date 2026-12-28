import MTG.Cards.ECL
import MTG.Cards.HOB.White
import MTG.Cards.HOB.Blue
import MTG.Cards.HOB.Black
import MTG.Cards.HOB.Red
import MTG.Cards.HOB.Green
import MTG.Cards.HOB.Gold
import MTG.Cards.HOB.Other

/-! # The Hobbit -/

namespace MTG.Cards

/-- Every card in the set, with its collector number. -/
def HOB : List (Nat × Card) := cards_in% HOB

end MTG.Cards
