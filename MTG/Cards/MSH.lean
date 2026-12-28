import MTG.Cards.ECL
import MTG.Cards.MSH.White
import MTG.Cards.MSH.Blue
import MTG.Cards.MSH.Black
import MTG.Cards.MSH.Red
import MTG.Cards.MSH.Green
import MTG.Cards.MSH.Gold
import MTG.Cards.MSH.Other

/-! # Marvel Super Heroes -/

namespace MTG.Cards

/-- Every card in the set, with its collector number. -/
def MSH : List (Nat × Card) := cards_in% MSH

end MTG.Cards
