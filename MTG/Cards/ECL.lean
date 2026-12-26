import MTG.Cards.FDN
import MTG.Cards.ECL.White
import MTG.Cards.ECL.Blue
import MTG.Cards.ECL.Black
import MTG.Cards.ECL.Red
import MTG.Cards.ECL.Green
import MTG.Cards.ECL.Gold

/-! # Lorwyn Eclipsed -/

namespace MTG.Cards

/-- Every card in the set, with its collector number. -/
def ECL : List (Nat × Card) := cards_in% ECL

end MTG.Cards
