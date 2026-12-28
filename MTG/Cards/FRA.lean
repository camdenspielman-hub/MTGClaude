import MTG.Cards.ECL
import MTG.Cards.FRA.White
import MTG.Cards.FRA.Blue
import MTG.Cards.FRA.Black
import MTG.Cards.FRA.Red
import MTG.Cards.FRA.Green
import MTG.Cards.FRA.Gold
import MTG.Cards.FRA.Other

/-! # Reality Fracture -/

namespace MTG.Cards

/-- Every card in the set, with its collector number. -/
def FRA : List (Nat × Card) := cards_in% FRA

end MTG.Cards
