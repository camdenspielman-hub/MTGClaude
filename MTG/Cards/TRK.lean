import MTG.Cards.ECL
import MTG.Cards.TRK.White
import MTG.Cards.TRK.Blue
import MTG.Cards.TRK.Black
import MTG.Cards.TRK.Red
import MTG.Cards.TRK.Green
import MTG.Cards.TRK.Gold
import MTG.Cards.TRK.Other

/-! # Star Trek -/

namespace MTG.Cards

/-- Every card in the set, with its collector number. -/
def TRK : List (Nat × Card) := cards_in% TRK

end MTG.Cards
