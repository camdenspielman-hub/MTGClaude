import MTG.Cards.ECL
import MTG.Cards.SOS.White
import MTG.Cards.SOS.Blue
import MTG.Cards.SOS.Black
import MTG.Cards.SOS.Red
import MTG.Cards.SOS.Green
import MTG.Cards.SOS.Gold
import MTG.Cards.SOS.Other

/-! # Secrets of Strixhaven -/

namespace MTG.Cards

/-- Every card in the set, with its collector number. -/
def SOS : List (Nat × Card) := cards_in% SOS

end MTG.Cards
