import MTG.Cards.FDN.White
import MTG.Cards.FDN.Blue
import MTG.Cards.FDN.Black
import MTG.Cards.FDN.Red
import MTG.Cards.FDN.Green
import MTG.Cards.FDN.Gold
import MTG.Cards.FDN.ExtraWUB
import MTG.Cards.FDN.ExtraRG
import MTG.Cards.FDN.ExtraOther

/-! # Magic: The Gathering Foundations -/

namespace MTG.Cards

/-- Every card in the set, with its collector number. -/
def FDN : List (Nat × Card) := all_cards%

/-- Look up a card by name. -/
def named (s : String) : Card :=
  ((FDN.find? (·.2.name == s)).map (·.2)).getD { front := { name := s!"no card named {s}" } }

end MTG.Cards
