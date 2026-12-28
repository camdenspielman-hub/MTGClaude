import Std.Data.HashMap
import MTG.Cards.FDN
import MTG.Cards.ECL
import MTG.Cards.TMT
import MTG.Cards.SOS
import MTG.Cards.MSH
import MTG.Cards.HOB
import MTG.Cards.FRA
import MTG.Cards.TRK

/-! # The cards of all sets -/

namespace MTG.Cards

def sets : List (String × List (Nat × Card)) := [("FDN", FDN), ("ECL", ECL), ("TMT", TMT), ("SOS", SOS), ("MSH", MSH), ("HOB", HOB), ("FRA", FRA), ("TRK", TRK)]

/-- Every card by name, and in the order of the sets, once even if several sets have it. -/
private def index : Std.HashMap String Card × Array Card :=
  sets.foldl (init := ({}, #[])) fun acc (_, cards) => cards.foldl (init := acc) fun (seen, all) (_, c) =>
    if seen.contains c.name then (seen, all) else (seen.insert c.name c, all.push c)

/-- Every card once, even if several sets have it. -/
def allCards : List Card := index.2.toList

/-- Look up a card by name. -/
def named (s : String) : Card :=
  index.1[s]?.getD { front := { name := s!"no card named {s}" } }

end MTG.Cards
