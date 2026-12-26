import MTG.Cards.Registry

/-! # Tokens made by Lorwyn Eclipsed cards, and phrases that many of them share -/

namespace MTG.Cards.ECL

def kithkin11 := tok "Kithkin" [.white, .green] [.kithkin] 1 1
def faerie11 := tok "Faerie" [.blue, .black] [.faerie] 1 1 [.flying]
def merfolk11 := tok "Merfolk" [.white, .blue] [.merfolk] 1 1
def goblin11 := tok "Goblin" [.black, .red] [.goblin] 1 1
def elf22 := tok "Elf" [.black, .green] [.elf] 2 2
def treefolk34 := tok "Treefolk" [.green] [.treefolk] 3 4 [.reach]
def elk33 := tok "Elk" [.green] [.elk] 3 3
def shapeshifter11 := tok "Shapeshifter" [] [.shapeshifter] 1 1 [.changeling]
def worm11 := tok "Worm" [.black, .green] [.worm] 1 1

def changeling : Ability := .kw .changeling
def convoke : Ability := .kw .convoke

/-- "colors among permanents you control" -/
def vivid : Amount := .colorsOf (field .yours)

/-- "Remove a counter from this creature" -/
def removeCounter (n : Nat := 1) : Cost := .removeCountersAmong n .self

/-- "while it has a −1/−1 counter on it" -/
def shrunken : Cond := .isA .self (.counter .m1m1)

/-- "As an additional cost to cast this spell, …" -/
def alsoPay (c : Cost) : Ability := staticIn [.stack] (.additionalCost [c])

/-- "As an additional cost to cast this spell, behold a [type] and exile it." -/
def champion (t : CreatureType) : List Ability := [
  alsoPay (.behold (.tribe t) 1 (exile := true)),
  whenever (.leaves .self) (.toHand (.all .exile (.exiledWith .self)))]

/-- "As an additional cost to cast this spell, you may blight `n`." -/
def mayBlight (n : Nat) : Ability := staticIn [.stack] (.optionalCost "blight" [.blight n] false)

/-- "At the beginning of your first main phase, you may pay ….  If you do, transform this." -/
def turnsFor (m : ManaCost) : Ability :=
  atYour .main1 (.mayPay .you [.mana m] (.transform me) .skip)

/-- "Whenever this creature enters or transforms into [this face], …" -/
def arrives (e : Effect) (targets : List TargetSpec := []) : Ability :=
  whenever (.either (.enters .self) (.transforms .self)) e targets

/-- "return target … card from your graveyard to the battlefield" -/
def fromYard (f : Filter) (lo : Amount := 1) : TargetSpec :=
  { zone := .graveyard, filter := some (.owned &&& f), lo }

end MTG.Cards.ECL
