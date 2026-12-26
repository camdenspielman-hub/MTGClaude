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

/-- A token that's a land: it taps for {C}, and {1} makes it a 2/2 of every creature type for a turn. -/
def mutavault : Face :=
  { name := "Mutavault", line := { types := [.land] }
    abilities := [tapFor [.colorless], act [.mana (mana! "{1}")]
      (.modify me [.addTypes [.creature], .allCreatureTypes, .setPT (some 2) (some 2)] .endOfTurn)] }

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

/-- "You may blight `n`.  If you do, …" -/
def mayBlightTo (n : Nat) (yes : Effect) (no : Effect := .skip) : Effect := .mayPay .you [.blight n] yes no

/-- "behold a [type] or pay …" -/
def beholdOr (t : CreatureType) (m : ManaCost) : Ability := alsoPay (.either (.behold (.tribe t)) (.mana m))

/-- "blight `n` or pay …" -/
def blightOr (n : Nat) (m : ManaCost) : Ability := alsoPay (.either (.blight n) (.mana m))

/-- "the number of [type]s you control plus the number of [type] cards in your graveyard" -/
def fieldAndYard (t : CreatureType) : Amount := countField (.tribe t &&& .yours) + countYard (.tribe t)

/-- "At the beginning of your first main phase, you may pay ….  If you do, transform this." -/
def turnsFor (m : ManaCost) : Ability :=
  atYour .main1 (.mayPay .you [.mana m] (.transform me) .skip)

/-- "Whenever this creature enters or transforms into [this face], …" -/
def arrives (e : Effect) (targets : List TargetSpec := []) : Ability :=
  whenever (.either (.enters .self) (.transforms .self)) e targets

/-- "return target … card from your graveyard to the battlefield" -/
def fromYard (f : Filter) (lo : Amount := 1) : TargetSpec :=
  { zone := .graveyard, filter := some (.owned &&& f), lo }

/-- "you may [do this with] a [matching] card from among them" (701.17c lets it look wherever they went) -/
def fromAmong (f : Filter) (e : Effect) : Effect :=
  .note 0 >> .may (.oneOf (.only (.ref (.noted 0)) f) >> e)

/-- "Whenever you cast a spell with mana value 4 or greater" -/
def castsBig : Trigger := .casts .you (.stat .manaValue .ge 4)

/-- "You may discard a card.  If you do, draw a card." -/
def rummage : Effect := .mayDo .you (.discard .you 1) (.draw .you 1) .skip

/-- "Evoke" -/
def evoke (m : ManaCost) : Ability := .keyword { kind := .evoke, cost := [.mana m] }

/-- "When this creature enters, if two mana of this color was spent to cast it, …" -/
def etbPaidWith (c : Color) (e : Effect) (targets : List TargetSpec := []) : Ability :=
  etb e targets (cond := .cmp (.manaSpentOf (.color c)) .ge 2)

/-- "a land with this basic land type" -/
def landType (t : LandType) : Filter := .subtype (.land t)

end MTG.Cards.ECL
