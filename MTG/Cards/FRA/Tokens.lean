import MTG.Cards.ECL.Tokens

/-! # Reality Fracture: tokens, and shorthand that several cards share -/

namespace MTG.Cards.FRA
open Filter Ability

/-! ## Tokens -/

def cadet := tok "Cadet" [] [.wizard, .soldier] 2 2
def illusion11 := tok "Illusion" [.blue] [.illusion] 1 1
def angel33 := tok "Angel" [.blue] [.angel] 3 3 [.flying]
def leviathan88 := tok "Leviathan" [.blue] [.leviathan] 8 8 [.hexproof]
def dragon55 := tok "Dragon" [.red] [.dragon] 5 5 [.flying]
def beast44 := tok "Beast" [.green] [.beast] 4 4 [.trample]
def heartwood : Face := Token.heartwood

/-- The token that Ajani Resolute makes. -/
def pridemate := tok "Ajani's Pridemate" [.white] [.cat, .soldier] 2 2 [] [whenever (.gainsLife .you) (grow me)]

def thopter11 : Face :=
  { tok "Thopter" [] [.thopter] 1 1 [.flying] with
    line := { types := [.artifact, .creature], subtypes := [.creature .thopter] } }

/-- A creature that is also a Treasure and can be cashed in like one. -/
def sculpture : Face :=
  { tok "Sculpture Treasure" [] [] 1 1 with
    line := { types := [.artifact, .creature], subtypes := [.creature .sculpture, .artifact .treasure] }
    abilities := [act [.tap, .sacrificeSelf] (.addMana (.anyOneColor 1))] }

def lotus : Face :=
  { name := "Lotus", line := { types := [.artifact] }
    abilities := [act [.tap, .sacrificeSelf] (.addMana (.anyOneColor 3))] }

/-- A creature that is also a Forest, so it can tap for {G}. -/
def forestTentacle33 : Face :=
  { tok "Forest Tentacle" [.green] [] 3 3 with
    line := { types := [.land, .creature], subtypes := [.land .forest, .creature .tentacle] } }

def mowu : Face :=
  { tok "Mowu" [.green] [.dog] 3 3 with
    line := { types := [.creature], supertypes := [.legendary], subtypes := [.creature .dog] } }

/-! ## Filters, targets and triggers -/

/-- a creature or planeswalker -/
def cp : Filter := .creature ||| .planeswalker
def walkers : Filter := .planeswalker &&& .yours
def isJace : Filter := .planeswalker &&& .subtype (.planeswalker .jace)
def landType (t : LandType) : Filter := .subtype (.land t)
def scriesOrSurveils : Trigger := .either (.scries .you) (.surveils .you)

/-- For each opponent, up to one target permanent of this kind that they control. -/
def eachOpp (f : Filter) : TargetSpec :=
  { upTo (.countPlayers .opponents) (f &&& .theirs) with differentControllers := true }

def fromYard (f : Filter) : TargetSpec := tgtIn .graveyard (.owned &&& f)

/-! ## Preparation cards -/

/-- It enters prepared. -/
def prepared : Ability := static (.replacement (.entersDesignated "prepared"))
/-- It becomes prepared again in your upkeep. -/
def reprepares : Ability := atYour .upkeep (.designate me "prepared") (cond := ~~~(.designated "prepared"))

/- Prepare spells that several creatures have. -/
def seedSuture : List Ability := [spell (grow T >> .gainLife .you 1) [tgt .creature]]
def peerReview : List Ability := [spell (make 1 cadet >> surveil 1)]
def omitVariables : List Ability := [spell (.mill .you 3)]
def viciousVerse : List Ability := [spell (damageEach (.target 0) 1) [tgtOpponent]]
def soulTether : List Ability := [spell (make 1 heartwood)]

/-! ## Costs and abilities -/

/-- An additional cost to cast this spell. -/
def alsoPay (c : Cost) : Ability := staticIn [.stack] (.additionalCost [c])

def basicLandcycling2 : Ability := .cycling (mana! "{2}") .basicLand

/-- An ability of a card in a graveyard: pay `m` and exile the card. -/
def fromGrave (m : ManaCost) (e : Effect) (targets : List TargetSpec := []) (sorcerySpeed := false) : Ability :=
  .activated { cost := [.mana m, .exileSelf], zone := .graveyard, body := Body.of e targets, sorcerySpeed }

/-- An ability of a card in hand: pay `m` and discard the card. -/
def fromHand (m : ManaCost) (e : Effect) (targets : List TargetSpec := []) : Ability :=
  .activated { cost := [.mana m, .discardSelf], zone := .hand, body := Body.of e targets }

/-- Pay `m` to return this card from the graveyard to its owner's hand. -/
def regrows (m : ManaCost) : Ability :=
  .activated { cost := [.mana m], zone := .graveyard, body := Body.of (.toHand me) }

/-- Your planeswalkers have this loyalty ability. -/
def walkersCan (n : Int) (e : Effect) (targets : List TargetSpec := []) : Ability :=
  teamHas walkers [.addAbility (loyalty n e targets)]

/-! ## Things that happened this turn -/

/-- "you've scried or surveilled this turn" -/
def lookedAhead : Cond := .cmp (.happened scriesOrSurveils) .ge 1
/-- "an opponent was dealt noncombat damage this turn" -/
def stung : Cond := .cmp (.happened (.isDealtDamage none (some .opponents) (some false))) .ge 1

/-- Return this card from the graveyard with a finality counter, if the condition holds. -/
def returnsIf (cond : Cond) (m : ManaCost) : Ability :=
  .activated { cost := [.mana m], zone := .graveyard, cond, body := Body.of (.toBattlefield me (counters := [(.finality, 1)])) }

/-! ## Amounts and effects -/

/-- How many of these kinds of things there are at all, when `n` counts the things of one kind. -/
def kindsAmong (kinds : List Filter) (n : Filter → Amount) : Amount :=
  kinds.foldl (fun sum f => sum + .ite (.cmp (n f) .ge 1) 1 0) 0

/-- If this permanent would die this turn, it's exiled instead. -/
def exileIfItDies (s : Sel) : Effect :=
  .shield s (.goesElsewhere .self (some .battlefield) .graveyard .exile .top) .endOfTurn

/-- Surveil 1; a matching card put into the graveyard that way goes to your hand. -/
def surveilPick (f : Filter) : Effect :=
  .consider (.top .you 1) >> .note 0 >> surveil 1 >> .toHand (.all .graveyard (.is (.noted 0) &&& f))

/-! ## Lands -/

/-- A land for two colors that enters untapped if you control a planeswalker. -/
def walkerLand (cs : List Color) : List Ability := [entersTapped (~~~(youControl .planeswalker)), tapForOneOf cs]
/-- A land for two colors that enters untapped if you control two or more other lands. -/
def slowLand (cs : List Color) : List Ability :=
  [entersTapped (~~~(youControl (.land &&& .other) 2)), tapForOneOf cs]

end MTG.Cards.FRA
