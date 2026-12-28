import MTG.Cards.ECL.Tokens

/-! # The Hobbit: tokens, and shorthand that several cards share -/

namespace MTG.Cards.HOB
open Filter Ability

def dwarf22 := tok "Dwarf" [.red] [.dwarf] 2 2
def birdSoldier44 := tok "Bird Soldier" [.white] [.bird, .soldier] 4 4 [.flying]
def wolf22 := tok "Wolf" [.green] [.wolf] 2 2
def bear22 := tok "Bear" [.green] [.bear] 2 2
def elf11 := tok "Elf" [.green] [.elf] 1 1
def dragon66 := tok "Dragon" [.red] [.dragon] 6 6 [.flying]
def stoneBoulder : Face :=
  { tok "Stone Boulder" [] [.wall] 3 1 [.defender] with
    line := { types := [.artifact, .creature], subtypes := [.creature .wall] } }
def axe : Face :=
  { name := "Axe", line := { types := [.artifact], subtypes := [.artifact .equipment] }
    abilities := [attachedGets 1 0, .equip (mana! "{2}")] }

def equipment : Filter := .subtype (.artifact .equipment)
/-- your own Treasures -/
def treasures : Filter := .subtype (.artifact .treasure) &&& .yours

def storied : Ability := .kw .storied
/-- the designation that storied permanents give a player (702.195) -/
def story : Cond := .playerHas .you "enduring story"
/-- the ferocious ability word: some creature of yours has at least 4 power -/
def ferocious : Cond := youControl (.creature &&& .powerGE 4)
/-- for spells that do more with flashback, or with any other way of casting them from there -/
def castFromYard : Cond := .isA .self (.cameFrom .graveyard)

/-- how many graveyards hold at least seven cards -/
def fullYards : Amount := .playersWith .each (.cmp (.count (.all .graveyard (.ownedBy .current))) .ge 7)

/-- once for each declaration of attackers of yours -/
def youAttack : Trigger := .playerAttacks .you .creature 1
/-- one ability with two occasions -/
def arrivesOrAttacks : Trigger := .either (.enters .self) (.attacks .self)

/-- amass (701.47) with the type that this set uses -/
def goblins (n : Amount) : Effect := Act.amass .goblin n

/-- the source is sacrificed, and `e` follows if that worked -/
def sacThis (e : Effect) : Effect := .sacrifice .you 1 .self >> .whenC (.cmp .thatMuch .ge 1) e

/-- one card from the top of the library, playable from exile for almost two turns -/
def exileAndPlay : Effect := .exileTop .you 1 >> .mayPlay it playIt .endOfYourNextTurn

/-- a blink that lasts until the next end step; nothing is delayed if nothing was exiled -/
def exileForAWhile (s : Sel) : Effect :=
  .exile s >> .note 0 >> .whenC (.cmp .thatMuch .ge 1)
    (.delayed (.begins .endStep .each) (Body.of (.toBattlefield (.ref (.noted 0)))))

/-- A land for two colors that can be sacrificed to strengthen a creature of a certain sort. -/
def homeland (cs : List Color) (m : ManaCost) (f : Filter) : List Ability := [entersTapped, tapForOneOf cs,
  actSorcery [.mana m, .tap, .sacrificeSelf] (grow T 2) [tgt (f &&& .yours)]]

end MTG.Cards.HOB
