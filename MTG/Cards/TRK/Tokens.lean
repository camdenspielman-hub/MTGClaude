import MTG.Cards.ECL.Tokens

/-! # Tokens made by Star Trek cards, and phrases that many of them share -/

namespace MTG.Cards.TRK
open Filter Ability

/-- A creature token that is also an artifact -/
private def machine (t : Face) : Face := { t with line := { t.line with types := [.artifact, .creature] } }

def borg11 := machine (tok "Borg" [] [.borg] 1 1)
def illusion33 := machine (tok "Illusion" [] [.illusion] 3 3)
def officer11 := tok "Officer" [.red] [.officer] 1 1
def klingon21 := tok "Klingon Warrior" [.red] [.klingon, .warrior] 2 1 [.haste]
def romulan22 := tok "Romulan" [.black] [.romulan] 2 2
def worm22 := tok "Worm" [.red, .green] [.worm] 2 2 (abilities := [selfHas [.quality .cantBlock]])

def human01 := tok "Human" [.white] [.human] 0 1 (abilities := [static (.cantPhaseIn .any)])

/-- A legendary creature token -/
private def legend (t : Face) : Face := { t with line := { t.line with supertypes := [.legendary] } }

def murf := legend (tok "Murf" [.green] [.ooze, .slug] 0 1 [.indestructible])
def porthos := legend (tok "Porthos" [.green] [.dog] 1 1)

def neuroflux : Face :=
  { name := "Neuroflux Heirloom", line := { types := [.artifact], subtypes := [.artifact .equipment] }
    abilities := [attachedGets 1 1, .equip (mana! "{2}")] }
def newPlanet : Face :=
  { name := "New Planet", line := { types := [.land], subtypes := [.land .planet] }, abilities := [tapForAny] }

def spacecraft : Filter := .subtype (.artifact .spacecraft)
def equipment : Filter := .subtype (.artifact .equipment)
def planet : Filter := .subtype (.land .planet)
/-- your artifact creatures -/
def machines : Filter := .artifact &&& .mine

def charge : CounterKind := .named "charge"
def quest : CounterKind := .named "quest"
/-- Missions: this has at least `n` quest counters. -/
def quests (n : Nat) : Cond := .cmp (.counters quest .self) .ge n

def peace : CounterKind := .named "peace"

/-- how many creature types there are among your creatures that aren't Borg -/
def federation : Amount := .creatureTypes (field (.mine &&& ~~~.tribe .borg))
/-- how many different names your lands have -/
def newWorlds : Amount := .differentNames (field (.land &&& .yours))

def dilemma (e : Effect) : Ability := whenever (.does .you .faceDilemma) e
def facedDilemma : Cond := .cmp (.deeds .faceDilemma .you) .ge 1

/-- the powers of your creatures add up to at least 8 -/
def inForce : Cond := .cmp (.total .power (field .mine)) .ge 8
/-- an attack trigger with a condition on the event: enough power as attackers are declared -/
def attackInForce (e : Effect) (targets : List TargetSpec := []) : Ability :=
  whenever (.playerAttacks .you .any 1) e targets (given := inForce)

/-- a modal trigger with `lo` to `hi` modes chosen -/
def whenModes (t : Trigger) (ms : List Mode) (lo hi : Amount := 1) : Ability :=
  .triggered { event := t, body := { modes := ms, lo, hi, modal := true } }

def beamUp (m : ManaCost) : Ability := .kwCost .beamMeUp [.mana m]

/-- Station, and what the Spacecraft is with `n` charge counters: a creature with these abilities -/
def ship (n : Nat) (p t : Int) (as : List Ability := [.flying]) : List Ability :=
  [.kw .station, .stationed n as (some (p, t))]

/-- tapped, and kept that way by `n` stun counters -/
def stun (s : Sel) (n : Amount := 1) : Effect := .tap s >> .putCounters s .stun n

/-- cards from the top of your library can be played from exile for a while -/
def impulse (n : Amount) (d : Duration) : Effect := .exileTop .you n >> .mayPlay it playIt d

/-- a trip to exile and back (to the owner's side) that takes until the next end step -/
def blink (s : Sel) : Effect :=
  .exile s >> .note 0 >> .delayed (.begins .endStep .each) (Body.of (.toBattlefield (.ref (.noted 0))))

/-- a delayed trigger for the next end step -/
def sacrificeLater (s : Sel) : Effect := .delayed (.begins .endStep .each) (Body.of (.sacrificeThose s))

/-- a Klingon Warrior token for one turn -/
def raider : Effect := make 1 klingon21 >> .note 0 >> sacrificeLater (.ref (.noted 0))

/-- all your artifact creatures get this trigger for combat damage to a player -/
def machinesHit (e : Effect) : Ability := teamHas machines [.addAbility (hitsPlayer e)]

/-- an activation cost with `n` generic mana, reduced by `newWorlds` -/
def lessWorlds (n : Nat) (more : ManaCost := []) : List Cost :=
  .generic (.sub n newWorlds) :: if more.isEmpty then [] else [.mana more]

/-- the cards of note 0 that are still in the library -/
def leftover : Sel := .all .library (.is (.noted 0))

/-- Turn over cards until there are two lands, which go to the battlefield and become note 1. -/
def twoLands (tapped : Bool) : Effect :=
  .turnOver .you (.cmp (.count (.only it .land)) .ge 2) >> .note 0 >>
    .toBattlefield (.only it .land) (tapped := tapped) >> .note 1 >> .toLibrary leftover .bottomRandom

/-- for this turn, dying means exile -/
def exileIfItDies (s : Sel) : Effect :=
  .shield s (.goesElsewhere .self (some .battlefield) .graveyard .exile .top) .endOfTurn

/-- you see the hand of the player in target slot 0 -/
def lookAtHand : Effect := .lookAt (.all .hand (.ownedBy (.target 0)))

end MTG.Cards.TRK
