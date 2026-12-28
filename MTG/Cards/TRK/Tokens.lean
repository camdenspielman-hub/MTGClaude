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
/-- "artifact creatures you control" -/
def machines : Filter := .artifact &&& .mine

def charge : CounterKind := .named "charge"
def quest : CounterKind := .named "quest"
/-- Missions: this has at least `n` quest counters. -/
def quests (n : Nat) : Cond := .cmp (.counters quest .self) .ge n

/-- "Strange new worlds": the number of differently named lands you control -/
def newWorlds : Amount := .differentNames (field (.land &&& .yours))

def dilemma (e : Effect) : Ability := whenever (.does .you .faceDilemma) e
def facedDilemma : Cond := .cmp (.deeds .faceDilemma .you) .ge 1

/-- total power 8 or greater among your creatures -/
def inForce : Cond := .cmp (.total .power (field .mine)) .ge 8
/-- "Whenever you attack while creatures you control have total power 8 or greater, …" -/
def attackInForce (e : Effect) (targets : List TargetSpec := []) : Ability :=
  whenever (.playerAttacks .you .any 1) e targets (given := inForce)

/-- "When this enters, choose one —" and other triggers with modes, of which `lo` to `hi` are chosen -/
def whenModes (t : Trigger) (ms : List Mode) (lo hi : Amount := 1) : Ability :=
  .triggered { event := t, body := { modes := ms, lo, hi, modal := true } }

def beamUp (m : ManaCost) : Ability := .kwCost .beamMeUp [.mana m]

/-- Station, and what the Spacecraft is with `n` charge counters: a creature with these abilities -/
def ship (n : Nat) (p t : Int) (as : List Ability := [.flying]) : List Ability :=
  [.kw .station, .stationed n as (some (p, t))]

/-- "Tap … and put a stun counter on it." -/
def stun (s : Sel) (n : Amount := 1) : Effect := .tap s >> .putCounters s .stun n

/-- "Exile the top `n` cards of your library.  You may play them until …." -/
def impulse (n : Amount) (d : Duration) : Effect := .exileTop .you n >> .mayPlay it playIt d

/-- "Exile …, then return it under its owner's control at the beginning of the next end step." -/
def blink (s : Sel) : Effect :=
  .exile s >> .note 0 >> .delayed (.begins .endStep .each) (Body.of (.toBattlefield (.ref (.noted 0))))

/-- "At the beginning of the next end step, sacrifice it." -/
def sacrificeLater (s : Sel) : Effect := .delayed (.begins .endStep .each) (Body.of (.sacrificeThose s))

/-- "Sacrifice it at the beginning of the next end step", for a Klingon Warrior token -/
def raider : Effect := make 1 klingon21 >> .note 0 >> sacrificeLater (.ref (.noted 0))

/-- "Whenever this creature deals combat damage to a player, …", granted to all your artifact creatures -/
def machinesHit (e : Effect) : Ability := teamHas machines [.addAbility (hitsPlayer e)]

/-- an activation cost of {n} and more, less {1} for each differently named land you control -/
def lessWorlds (n : Nat) (more : ManaCost := []) : List Cost :=
  .generic (.sub n newWorlds) :: if more.isEmpty then [] else [.mana more]

/-- what `turnOver` left on the library, or what was revealed as note 0 and is still there -/
def leftover : Sel := .all .library (.is (.noted 0))

/-- "Reveal cards until you reveal two land cards.  Put them onto the battlefield and the rest on the bottom."
The lands are note 1 afterwards. -/
def twoLands (tapped : Bool) : Effect :=
  .turnOver .you (.cmp (.count (.only it .land)) .ge 2) >> .note 0 >>
    .toBattlefield (.only it .land) (tapped := tapped) >> .note 1 >> .toLibrary leftover .bottomRandom

/-- "If that creature would die this turn, exile it instead." -/
def exileIfItDies (s : Sel) : Effect :=
  .shield s (.goesElsewhere .self (some .battlefield) .graveyard .exile .top) .endOfTurn

/-- "Look at target opponent's hand": slot 0 -/
def lookAtHand : Effect := .lookAt (.all .hand (.ownedBy (.target 0)))

end MTG.Cards.TRK
