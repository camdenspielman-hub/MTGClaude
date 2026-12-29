import MTG.Decision
import MTG.Equal
import Std.Data.HashMap

/-!
# The state of a game

Everything the rules can refer to is stored in `Game`.  Objects live in one growing array; an object
that changes zones leaves its old entry behind, frozen as last known information, and becomes a new
entry.
-/

namespace MTG

/-! ## Objects -/

/-- What an object is (109.1). -/
@[cr "109.1" "111.1" "112.1" "113.1c" "114.1" "707.10"]
inductive ObjKind where
  | card | token
  /-- a copy of a spell -/
  | copy
  /-- an activated or triggered ability on the stack -/
  | ability
  | emblem
  deriving DecidableEq, Repr, Inhabited

/-- One mana in a player's mana pool, with everything the rules remember about it (106.6). -/
@[cr "106.4" "106.6"]
structure ManaUnit where
  type : ManaType
  source : Option ObjId := none
  /-- produced by a snow source (107.4h) -/
  snow : Bool := false
  rider : ManaRider := {}
  deriving Repr, BEq, Inhabited

/-- Choices for one mode of a spell or ability: one list of targets for each word "target". -/
@[cr "601.2b" "601.2c" "601.2d"]
structure ModeChoice where
  index : Nat := 0
  targets : List (List Target) := []
  division : List (List Nat) := []
  deriving Repr, BEq, Inhabited, DecidableEq

/-- What was decided and paid while casting or activating.  A permanent remembers how it was cast
(400.7d). -/
@[cr "601.2b" "601.2h" "400.7d" "607.2"]
structure CastInfo where
  wasCast : Bool := false
  caster : Option PlayerId := none
  zone : Option ZoneKind := none
  /-- the opponent who was promised a gift (702.174a) -/
  promised : Option PlayerId := none
  /-- something with the right quality was beheld to pay for it (701.4b) -/
  beheld : Bool := false
  /-- a sorcery could have been cast then (307.5a) -/
  sorceryTime : Bool := false
  modes : List ModeChoice := []
  x : Nat := 0
  /-- how many times each optional cost was paid, and which casting method was used -/
  tags : List String := []
  manaSpent : List ManaType := []
  /-- where that mana came from -/
  manaFrom : List ObjId := []
  /-- the objects used to pay costs -/
  paid : List ObjId := []
  /-- those of them that paying the costs moved to another zone, as the objects they became (400.7j) -/
  became : List (ObjId × ObjId) := []
  /-- exile this instead of putting it anywhere else when it leaves the stack -/
  exileAfter : Bool := false
  /-- how many instant and sorcery spells its caster had already cast this turn -/
  earlier : Nat := 0
  /-- how many spells had been cast this turn by anyone, which is what storm counts (702.40a) -/
  earlierByAnyone : Nat := 0
  /-- counters that the permission to cast it gives to the creature it becomes -/
  counters : List (CounterKind × Nat) := []
  /-- its caster hadn't cast a spell in this game before -/
  first : Bool := false
  deriving Repr, BEq, Inhabited

/-- What a triggered ability remembers about the event that triggered it. -/
@[cr "603.2" "608.2k"]
structure EventInfo where
  object : Option ObjId := none
  newObject : Option ObjId := none
  source : Option ObjId := none
  player : Option PlayerId := none
  amount : Int := 0
  others : List ObjId := []
  /-- the types of mana that a permanent tapped for mana produced -/
  mana : List ManaType := []
  deriving Repr, BEq, Inhabited

/-- Everything needed to interpret the words of one spell or ability. -/
@[cr "109.5" "608.2"]
structure Ctx where
  /-- "you" -/
  you : PlayerId
  /-- "this object" -/
  source : ObjId
  granter : Option ObjId := none
  /-- the targets of the current mode, one list per word "target" -/
  targets : List (List Target) := []
  division : List (List Nat) := []
  event : EventInfo := {}
  cast : CastInfo := {}
  /-- the objects affected by the previous instruction -/
  it : List ObjId := []
  /-- the number produced by the previous instruction -/
  num : Int := 0
  excess : Int := 0
  notes : List (Nat × List ObjId) := []
  current : Option ObjId := none
  currentPlayer : Option PlayerId := none
  timesResolved : Nat := 0
  /-- the clock when this began to resolve; objects that moved since then can still be found -/
  began : Nat := 0
  /-- the clock when this activated or triggered ability was put on the stack, or when this delayed
  triggered ability was created -/
  put : Option Nat := none
  /-- which ability this is, for "do this only once each turn" -/
  key : AbilityKey := { obj := 0 }
  /-- the dice just rolled: kind and result (706) -/
  rolls : List (Nat × Int) := []
  /-- "roll again" was among the instructions -/
  rollAgain : Bool := false
  /-- this is an ability that was activated by tapping its source (106.12) -/
  tappedForMana : Bool := false
  /-- who didn't win the subgame that just ended -/
  losers : List PlayerId := []
  deriving Repr, BEq, Inhabited

/-- The text of an activated or triggered ability on the stack (113.7a). -/
@[cr "113.7" "113.7a" "405.1"]
structure StackText where
  body : Body
  ctx : Ctx
  /-- the intervening "if" clause (603.4) -/
  condition : Cond := .always
  key : AbilityKey
  triggered : Bool := false
  deriving Inhabited

/-- One ability of an object, with its identity and the object that granted it, if any. -/
structure AbilityInst where
  ability : Ability
  key : AbilityKey
  /-- the object whose effect granted this ability -/
  granter : Option ObjId := none
  /-- the timestamp of the effect that granted it (613.7a) -/
  since : Nat := 0
  deriving Inhabited

/-- The characteristics of an object at some moment, with its controller and the statements that
apply to it (109.3, 113.12). -/
@[cr "109.3" "109.4"]
structure Chars where
  name : String := ""
  manaCost : Option ManaCost := none
  colors : List Color := []
  supertypes : List Supertype := []
  types : List CardType := []
  subtypes : List Subtype := []
  /-- has every creature type (702.73) -/
  everyCreatureType : Bool := false
  /-- names besides `name` (612.7) -/
  moreNames : List String := []
  /-- keyword abilities it can't have (113.11) -/
  forbidden : List KeywordKind := []
  /-- power and toughness from another object's text (612.6) -/
  textPT : Option (Option Int × Option Int) := none
  abilities : List AbilityInst := []
  /-- it lost all abilities, those that come with its subtypes included -/
  lostAbilities : Bool := false
  power : Option Int := none
  toughness : Option Int := none
  basePower : Option Int := none
  baseToughness : Option Int := none
  loyalty : Option Nat := none
  defense : Option Nat := none
  controller : PlayerId := 0
  /-- qualities, each with the source of the effect that states it -/
  qualities : List (Quality × ObjId) := []
  deriving Inhabited

/-- An object. -/
@[cr "109.1" "110.5" "110.5b" "108.3" "400.7" "613.7"]
structure Obj where
  id : ObjId
  kind : ObjKind := .card
  owner : PlayerId
  /-- the controller before effects that change control -/
  controller : PlayerId
  zone : ZoneKind
  card : Card
  /-- its back face is up, or its back half is being used -/
  back : Bool := false
  /-- copiable values set by a copy effect -/
  copyOf : Option Face := none
  faceDown : Bool := false
  tapped : Bool := false
  phasedOut : Bool := false
  /-- phased out because what it's attached to did: it only phases in along with that (702.26g) -/
  phasedOutIndirectly : Bool := false
  /-- the clock when it last transformed or converted -/
  transformedAt : Option Nat := none
  timestamp : Nat := 0
  counters : List (CounterKind × Nat) := []
  damage : Nat := 0
  /-- dealt damage by a source with deathtouch since state-based actions were last checked -/
  deathtouched : Bool := false
  attachedTo : Option Target := none
  /-- the turn it entered this zone -/
  arrivedTurn : Nat := 0
  /-- the zone it was in before that -/
  cameFrom : Option ZoneKind := none
  /-- it hasn't been under its controller's control continuously since their most recent turn began -/
  sick : Bool := true
  /-- who controlled it when that was last checked; a change makes it "summoning sick" again -/
  heldBy : PlayerId := 0
  chosenColor : Option Color := none
  chosenType : Option CreatureType := none
  chosenName : Option String := none
  chosenPlayer : Option PlayerId := none
  chosenWord : Option String := none
  cast : CastInfo := {}
  text : Option StackText := none
  /-- objects exiled with this object (607) -/
  linked : List ObjId := []
  /-- the object that exiled this one -/
  exiledBy : Option ObjId := none
  /-- the object that gave `exiledBy` the ability that did it, if it wasn't its own (607.5) -/
  exiledVia : Option ObjId := none
  /-- the object with the ability that put this onto the battlefield or created it (607.2c) -/
  madeBy : Option ObjId := none
  /-- when a counter of each kind was last put on this (613.7c) -/
  counterTimes : List (CounterKind × Nat) := []
  /-- something was chosen for this card before the game began -/
  chosenEarly : Bool := false
  /-- a card that nobody knows anything about, except that these players may look at it: one that was
  exiled face down (406.3a) or drawn while a spell was being cast (121.8) -/
  hidden : Option (List PlayerId) := none
  /-- players who know which card this is, although its zone or being face down hides it: they looked at it,
  it was revealed, or it came from somewhere they could see it.  Forgotten when it's shuffled away. -/
  seenBy : List PlayerId := []
  /-- phased out until the lasting effect with this number ends (610.4) -/
  phasedUntil : Option Nat := none
  designations : List String := []
  /-- modes already chosen for "choose one that hasn't been chosen" -/
  usedModes : List (AbilityKey × Nat) := []
  regenerationShields : Nat := 0
  isCommander : Bool := false
  /-- in a subgame: the object in the main game that this card was (730.2, 730.4) -/
  origin : Option ObjId := none
  /-- the creature this is paired with (702.95) -/
  pairedWith : Option ObjId := none
  /-- the other cards that represent this permanent, if it is merged or melded (731, 713) -/
  components : List ObjId := []
  /-- everything that represents this merged permanent, from top to bottom, itself included -/
  pile : List ObjId := []
  /-- what it was a copy of before anything merged with it -/
  ownCopy : Option Face := none
  /-- whether it's a token or not depends on the topmost component (731.2d) -/
  topKind : Option ObjKind := none
  /-- abilities of face-up components under a face-down one -/
  under : List Ability := []
  /-- the room of a dungeon card its owner is in (309.4) -/
  room : Nat := 0
  /-- a number noted for it (607.2e) -/
  noted : Option Int := none
  /-- copiable values noted as it entered (707.2c) -/
  notedFace : Option Face := none
  /-- a card noted for it (707.14) -/
  notedCard : Option Card := none
  /-- the object whose ability this is linked to (607.2) -/
  linkedTo : Option ObjId := none
  /-- die rolls stored on it: kind of die and result (706.8) -/
  stored : List (Nat × Int) := []
  /-- what it devoured as it entered (702.82b) -/
  devoured : List ObjId := []
  /-- the object this became when it changed zones -/
  movedTo : Option ObjId := none
  /-- its characteristics as it last existed in its zone -/
  lki : Option Chars := none
  /-- what was attached to it as it left the battlefield -/
  hadAttached : List ObjId := []
  deriving Inhabited

/-! ## Effects that outlive the spell or ability that made them -/

/-- A continuous effect, delayed trigger or shield created by a resolving spell or ability. -/
@[cr "611.1" "611.2" "603.7" "614.1" "615.1"]
inductive LastingKind where
  | modify (objs : List ObjId) (mods : List Mod)
  | player (ps : List PlayerId) (q : PlayerQuality)
  /-- a shield given to certain objects, or (`none`) a rule for everything -/
  | replacement (objs : Option (List ObjId)) (r : Replacement)
  | trigger (t : Trigger) (b : Body) (once : Bool)
  | permission (objs : List ObjId) (p : Permission)
  /-- … for whatever matches the description at the time -/
  | permissionFor (f : Filter) (p : Permission)
  /-- end the exile of these objects when the source leaves the battlefield (610.3) -/
  | returnWhenLeaves (objs : List ObjId)
  /-- these objects phase in when the source leaves the battlefield (610.4) -/
  | phaseInWhenLeaves (objs : List ObjId)
  /-- the next matching spell its controller casts is changed like this (611.2f) -/
  | nextSpell (f : Filter) (mods : List Mod)
  /-- … or may be cast without paying its mana cost -/
  | nextSpellFree (f : Filter)
  /-- something that holds as though a permanent said it -/
  | rule (s : Static)
  /-- these objects are copies of something with these copiable values (707.4) -/
  | copy (objs : List ObjId) (face : Face)
  deriving Inhabited

@[cr "611.2" "613.7b" "603.7"]
structure Lasting where
  id : Nat
  kind : LastingKind
  ctx : Ctx
  timestamp : Nat
  duration : Duration
  /-- the turn in which it was created -/
  turn : Nat
  /-- who may pay what to end it, together with everything else that has the same number (116.2c) -/
  stop : Option (Who × List Cost × Nat) := none
  deriving Inhabited

/-! ## Players -/

/-- What happened to a player this turn. -/
structure TurnStats where
  lifeGained : Nat := 0
  lifeGainEvents : Nat := 0
  lifeLost : Nat := 0
  cardsDrawn : Nat := 0
  spellsCast : Nat := 0
  instantsAndSorceriesCast : Nat := 0
  landsPlayed : Nat := 0
  attackers : Nat := 0
  descended : Nat := 0
  damageTaken : Nat := 0
  crimes : Nat := 0
  manaOnSpells : Nat := 0
  lostToRadiation : Nat := 0
  tokensCreated : Nat := 0
  countersOnCreatures : Nat := 0
  attackPower : Nat := 0
  drawnThisStep : Nat := 0
  deriving Repr, BEq, Inhabited, DecidableEq

@[cr "102.1" "119.1" "402.1" "106.4" "702.124d"]
structure Player where
  life : Int := 20
  startingLife : Int := 20
  /-- top card first -/
  library : List ObjId := []
  hand : List ObjId := []
  /-- top card first -/
  graveyard : List ObjId := []
  mana : List ManaUnit := []
  counters : List (CounterKind × Nat) := []
  stats : TurnStats := {}
  designations : List String := []
  /-- tried to draw from an empty library since state-based actions were last checked -/
  drewFromEmpty : Bool := false
  lost : Bool := false
  mulligans : Nat := 0
  /-- combat damage dealt to this player by each commander, identified by its owner and name -/
  commanderDamage : List ((PlayerId × String) × Nat) := []
  /-- how many times this player has cast each commander from the command zone -/
  commanderCasts : List (String × Nat) := []
  /-- steps this player will skip the next time they come (614.10) -/
  skips : List Step := []
  skipTurns : Nat := 0
  /-- cards this player owns outside the game (100.4, 400.11) -/
  outside : List ObjId := []
  /-- the companion this player revealed and hasn't put into their hand yet (702.139) -/
  companion : Option ObjId := none
  /-- who will control this player during their next turn (724.1) -/
  nextController : Option PlayerId := none
  /-- the top card of this player's library, if the library is being played with that card revealed -/
  shown : Option ObjId := none
  /-- this player has cast a spell in this game -/
  hasCast : Bool := false
  deriving Repr, BEq, Inhabited

/-! ## Combat -/

@[cr "506.4" "508.1k" "509.1g" "509.1h"]
structure Attacker where
  obj : ObjId
  defender : Defender
  /-- once blocked, an attacker stays blocked even if the blockers are removed -/
  blocked : Bool := false
  blockers : List ObjId := []
  /-- something required it to attack when attackers were declared (506.7) -/
  forced : Bool := false
  /-- attacking creatures with the same number are in a band (702.22) -/
  band : Option Nat := none
  /-- what the attacked permanent was when this creature began to attack it: a planeswalker, a battle, and
  whose it was -/
  prey : Option (Bool × Bool × PlayerId) := none
  /-- the attacked planeswalker or battle has been removed from combat (506.4c) -/
  gone : Bool := false
  deriving Repr, BEq, Inhabited, DecidableEq

@[cr "506.1" "510.4"]
structure Combat where
  attackers : List Attacker := []
  /-- creatures that dealt damage in the first of two combat damage steps -/
  struckFirst : List ObjId := []
  /-- attackers that have left the battlefield during this combat, for ninjutsu and sneak -/
  departed : List Attacker := []
  deriving Repr, BEq, Inhabited, DecidableEq

/-! ## Things that happen -/

/-- Something that happened.  Triggered abilities look at these. -/
@[cr "700.1"]
inductive Fact where
  /-- `old` became `new`, a new object, by moving between zones -/
  | moved (old new : ObjId) (source dest : ZoneKind)
  | damaged (src : ObjId) (to : Target) (n : Nat) (combat : Bool)
  | gainedLife (p : PlayerId) (n : Nat)
  | lostLife (p : PlayerId) (n : Nat)
  | drew (p : PlayerId) (o : ObjId)
  | discarded (p : PlayerId) (old new : ObjId)
  | sacrificed (p : PlayerId) (old new : ObjId)
  | countersPut (p : PlayerId) (o : ObjId) (k : CounterKind) (before n : Nat)
  | countersRemoved (o : ObjId) (k : CounterKind) (n left : Nat)
  | tapped (o : ObjId)
  | untapped (o : ObjId)
  | attacked (p : PlayerId) (attacks : List (ObjId × Defender))
  /-- attacker with all of its blockers, recorded once blocks are declared -/
  | blocked (attacker : ObjId) (blockers : List ObjId)
  | unblocked (attacker : ObjId) (d : Defender)
  | cast (p : PlayerId) (o : ObjId)
  | targeted (t : Target) (source : ObjId)
  | began (s : Step)
  | scried (p : PlayerId)
  | surveiled (p : PlayerId)
  | cycled (p : PlayerId) (o : ObjId)
  | transformed (o : ObjId)
  /-- an object got a designation that it didn't have -/
  | designated (o : ObjId) (tag : String)
  | turnedFaceUp (o : ObjId)
  | playedLand (p : PlayerId) (o : ObjId)
  | lostGame (p : PlayerId)
  | createdToken (p : PlayerId) (o : ObjId)
  /-- a door of a Room was unlocked; `full` if that was the last locked one -/
  | unlocked (p : PlayerId) (o : ObjId) (right full : Bool)
  | mutated (o : ObjId)
  | crime (p : PlayerId)
  /-- the mana this player has spent on spells this turn went from `before` to `after` -/
  | spentOnSpells (p : PlayerId) (before after : Nat)
  /-- a permanent's mana ability with {T} in its cost has resolved and made this mana -/
  | tappedForMana (p : PlayerId) (o : ObjId) (ms : List ManaType)
  /-- a player did something named, with an object, to an object, together with others -/
  | did (d : Deed) (p : PlayerId) (what to : Option ObjId) (n : Int) (others : List ObjId)
  | dayNight (night : Bool)
  /-- a creature was declared as a blocker of these attackers -/
  | blocks (blocker : ObjId) (attackers : List ObjId)
  | prevented (src : ObjId) (to : Target) (n : Nat)
  /-- a creature entered blocking an attacker that was blocked already -/
  | blockerJoined (attacker blocker : ObjId)
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Something that happened earlier in the turn, with the characteristics that the objects in it had just
after it, unless they were gone by then. -/
@[cr "608.2i"]
structure Memory where
  fact : Fact
  /-- worked out only if something asks about the past -/
  was : Thunk (List (ObjId × Chars)) := .pure []
  deriving Inhabited

/-- The objects that a fact is about. -/
def Fact.objects : Fact → List ObjId
  | .moved _ o .. | .drew _ o | .countersPut _ o .. | .countersRemoved o .. | .tapped o | .untapped o
  | .unblocked o _ | .cast _ o | .cycled _ o | .transformed o | .designated o _ | .turnedFaceUp o | .playedLand _ o
  | .createdToken _ o | .unlocked _ o .. | .mutated o | .tappedForMana _ o _ => [o]
  | .damaged s t .. | .prevented s t _ | .targeted t s => s :: match t with | .object o => [o] | .player _ => []
  | .discarded _ _ o | .sacrificed _ _ o => [o]
  | .attacked _ as => as.flatMap fun (o, d) => o :: match d with | .object x => [x] | .player _ => []
  | .blocked a bs => a :: bs
  | .blocks b as => b :: as
  | .blockerJoined a b => [a, b]
  | .did _ _ a b _ others => a.toList ++ b.toList ++ others
  | .gainedLife .. | .lostLife .. | .began _ | .scried _ | .surveiled _ | .lostGame _ | .crime _
  | .spentOnSpells .. | .dayNight _ => []

/-- A triggered ability that has triggered but isn't on the stack yet (603.3). -/
@[cr "603.2" "603.3"]
structure Pending where
  body : Body
  ctx : Ctx
  condition : Cond := .always
  key : AbilityKey
  deriving Inhabited

/-! ## The game -/

/-- Where the game is within a step. -/
@[cr "117.3" "117.4" "117.5" "500.2" "103.1" "104.1"]
inductive Stage where
  /-- before the first turn (103); `n` counts the stages of setting up -/
  | setup (n : Nat)
  /-- turn-based actions and abilities that trigger at the beginning of the step -/
  | stepBegins
  /-- a player would receive priority: check state-based actions and triggers first -/
  | settle (next : PlayerId)
  /-- `p` has priority after `passed` players in a row have passed -/
  | priority (p : PlayerId) (passed : Nat)
  | resolveTop
  | stepEnds
  | over
  deriving DecidableEq, Repr, Inhabited

@[cr "104.1" "104.2" "104.4"]
inductive Outcome where
  | winner (p : PlayerId)
  | draw
  deriving DecidableEq, Repr, Inhabited

/-- Rules that differ between ways to play. -/
@[cr "103.4" "903.7" "903.10a" "103.8a"]
structure Format where
  startingLife : Int := 20
  handSize : Nat := 7
  /-- the minimum deck size (100.2a) -/
  minDeck : Nat := 60
  /-- in a two-player game the starting player skips their first draw -/
  firstPlayerDraws : Bool := false
  commander : Bool := false
  /-- opening hands are set up directly by a test, not drawn -/
  skipSetup : Bool := false
  /-- how many steps in a row may happen by themselves before the game counts as a loop (104.4b) -/
  patience : Nat := 10000
  deriving Repr, BEq, Inhabited

/-- Damage that was dealt this turn, with what matters about its source at the time. -/
@[cr "608.2i" "702.76a" "702.173a"]
structure DamageRecord where
  src : ObjId
  to : Target
  n : Nat
  combat : Bool
  controller : PlayerId
  subtypes : List Subtype := []
  everyCreatureType : Bool := false
  commander : Bool := false
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Something named that was done this turn. -/
structure DeedRecord where
  deed : Deed
  who : PlayerId
  what : Option ObjId := none
  to : Option ObjId := none
  deriving Repr, BEq, Inhabited, DecidableEq

/-- A creature that was declared as an attacker this turn, as it was then. -/
structure AttackRecord where
  who : PlayerId
  obj : ObjId
  subtypes : List Subtype := []
  everyCreatureType : Bool := false
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Something that happens to the whole game. -/
inductive Request where
  | restart (without : List ObjId) (c : Ctx) (e : Effect)
  | subgame (c : Ctx) (e : Effect)
  deriving Inhabited

/-- What an object looks like, without its numbers. -/
structure Sight where
  name : String
  controller : PlayerId
  owner : PlayerId
  zone : ZoneKind
  types : List CardType
  subtypes : List Subtype
  colors : List Color
  abilities : List Ability
  /-- the kinds of counters on it -/
  counters : List CounterKind
  /-- tapped, face down, turned over, phased out, new under its controller's control, deathtouched -/
  flags : List Bool
  designations : List String
  /-- what it is attached to, linked to, or targets, given by what those things look like -/
  others : List (Option Nat) := []
  body : Option Body
  deriving BEq, Inhabited

/-- A picture of the game that can be compared with a later one, to recognize loops. -/
structure Snapshot where
  turn : Nat
  step : Step
  /-- whose decision is next and how many players have passed, if that matters -/
  who : Option (PlayerId × Nat)
  /-- what there is on the battlefield and in exile, each kind of thing once -/
  objects : List Sight
  /-- top object first -/
  stack : List Sight
  /-- the names of the cards in libraries, hands and graveyards -/
  cards : List (List String)
  /-- for each player: whether they have lost, their designations, kinds of counters, and mana -/
  marks : List (Bool × List String × List CounterKind × List String)
  waiting : List Body
  /-- life totals, how many there are of each kind of thing, their sizes, and so on -/
  numbers : List Int
  /-- how often things have happened this turn -/
  tallies : List Int
  /-- tallies that matter only if some text reads them -/
  special : List (TurnStat × Int) := []
  /-- how much of `Game.memory` there was -/
  past : Nat := 0
  deriving BEq, Inhabited

structure Game where
  objs : Array Obj := #[]
  players : Array Player := #[]
  /-- the cards that exist, for effects that ask for a card by name (108.1); if it's empty, those that are
  part of this game stand in for it -/
  oracle : List Card := []
  /-- in order of arrival -/
  battlefield : List ObjId := []
  /-- top object first (405.2) -/
  stack : List ObjId := []
  exile : List ObjId := []
  command : List ObjId := []
  active : PlayerId := 0
  turn : Nat := 0
  step : Step := .untap
  /-- the rest of this turn -/
  upcoming : List Step := []
  extraTurns : List PlayerId := []
  /-- if this turn is an extra one: how many there were when it began, itself included -/
  extraNow : Option Nat := none
  /-- what holds during certain extra turns; each is given by how many extra turns there were once it had
  been added -/
  turnRules : List (Nat × Ctx × Static) := []
  /-- whose turn it was last, not counting extra turns -/
  regularTurn : PlayerId := 0
  /-- during this turn, the choices of the first player are made by the second (724) -/
  control : Option (PlayerId × PlayerId) := none
  stage : Stage := .setup 0
  combat : Combat := {}
  lasting : List Lasting := []
  pending : List Pending := []
  clock : Nat := 1
  /-- `none` until it becomes day or night (732.1); then whether it is night -/
  night : Option Bool := none
  monarch : Option PlayerId := none
  /-- damage dealt this turn -/
  damageLog : List DamageRecord := []
  /-- the steps of this turn that have begun -/
  history : List Step := []
  /-- what the rules have a name for that was done this turn -/
  deeds : List DeedRecord := []
  /-- everything that has happened this turn -/
  memory : List Memory := []
  /-- … and everything that happened during the turn before -/
  lastMemory : List Memory := []
  /-- creatures that have entered the battlefield this turn, and under whose control -/
  arrivals : List (ObjId × PlayerId) := []
  /-- creatures that have been declared as attackers this turn -/
  attacks : List AttackRecord := []
  /-- modes chosen this turn for "choose one that hasn't been chosen this turn" -/
  modesThisTurn : List (AbilityKey × Nat) := []
  /-- abilities whose "do this only once each turn" has been done this turn (603.2h) -/
  acted : List AbilityKey := []
  /-- instructions that follow immediately, because of a replacement effect (615.5) -/
  followUps : List (Ctx × Effect) := []
  /-- a spell or ability is being put on the stack: cards drawn now stay face down (121.8) -/
  casting : Bool := false
  /-- a special action is being taken (401.5) -/
  acting : Bool := false
  /-- players the top card of whose library certain players can see, as of the last check (401.5) -/
  tops : List (PlayerId × List PlayerId) := []
  /-- the static abilities, given by their sources, that players ignore this turn (116.2d) -/
  ignoring : List (PlayerId × ObjId) := []
  /-- what happens first in the next turn, because an earlier one was skipped (614.10b) -/
  atNextTurn : List (Ctx × Effect) := []
  creaturesDied : Nat := 0
  permanentsDied : Nat := 0
  /-- spells cast in the previous turn by its active player, for day and night -/
  lastTurnSpells : Nat := 0
  /-- activations, triggers and resolutions this turn, by ability -/
  uses : List (AbilityKey × Nat) := []
  resolutions : List (AbilityKey × Nat) := []
  /-- abilities that can be activated only once and have been -/
  spent : List AbilityKey := []
  /-- permanent types already used with a once-per-type permission this turn -/
  typesPlayed : List (ObjId × CardType) := []
  outcome : Option Outcome := none
  format : Format := {}
  /-- a player's turn is ending early (725.1) -/
  endingTurn : Bool := false
  /-- what is to happen to the game as a whole once the current spell or ability has resolved -/
  request : Option Request := none
  /-- who takes the first turn, if that isn't left to chance (728.1a) -/
  first : Option PlayerId := none
  /-- what happens just before the first turn begins (728.4) -/
  beforeFirst : List (Ctx × Effect) := []
  /-- how many objects in a row have resolved without anyone doing or choosing anything -/
  idle : Nat := 0
  /-- what the game looked like after each of them -/
  seen : List Snapshot := []
  /-- how many things players have done in this step -/
  busy : Nat := 0
  /-- who did what in which position, the latest first; only if a lot has been done in this step -/
  choices : List (Snapshot × PlayerId × String × Nat × Nat) := []
  deriving Inhabited

namespace Obj

/-- Whether the object still exists where this entry says. -/
def live (o : Obj) : Bool := o.movedTo.isNone && o.zone != .outside

def counter (o : Obj) (k : CounterKind) : Nat := (o.counters.lookup k).getD 0

/-- What a copy of this spell or ability knows about its casting.  The decisions are copied, but a copied
spell wasn't cast, and no mana was spent on it. -/
@[cr "707.10"]
def castOfCopy (o : Obj) : CastInfo :=
  let c := { o.cast with wasCast := false, exileAfter := false }
  if o.kind == .ability then c else { c with manaSpent := [], manaFrom := [] }

/-- A bestowed permanent or spell stops being bestowed: it's a creature again (702.103e–g). -/
@[cr "702.103e" "702.103f"]
def unbestow (o : Obj) : Obj :=
  { o with attachedTo := none, cast := { o.cast with tags := o.cast.tags.filter (· != "bestowed") } }

/-- A face-down permanent or spell is a 2/2 creature with no other characteristics (708.2a). -/
@[cr "708.2" "708.2a" "701.40a" "701.58a" "702.168a"]
def faceDownFace (ward : Bool := false) : Face :=
  { line := { types := [.creature] }, power := some 2, toughness := some 2
    abilities := if ward then [.keyword { kind := .ward, cost := [.mana [.generic 2]] }] else [] }

/-- The face whose characteristics are in use, before copy effects. -/
@[cr "710.1" "710.1a" "710.1b" "710.1c" "710.2" "709.3b" "709.4" "709.5" "709.5c" "712.6" "712.6a" "712.6c" "712.6d" "712.6e" "712.8" "712.8a" "715.4"
     "716.3b" "716.4" "721.3b" "721.4" "723.4"]
def printedFace (o : Obj) : Face :=
  let face := if o.back then o.card.back.getD o.card.front else o.card.front
  match o.card.layout, o.card.back with
  | .split, some b => if o.zone == .stack then face else o.card.front.combine b
  | .room, some b =>
    if o.zone == .stack then face
    else if o.zone == .battlefield then o.card.front.room b
      (o.designations.contains "left unlocked") (o.designations.contains "right unlocked")
    else o.card.front.combine b
  -- flipping changes neither the color nor the mana cost (710.1c)
  | .flip, some b =>
    if o.back && o.zone == .battlefield then { b with manaCost := o.card.front.manaCost } else o.card.front
  | _, _ => face

/-- Copiable values: printed values as modified by copy effects and face-down status (707.2). -/
@[cr "121.8" "406.3a" "707.2" "707.3" "613.2" "613.2a" "613.2b" "613.2c"]
def copiable (o : Obj) : Face :=
  if o.hidden.isSome then {} else if o.faceDown then
    let f := faceDownFace (o.designations.contains "cloaked" || o.cast.tags.contains "disguised")
    if o.under.isEmpty then f else { f with abilities := f.abilities ++ o.under }
  else o.copyOf.getD o.printedFace

/-- What a copy of this object copies.  Being flipped is a status, which isn't copied (110.5a, 707.2). -/
@[cr "707.2" "110.5a"]
def toCopy (o : Obj) : Face :=
  if o.card.layout == .flip && !o.faceDown && o.copyOf.isNone then o.card.front else o.copiable

/-- Can this player see which card this is?  Hands and libraries are hidden, and so are cards outside the
game (400.2, 401.2, 402.3), face-down cards in exile (406.3) and face-down spells and permanents (708.5),
unless the player knows the card some other way. -/
@[cr "400.2" "401.2" "402.3" "404.2" "406.3" "708.5"]
def visibleTo (o : Obj) (p : PlayerId) : Bool :=
  o.seenBy.contains p || match o.zone with
  | .battlefield | .stack | .command => !o.faceDown
  | .graveyard => true
  | .exile => match o.hidden with
    | none => !o.faceDown
    | some ps => ps.contains p
  | .hand => o.hidden.isNone && o.owner == p
  | .library => false
  | .outside => o.kind != .card || o.owner == p

end Obj

/-! ## Updating counters kept in association lists -/

def setCount {α} [BEq α] (l : List (α × Nat)) (k : α) (n : Nat) : List (α × Nat) :=
  if l.any (·.1 == k) then
    (l.map fun e => if e.1 == k then (e.1, n) else e).filter (·.2 != 0)
  else if n == 0 then l else l ++ [(k, n)]

def getCount {α} [BEq α] (l : List (α × Nat)) (k : α) : Nat := (l.lookup k).getD 0

namespace Game

def obj (g : Game) (o : ObjId) : Obj := g.objs[o]?.getD default

/-- What a spell or ability remembers of the objects that were just used to pay its costs. -/
@[cr "400.7j"]
def paidWith (g : Game) (c : CastInfo) (paid : List ObjId) : CastInfo :=
  { c with paid, became := paid.filterMap fun o => (g.obj o).movedTo.map ((o, ·)) }

/-- The copy effects in force, in timestamp order: those that last for a while (707.4), and Auras that make
what they enchant a copy of something chosen as they entered (707.2c). -/
@[cr "707.2c" "707.4" "613.2a"]
def copying (g : Game) : List (ObjId × Face) :=
  let lasting := g.lasting.flatMap fun l => match l.kind with
    | .copy os f => os.map fun o => (l.timestamp, o, f)
    | _ => []
  let auras := g.battlefield.filterMap fun a =>
    let ob := g.obj a
    match ob.notedFace, ob.attachedTo with
    | some f, some (.object o) =>
      if !ob.phasedOut && ob.copiable.abilities.any (· matches .static .hostIsCopy ..) then
        some (ob.timestamp, o, f) else none
    | _, _ => none
  ((lasting ++ auras).mergeSort fun a b => a.1 ≤ b.1).map (·.2)

/-- An object with the copy effects that apply to it. -/
@[cr "613.2a"]
def current (g : Game) (o : ObjId) : Obj :=
  let ob := g.obj o
  match g.copying.reverse.lookup o with
  | some f => { ob with copyOf := some f }
  | none => ob

def player (g : Game) (p : PlayerId) : Player := g.players[p]?.getD default

def modifyObj (g : Game) (o : ObjId) (f : Obj → Obj) : Game := { g with objs := g.objs.modify o f }

def modifyPlayer (g : Game) (p : PlayerId) (f : Player → Player) : Game :=
  { g with players := g.players.modify p f }

def numPlayers (g : Game) : Nat := g.players.size

/-- Who makes the choices of this player: someone else while they are being controlled (724). -/
@[cr "724.1" "724.3" "724.5" "724.5a" "724.8" "724.9"]
def decider (g : Game) (p : PlayerId) : PlayerId :=
  match g.control with
  | some (q, by_) => if p == q then by_ else p
  | none => p

/-- Players still in the game. -/
def livingPlayers (g : Game) : List PlayerId :=
  (List.range g.numPlayers).filter fun p => !(g.player p).lost

/-- Every player in turn order starting with `p`. -/
@[cr "101.4" "103.1" "102.1"]
def turnOrderFrom (g : Game) (p : PlayerId) : List PlayerId :=
  ((List.range g.numPlayers).map fun i => (p + i) % g.numPlayers).filter
    fun q => !(g.player q).lost

/-- Active player, nonactive player order (101.4). -/
@[cr "101.4"]
def apnap (g : Game) : List PlayerId := g.turnOrderFrom g.active

@[cr "102.2" "102.3"]
def opponents (g : Game) (p : PlayerId) : List PlayerId :=
  (g.turnOrderFrom p).filter (· != p)

/-- The next player in turn order. -/
def nextPlayer (g : Game) (p : PlayerId) : PlayerId :=
  ((g.turnOrderFrom (p + 1)).head?).getD p

/-- Who makes a choice: if a rule or effect wants one from a player who has left the game, the next player
in turn order makes it (800.4h). -/
@[cr "800.4h"]
def stillHere (g : Game) (p : PlayerId) : PlayerId := if (g.player p).lost then g.nextPlayer p else p

/-- The ids in a zone.  For library, hand and graveyard, every player's zone together. -/
@[cr "400.1"]
def zone (g : Game) : ZoneKind → List ObjId
  | .battlefield => g.battlefield
  | .stack => g.stack
  | .exile => g.exile
  | .command => g.command
  | .library => g.players.toList.flatMap (·.library)
  | .hand => g.players.toList.flatMap (·.hand)
  | .graveyard => g.players.toList.flatMap (·.graveyard)
  | .outside => []

/-- Add an object to the array and to its zone's list.  Libraries, graveyards and the stack receive
it on top. -/
def insertInZone (g : Game) (o : ObjId) (owner : PlayerId) (z : ZoneKind) (atBottom : Bool := false) :
    Game :=
  match z with
  | .battlefield => { g with battlefield := g.battlefield ++ [o] }
  | .stack => { g with stack := o :: g.stack }
  | .exile => { g with exile := g.exile ++ [o] }
  | .command => { g with command := g.command ++ [o] }
  | .library => g.modifyPlayer owner fun p =>
      { p with library := if atBottom then p.library ++ [o] else o :: p.library }
  | .hand => g.modifyPlayer owner fun p => { p with hand := p.hand ++ [o] }
  | .graveyard => g.modifyPlayer owner fun p => { p with graveyard := o :: p.graveyard }
  | .outside => g

def removeFromZone (g : Game) (o : ObjId) (owner : PlayerId) (z : ZoneKind) : Game :=
  match z with
  | .battlefield => { g with battlefield := g.battlefield.filter (· != o) }
  | .stack => { g with stack := g.stack.filter (· != o) }
  | .exile => { g with exile := g.exile.filter (· != o) }
  | .command => { g with command := g.command.filter (· != o) }
  | .library => g.modifyPlayer owner fun p => { p with library := p.library.filter (· != o) }
  | .hand => g.modifyPlayer owner fun p => { p with hand := p.hand.filter (· != o) }
  | .graveyard => g.modifyPlayer owner fun p => { p with graveyard := p.graveyard.filter (· != o) }
  | .outside => g.modifyPlayer owner fun p => { p with outside := p.outside.filter (· != o) }

/-- Only these players still get their extra turns.  What was to hold during the others goes with them. -/
def keepTurns (g : Game) (stays : PlayerId → Bool) : Game :=
  { g with
    extraTurns := g.extraTurns.filter stays
    turnRules := g.turnRules.filterMap fun (k, c, r) =>
      let rest := g.extraTurns.drop (g.extraTurns.length - k)
      if rest.head?.any stays then some ((rest.filter stays).length, c, r) else none }

/-- The players who can see which card an object is. -/
def watchers (g : Game) (ob : Obj) : List PlayerId := (List.range g.numPlayers).filter ob.visibleTo

/-- These players get to know which cards these are: they look at them, or the cards are revealed to
everyone (701.20).  Nothing else about the cards changes (701.20b). -/
@[cr "701.20a" "701.20b" "701.20c" "701.20e"]
def learn (g : Game) (ps : List PlayerId) (os : List ObjId) : Game :=
  os.foldl (init := g) fun g o =>
    if ps.all (g.obj o).seenBy.contains then g else
    g.modifyObj o fun ob => { ob with seenBy := ob.seenBy ++ ps.filter (!ob.seenBy.contains ·) }

/-- From now on, only these players know which of these cards is which. -/
def forget (g : Game) (except : List PlayerId) (os : List ObjId) : Game :=
  os.foldl (init := g) fun g o =>
    if (g.obj o).seenBy.all except.contains then g else
    g.modifyObj o fun ob => { ob with seenBy := ob.seenBy.filter except.contains }

/-- Create a brand new object. -/
def newObj (g : Game) (mk : ObjId → Obj) (atBottom : Bool := false) : Game × ObjId :=
  let id := g.objs.size
  let o := { mk id with id }
  let g := { g with objs := g.objs.push o, clock := g.clock + 1 }
  (g.insertInZone id o.owner o.zone atBottom, id)

end Game

/-! ## Views

Continuous effects are not stored in objects.  A `View` holds the characteristics of the objects that
matter right now, as computed by the layer system in `MTG.Layers`. -/

structure View where
  map : Std.HashMap ObjId Chars := {}
  deriving Inhabited

/-- A game together with the current view of it and the point of view of one ability. -/
structure Env where
  g : Game
  v : View
  c : Ctx
  /-- characteristics that certain objects had at an earlier moment that is being considered -/
  was : List (ObjId × Chars) := []

/-! ## The game monad -/

/-- Why a procedure stopped early. -/
inductive Stop where
  /-- the player tried something the rules don't allow; the game is rewound (734.1) -/
  | illegal (why : String)
  /-- nesting of mana abilities inside costs inside mana abilities got too deep -/
  | tooDeep
  deriving Repr, Inhabited, DecidableEq

/-- Computations that read and change the game, ask questions, and may turn out to be illegal. -/
abbrev M := StateT Game (ExceptT Stop (Prog Game))

namespace M

def ask (q : Query) : M q.Answer := fun g => ExceptT.mk (.ask g q fun a => .pure (.ok (a,
  -- where there is a choice, or luck, there is no loop of mandatory actions; passing priority is no action
  match q with
  | .choose _ .priority .. => g
  -- choosing an order isn't an optional action either
  | .choose _ (.orderTriggers) .. | .choose _ (.orderReplacements) .. | .choose _ (.orderCards) ..
  | .choose _ (.timestamps) .. | .choose _ (.whichFirst) .. => g
  | _ => { g with idle := 0, seen := [] })))

def illegal {α} (why : String) : M α := throw (.illegal why)

def require (b : Bool) (why : String) : M Unit := if b then pure () else illegal why

/-- Try something.  If it turns out to be illegal, the game returns to exactly how it was. -/
@[cr "734.1" "734.2" "601.2" "602.2"]
def attempt {α} (m : M α) : M (Except String α) := fun g => ExceptT.mk <|
  Prog.bind (m g).run fun
    | .ok (a, g') => .pure (.ok (.ok a, g'))
    | .error (.illegal why) => .pure (.ok (.error why, g))
    | .error .tooDeep => .pure (.ok (.error "nested too deeply", g))

/-- Choose between `lo` and `hi` of a list of things. -/
def choose {α} (who : PlayerId) (why : Prompt) (options : List (Choice × α)) (lo hi : Nat) :
    M (List α) := do
  if options.isEmpty || hi == 0 then return []
  let who := (← get).stillHere who
  let a ← ask (.choose who why (options.map (·.1)) lo hi)
  return a.1.filterMap fun i => (options[i.1]?).map (·.2)

/-- Choose exactly one, if there is any choice to make. -/
def chooseOne {α} (who : PlayerId) (why : Prompt) (options : List (Choice × α)) : M (Option α) :=
  match options with
  | [] => return none
  | [(_, a)] => return some a
  | _ => return (← choose who why options 1 1).head?

def chooseObjects (who : PlayerId) (why : Prompt) (os : List ObjId) (lo hi : Nat) : M (List ObjId) :=
  if os.length ≤ lo then return os else choose who why (os.map fun o => (.object o, o)) lo hi

def yesNo (who : PlayerId) (why : Prompt) : M Bool := do
  return (← choose who why [(.no, false), (.yes, true)] 1 1).headD false

/-- `b`, and then `m`.  (In `b && (← m)`, `m` would be carried out whatever `b` is.) -/
def andThen (b : Bool) (m : M Bool) : M Bool := if b then m else return false

def number (who : PlayerId) (why : Prompt) (lo hi : Nat) : M Nat := do
  if hi ≤ lo then return lo
  let who := (← get).stillHere who
  return (← ask (.number who why lo hi)).1

/-- Let the player arrange things in any order. -/
def order {α} (who : PlayerId) (why : Prompt) (options : List (Choice × α)) : M (List α) := do
  if options.length ≤ 1 then return options.map (·.2)
  choose who why options options.length options.length

/-- Put a list in a random order. -/
@[cr "701.24a"]
def randomOrder {α} (l : List α) : M (List α) := do
  if l.length ≤ 1 then return l
  let a ← ask (.shuffle l.length)
  return a.1.filterMap fun i => l[i.1]?

def randomOne {α} (l : List α) : M (Option α) := do
  match l with
  | [] => return none
  | a :: _ =>
    let i ← ask (.random (l.length - 1))
    return some (l[i.val]?.getD a)

/-! ### Choices made at the same time -/

/-- What doing something now would lead to: a result without any question, or first a question to a player
(`none`: to chance). -/
inductive Peek (α : Type) where
  | done (a : α) (g : Game)
  | asks (who : Option PlayerId)
  | failed (why : Stop)

/-- Look at how a computation begins, without answering anything. -/
def peek {α} (m : M α) (g : Game) : Peek α :=
  match (m g).run with
  | .pure (.ok (a, g')) => .done a g'
  | .pure (.error why) => .failed why
  | .ask _ (.choose who ..) _ | .ask _ (.number who ..) _ => .asks (some who)
  | .ask _ (.shuffle _) _ | .ask _ (.random _) _ => .asks none

/-- Several events happen at the same time, and players make choices about each of them.  `step all x`
takes `x` one choice further; its results take the place of `x`, and those marked `true` are finished.
What needs no choice happens at once.  Then the first player in APNAP order who has a choice to make makes
it, and everything is looked at again: if that choice means that an earlier player has to choose, that
player is next (101.4d).  Players who have several choices to make choose which comes first (101.4c). -/
@[cr "101.4" "101.4b" "101.4c" "101.4d"]
def together {σ : Type} [Inhabited σ] (name : σ → Choice) (step : List σ → σ → M (List (σ × Bool))) :
    Nat → List (σ × Bool) → M (List σ)
  | 0, l => return l.map (·.1)
  | fuel + 1, l => do
    let mut waiting : List (Nat × Option PlayerId) := []
    for (x, finished) in l, i in List.range l.length do
      if finished then continue
      let others := (l.eraseIdx i).map (·.1)
      match peek (step others x) (← get) with
      | .done new g =>
        set g
        return ← together name step fuel (l.take i ++ new ++ l.drop (i + 1))
      | .asks who => waiting := waiting ++ [(i, who)]
      | .failed why => throw why
    let act (i : Nat) : M (List σ) := do
      let new ← step ((l.eraseIdx i).map (·.1)) (l[i]?.getD default).1
      together name step fuel (l.take i ++ new ++ l.drop (i + 1))
    if let some (i, _) := waiting.find? (·.2.isNone) then act i else
    let first := waiting.head?.bind (·.2)
    let some p := ((← get).apnap.find? fun p => waiting.any (·.2 == some p)).or first | return l.map (·.1)
    let mine := waiting.filter (·.2 == some p)
    match ← chooseOne p .whichFirst (mine.map fun (i, _) => (name (l[i]?.getD default).1, i)) with
    | some i => act i
    | none => return l.map (·.1)

end M

end MTG
