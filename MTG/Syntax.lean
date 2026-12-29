import MTG.Basic
import MTG.KeywordKind

/-!
# The language of cards

Card text is represented as data.  Filters, amounts, costs, effects and abilities are ordinary
inductive types, so a card can be printed, compared, inspected ("is this a mana ability?") and
interpreted.  Nothing in this file says what an ability *does*; that is the job of the engine.
-/

namespace MTG

/-- Players are numbered in turn order (103.1): player 0 is the starting player. -/
abbrev PlayerId := Nat

/-- Objects are numbered in order of creation, and a number is never reused.  An object that changes
zones gets a new number, which is how rule 400.7 is formalized. -/
abbrev ObjId := Nat

/-- The zones, plus `outside` for cards outside the game and objects that have ceased to exist. -/
@[cr "400.1" "400.11"]
inductive ZoneKind where
  | library | hand | battlefield | graveyard | stack | exile | command
  | outside
  deriving DecidableEq, Repr, Inhabited

/-- Library and hand are hidden zones; every other zone is public. -/
@[cr "400.2"]
def ZoneKind.isPublic : ZoneKind → Bool
  | .library | .hand | .outside => false
  | _ => true

/-- Steps and stepless phases, in turn order. -/
@[cr "500.1" "501.1" "505.1" "506.1" "512.1"]
inductive Step where
  | untap | upkeep | draw
  | main1
  | beginCombat | declareAttackers | declareBlockers
  /-- The extra combat damage step used when first strike or double strike is involved (510.4). -/
  | firstStrikeDamage
  | combatDamage | endCombat
  | main2
  | endStep | cleanup
  deriving DecidableEq, Repr, Inhabited

def Step.isMain : Step → Bool
  | .main1 | .main2 => true
  | _ => false

def Step.isCombat : Step → Bool
  | .beginCombat | .declareAttackers | .declareBlockers | .firstStrikeDamage | .combatDamage
  | .endCombat => true
  | _ => false

/-- The order of the points in a combat phase that old cards ask about (506.8). -/
def Step.rank : Step → Nat
  | .beginCombat => 1 | .declareAttackers => 2 | .declareBlockers => 3
  | .firstStrikeDamage | .combatDamage => 4 | .endCombat => 5
  | _ => 0

/-- Kinds of counters. -/
@[cr "122.1" "122.1a" "122.1b" "122.1c" "122.1d" "122.1e" "122.1f" "122.1g" "122.1h" "122.1i"
     "122.1j"]
inductive CounterKind where
  | pt (p t : Int)
  | keyword (k : KeywordKind)
  | loyalty | defense | lore | shield | stun | finality | hone
  | poison | energy | rad
  | named (s : String)
  deriving DecidableEq, Repr, Inhabited

@[match_pattern] abbrev CounterKind.p1p1 : CounterKind := .pt 1 1
@[match_pattern] abbrev CounterKind.m1m1 : CounterKind := .pt (-1) (-1)

/-- Comparisons used by card text ("power 4 or greater"). -/
inductive Cmp where
  | lt | le | eq | ge | gt | ne
  deriving DecidableEq, Repr, Inhabited

def Cmp.holds (a : Int) : Cmp → Int → Bool
  | .lt, b => a < b
  | .le, b => a ≤ b
  | .eq, b => a == b
  | .ge, b => a ≥ b
  | .gt, b => a > b
  | .ne, b => a != b

/-- Numbers that can be read off an object. -/
inductive Stat where
  | power | toughness | manaValue | loyalty | basePower | baseToughness
  /-- "total power and toughness" -/
  | powerAndToughness
  /-- by how much toughness is greater than power -/
  | toughnessMinusPower
  /-- the power without its minus sign -/
  | absPower
  deriving DecidableEq, Repr, Inhabited

/-- What the game remembers about each player's current turn, for effects that look back (608.2i). -/
@[cr "608.2i"]
inductive TurnStat where
  | lifeGained | lifeGainEvents | lifeLost | cardsDrawn | spellsCast | instantsAndSorceriesCast
  | landsPlayed | attackers | descended | damageTaken | crimes | manaOnSpells
  /-- life lost because of rad counters (729.1a) -/
  | lostToRadiation
  /-- how often this player created one or more tokens -/
  | tokensCreated
  /-- how often this player put counters on a creature -/
  | countersOnCreatures
  /-- the greatest total power with which this player attacked in an earlier combat phase -/
  | attackPower
  /-- cards drawn in the current step -/
  | drawnThisStep
  deriving DecidableEq, Repr, Inhabited

/-- Things that players and objects do which the rules give a name, so that abilities can trigger on them
or ask whether they happened this turn.  Most are keyword actions, or what a keyword ability does. -/
@[cr "702.122b" "702.122c" "702.122e" "702.134c" "702.142b" "702.149c" "702.170e" "702.171c" "702.174c"
     "702.177b" "702.185c" "702.189b" "702.110b" "701.62b" "701.65b" "701.66b" "701.67c" "701.68d"
     "700.10" "700.17" "701.24e" "701.72c"]
inductive Deed where
  /-- a creature is tapped to pay for the crew ability of a Vehicle -/
  | crew
  /-- a crew ability of a Vehicle resolves -/
  | becomeCrewed
  | saddle | mentor | train | boast | exhaust | exploit | giveGift | firebend
  | manifestDread | airbend | earthbend | waterbend | blight | assimilate
  | plot | foretell | warp
  /-- an ability of the object is activated (700.10) -/
  | activate
  /-- … and it is an equip ability -/
  | equip
  /-- choose one or more modes for a spell or ability (700.17) -/
  | faceDilemma
  | shuffle
  | rollDie | winFlip | loseFlip
  /-- return a creature to hand for a beam me up cost -/
  | beamUp
  /-- a permanent phases out, comes off what it was attached to, or changes controllers; a spell or ability
  is countered: triggers on these look back in time (603.10b–e) -/
  | phaseOut | unattach | loseControl | counter
  /-- a loyalty ability is activated; the number is how many loyalty counters were removed to pay for it -/
  | useLoyalty
  /-- a creature is tapped to pay for teamwork -/
  | teamwork
  | powerUp | connive
  deriving DecidableEq, Repr, Inhabited

/-- Deeds that take away what the ability would otherwise look at. -/
@[cr "603.10b" "603.10c" "603.10d" "603.10e"]
def Deed.looksBack : Deed → Bool
  | .phaseOut | .unattach | .loseControl | .counter => true
  | _ => false

/-- Noun phrases in card text that pick out particular objects. -/
@[cr "109.5" "608.2k" "400.7j" "607.1"]
inductive Ref where
  /-- "this creature", "this spell", or the card's own name -/
  | self
  /-- everything chosen for the `i`-th instance of the word "target" -/
  | target (i : Nat := 0)
  /-- "this card", even if it has gone to the graveyard since (400.7f) -/
  | selfCard
  /-- the object in the trigger event, as it was when the event happened -/
  | event
  /-- the new object that the event's object became, e.g. the card in the graveyard (400.7e) -/
  | eventCard
  /-- the source of the damage, life change or spell that caused the event -/
  | eventSource
  /-- "enchanted creature", "equipped creature" -/
  | attached
  /-- "it", "them", "those cards": the result of the previous instruction -/
  | it
  /-- a result stored earlier by `Effect.note` -/
  | noted (slot : Nat)
  /-- the object currently considered by `Effect.eachObject` -/
  | current
  /-- the object whose effect granted this ability -/
  | granter
  /-- "your commander", wherever it is (903.3e) -/
  | yourCommander
  /-- "the exiled card", "cards exiled with this": rule 607 -/
  | linked
  /-- objects used to pay the cost: "the sacrificed creature" -/
  | paid
  /-- the creature this one is paired with (702.95) -/
  | partner
  /-- the creatures this permanent devoured as it entered (702.82b) -/
  | devoured
  /-- everything else that took part in the event, such as the creatures that crewed a Vehicle -/
  | eventOthers
  /-- the objects that the spell or ability in the event targets, or last targeted -/
  | eventTargets
  deriving DecidableEq, Repr, Inhabited

/-- Noun phrases that pick out players. -/
@[cr "109.5" "102.2" "102.3"]
inductive Who where
  | you
  | opponents
  /-- "each opponent other than defending player" -/
  | otherOpponents
  /-- "each player" -/
  | each
  | target (i : Nat := 0)
  | controller (r : Ref)
  | owner (r : Ref)
  /-- the player in the trigger event -/
  | event
  /-- the player currently considered by `Effect.eachPlayer` -/
  | current
  | active
  | defending
  /-- the player chosen as this permanent entered -/
  | chosen
  /-- the opponent promised a gift as this was cast (702.174) -/
  | promised
  /-- everyone who played in the subgame that just ended and didn't win it (730.1) -/
  | losers
  deriving DecidableEq, Repr, Inhabited

/-! ## Amounts, conditions, filters and selections -/

/-- The variants of partner (702.124). -/
@[cr "702.124" "702.124a" "702.124i"]
inductive Partner where
  | partner
  /-- "partner—[text]", such as "Friends forever" -/
  | group (text : String)
  /-- "partner with [name]" -/
  | with (name : String)
  | doctorsCompanion
  | chooseABackground
  deriving DecidableEq, Repr, Inhabited

mutual

/-- Number-valued expressions, evaluated when an effect is applied (608.2h). -/
inductive Amount where
  | lit (n : Int)
  /-- the value of X (107.3) -/
  | x
  /-- the value of X in the costs of another object (107.3e) -/
  | xOf (r : Ref)
  /-- "that much", "this way": the number produced by the previous instruction -/
  | thatMuch
  /-- excess damage dealt by the previous instruction (120.10) -/
  | excess
  /-- the amount in the trigger event -/
  | eventAmount
  | count (s : Sel)
  | countPlayers (w : Who)
  /-- for how many of these players this holds, each of them being `Who.current` in turn -/
  | playersWith (w : Who) (c : Cond)
  /-- how many different values of this kind there are among the selection -/
  | different (stat : Stat) (s : Sel)
  | differentNames (s : Sel)
  | greatest (stat : Stat) (s : Sel)
  | least (stat : Stat) (s : Sel)
  | total (stat : Stat) (s : Sel)
  | stat (stat : Stat) (r : Ref)
  | counters (k : CounterKind) (r : Ref)
  | playerCounters (k : CounterKind) (w : Who)
  /-- all counters on an object, of whatever kind -/
  | allCounters (r : Ref)
  /-- the number of different colors among these objects -/
  | colorsOf (s : Sel)
  /-- the number of card types among these objects -/
  | cardTypesOf (s : Sel)
  /-- the number of creature types among these objects -/
  | creatureTypes (s : Sel)
  /-- how many mana symbols of this color are in the mana costs of these objects -/
  | symbols (c : Color) (s : Sel)
  | manaSpent
  /-- how much mana of this type was spent -/
  | manaSpentOf (t : ManaType)
  /-- how many instant and sorcery spells its caster had cast before this spell that turn, or how many
  spells of any kind anyone had -/
  | spellsBefore (r : Ref) (anyone : Bool := false)
  | colorsSpent
  /-- how much mana, and of how many colors, was spent to cast another object -/
  | manaSpentOn (r : Ref)
  | colorsSpentOn (r : Ref)
  | life (w : Who)
  | startingLife (w : Who)
  | thisTurn (s : TurnStat) (w : Who)
  | creaturesDiedThisTurn
  /-- permanents put into graveyards from the battlefield this turn -/
  | permanentsDiedThisTurn
  /-- the highest life total among all players -/
  | mostLife
  | timesKicked
  /-- how many times the optional cost with this tag was paid -/
  | timesPaid (tag : String)
  /-- how many times this ability has resolved this turn, counting now -/
  | timesResolved
  | devotion (cs : List Color)
  | party (w : Who)
  | domain (w : Who)
  /-- how often these players, or permanents they control, did this during the turn -/
  | deeds (d : Deed) (w : Who)
  /-- how often this has happened this turn; each time counts with the characteristics that the objects had
  then -/
  | happened (t : Trigger)
  /-- … and how often it happened during the turn before this one -/
  | happenedLastTurn (t : Trigger)
  /-- creatures that entered under these players' control this turn, perhaps without counting this one -/
  | creaturesEntered (w : Who) (another : Bool)
  /-- creatures of this type that these players attacked with this turn, as they were when declared -/
  | attackedWith (w : Who) (t : CreatureType)
  /-- the number noted for an object: X as it became monstrous, for example (607.2e, 701.37c) -/
  | notedNumber (r : Ref)
  /-- the sum of the die rolls stored on an object, or the size of its largest group of equal ones
  (706.8) -/
  | storedRolls (r : Ref) (matching : Bool)
  /-- what a creature tapped for a station ability counts for: its power, unless something says
  otherwise (702.184c) -/
  | stationPower (r : Ref)
  | add (a b : Amount)
  | sub (a b : Amount)
  | mul (a b : Amount)
  /-- "the difference between": the greater minus the lesser -/
  | difference (a b : Amount)
  | half (roundUp : Bool) (a : Amount)
  /-- one for every `n`, rounded down -/
  | per (n : Nat) (a : Amount)
  | ite (c : Cond) (a b : Amount)

/-- Conditions: "if", "as long as", "unless". -/
inductive Cond where
  | always
  | not (c : Cond)
  | and (a b : Cond)
  | or (a b : Cond)
  | cmp (a : Amount) (c : Cmp) (b : Amount)
  /-- every object `r` picks out matches `f`, and there is at least one -/
  | isA (r : Ref) (f : Filter)
  | yourTurn
  | step (s : Step)
  | duringCombat
  /-- "if it was kicked" (702.33d) -/
  | kicked
  /-- the optional cost with this tag was paid: buyback, bargain, … -/
  | paid (tag : String)
  /-- "if you cast it" -/
  | wasCast
  | wasCastFromHand
  /-- it was cast at a time when a sorcery could have been cast (307.5a) -/
  | castAtSorceryTime
  /-- "only [before/after] attackers are declared", and other points in the combat phase, perhaps "only
  during combat" as well; `point` is the step that begins there, and the beginning of combat stands for
  the combat phase as a whole (506.8) -/
  | combatTiming (during before : Bool) (point : Step)
  /-- after the first step of this kind this turn has ended (503.2) -/
  | afterStep (s : Step)
  /-- there hasn't been another combat phase this turn -/
  | firstCombat
  | youAttackedThisTurn
  | creatureDiedThisTurn
  /-- a named designation held by the source ("monstrous", "renowned", …) -/
  | designated (tag : String)
  | playerHas (w : Who) (tag : String)
  | day | night
  /-- the target in slot `i` was still legal on resolution -/
  | targetLegal (i : Nat)
  /-- two or more dice were rolled and they all came up the same (706.5) -/
  | rolledDoubles
  /-- "if a Dragon was beheld": what was shown or chosen had the quality then (701.4b) -/
  | beheld
  /-- this anchor word was chosen for the source as it entered (614.12c) -/
  | chosenWord (w : String)
  /-- the source is attacking a player, not a planeswalker or a battle -/
  | attackingPlayer
  /-- a player was dealt combat damage this turn by a source that was under your control then and shared a
  creature type with this spell (702.76a) … -/
  | prowling
  /-- … or was an Assassin or a commander (702.173a) -/
  | freerunning
  /-- it was cast, and its caster hadn't cast a spell earlier in the game -/
  | firstSpellOfGame
  /-- some card type is common to all of these; so it is if there are none -/
  | shareCardType (s : Sel)

/-- Descriptions of objects: "nontoken creature you control with power 4 or greater". -/
inductive Filter where
  | any
  | and (a b : Filter)
  | or (a b : Filter)
  | not (a : Filter)
  | type (t : CardType)
  | supertype (t : Supertype)
  | subtype (t : Subtype)
  | color (c : Color)
  | colorless
  | multicolored
  /-- a card with a permanent type (110.4a) -/
  | permanentCard
  | keyword (k : KeywordKind)
  | token
  /-- "this object"; `not self` is "another" -/
  | self
  | is (r : Ref)
  | controlledBy (w : Who)
  | ownedBy (w : Who)
  | tapped
  | attacking
  | blocking
  | blocked
  /-- an attacking creature that no creature was declared to block (509.1h) -/
  | unblocked
  /-- hasn't been under its controller's control since their turn began, and doesn't have haste -/
  | sick
  | faceDown
  /-- paired with another creature (702.95) -/
  | paired
  /-- has a counter, is equipped, or is enchanted by an Aura its controller controls (700.9) -/
  | modified
  | attachedTo (r : Ref)
  | stat (s : Stat) (c : Cmp) (n : Amount)
  | counter (k : CounterKind)
  | anyCounter
  | named (s : String)
  | sameNameAs (r : Ref)
  /-- has the same name as at least one of these -/
  | sameNameAsAny (s : Sel)
  /-- has one of these names, like "a name originally printed in the … expansion" (206.3) -/
  | namedAmong (names : List String)
  /-- has a partner ability: this one, or else "partner", "partner with" or "partner—" anything (702.124n) -/
  | hasPartner (p : Option Partner)
  | sharesColorWith (r : Ref)
  | sharesTypeWith (r : Ref)
  /-- has a card type in common with it, not a creature type -/
  | sharesCardTypeWith (r : Ref)
  /-- of the type / color / name chosen for the source as it entered -/
  | chosenType
  | chosenColor
  | chosenName
  | spell
  | ability
  /-- a triggered ability on the stack -/
  | triggered
  /-- it's in this zone, or was when it was last there: "a creature" is a permanent, unlike a creature card or
  a creature spell (109.2) -/
  | inZone (z : ZoneKind)
  /-- there's an {X} in its mana cost -/
  | hasX
  /-- mana from a source matching `f` was spent to cast it -/
  | paidWithManaFrom (f : Filter)
  /-- it came from this zone, or it was cast from there -/
  | cameFrom (z : ZoneKind)
  /-- attacking one of these players, not a planeswalker or a battle -/
  | attackingPlayer (w : Who)
  /-- a spell or ability that targets something matching `f` (115.9b) -/
  | targeting (f : Filter)
  /-- … that targets only a single object matching `f` (115.9c) -/
  | targetingOnly (f : Filter)
  /-- a spell or ability with exactly this many targets (115.9a) -/
  | withTargets (n : Nat)
  /-- entered the zone it's in this turn -/
  | arrivedThisTurn
  /-- "dealt damage by [r] this turn" -/
  | damagedThisTurnBy (r : Ref)
  /-- "whose controller was dealt combat damage by [r] this turn" -/
  | controllerCombatDamagedBy (r : Ref)
  | exiledWith (r : Ref)
  /-- "exiled with a card named [this object's name]" (607.2n) -/
  | exiledWithNamesake
  /-- "created with [r]" or "put onto the battlefield with [r]" (607.2c) -/
  | madeWith (r : Ref)
  /-- dealt combat damage to a player this turn -/
  | hitPlayerThisTurn
  | commander
  | designated (tag : String)
  | historic
  | enchanted
  | equipped
  | wasCastBy (w : Who)
  /-- it did this during the turn, to one of these objects if they are given -/
  | did (d : Deed) (to : Option Ref)
  /-- nothing says that it can't do this: "creature that can crew Vehicles" -/
  | ableTo (d : Deed)
  /-- attacking a player whom no other creature is attacking (506.6) -/
  | attackingAlone
  /-- something required it to attack when attackers were declared (506.7) -/
  | hadToAttack
  /-- linked to one of these, as with "assimilated with this" (607, 701.72c) -/
  | linkedTo (r : Ref)
  /-- in the same sector (702.158e) -/
  | sameSector (r : Ref)
  /-- a double-faced permanent with its back face up (701.27h) -/
  | transformed
  /-- it's one of these, even if they have changed zones since -/
  | among (s : Sel)
  /-- it has dealt damage this turn -/
  | dealtDamageThisTurn
  /-- a spell or ability that targets one of these players -/
  | targetingPlayer (w : Who)
  /-- an ability whose source matches `f` (113.7) -/
  | fromSource (f : Filter)
  /-- it was cast as a prepare spell, or is a copy of a spell that was (723.3d) -/
  | prepareSpell
  /-- attacking one of these players or a planeswalker they control -/
  | attackingSide (w : Who)
  /-- something matching `f` is attached to it -/
  | hasAttached (f : Filter)

/-- Sets of objects. -/
inductive Sel where
  | ref (r : Ref)
  | all (z : ZoneKind) (f : Filter)
  | union (a b : Sel)
  /-- the top card of a graveyard -/
  | topOfGraveyard (w : Who)
  /-- the top `n` cards of a library -/
  | top (w : Who) (n : Amount)
  /-- those of `s` that match `f`: "each creature card milled this way" -/
  | only (s : Sel) (f : Filter)
  /-- the objects this happened to earlier this turn, like the spells you've cast -/
  | past (t : Trigger)

/-- Events that triggered abilities watch for. -/
@[cr "603.1" "603.2" "603.6" "603.8" "508.3" "509.3" "715.2"]
inductive Trigger where
  | enters (f : Filter)
  | leaves (f : Filter)
  /-- put into a graveyard from the battlefield (700.4) -/
  | dies (f : Filter)
  /-- put into a graveyard, from the given zone or from anywhere -/
  | putIntoGraveyard (f : Filter) (source : Option ZoneKind)
  | exiled (f : Filter)
  /-- moves out of one zone into another; either may be left open.  Something that leaves a public zone is
  judged by what it was there (603.10a) -/
  | goes (f : Filter) (source dest : Option ZoneKind)
  | attacks (f : Filter)
  /-- a player attacks with at least `n` creatures matching `f` -/
  | playerAttacks (w : Who) (f : Filter) (n : Nat)
  | attacksAlone (f : Filter)
  /-- once, however many creatures it blocks (509.3a) -/
  | blocks (f : Filter)
  /-- once for each attacker matching `g` that it blocks (509.3b) -/
  | blocksA (f g : Filter)
  | becomesBlocked (f : Filter)
  /-- damage from a source matching `src` to such an object or player is prevented (615.13) -/
  | damagePrevented (src : Filter) (obj : Option Filter) (player : Option Who)
  /-- once for each blocker matching `g` -/
  | becomesBlockedBy (f g : Filter)
  | attacksUnblocked (f : Filter)
  /-- a source matching `src` deals damage to an object matching `obj` or a player among `player`;
  `combat` restricts to combat or noncombat damage -/
  | dealsDamage (src : Filter) (obj : Option Filter) (player : Option Who) (combat : Option Bool)
  /-- such an object or player is dealt damage: once, with the total, however many sources deal it -/
  | isDealtDamage (obj : Option Filter) (player : Option Who) (combat : Option Bool)
  | casts (w : Who) (f : Filter)
  /-- becomes the target of a spell or ability controlled by one of `w` -/
  | becomesTarget (f : Filter) (w : Who)
  /-- one of these players becomes the target of a spell or ability controlled by one of `by_` -/
  | playerBecomesTarget (w by_ : Who)
  | gainsLife (w : Who)
  | losesLife (w : Who)
  | draws (w : Who)
  | discards (w : Who) (f : Filter)
  | sacrifices (w : Who) (f : Filter)
  /-- a player puts one or more counters on something matching `f` -/
  | countersPut (w : Who) (k : Option CounterKind) (f : Filter)
  | lastCounterRemoved (k : CounterKind) (f : Filter)
  | taps (f : Filter)
  | untaps (f : Filter)
  | begins (s : Step) (w : Who)
  | scries (w : Who)
  | surveils (w : Who)
  | cycles (f : Filter)
  | transforms (f : Filter)
  /-- gets a designation that it didn't have: "becomes prepared", "when this Class becomes level 2" -/
  | becomes (tag : String) (f : Filter)
  | turnedFaceUp (f : Filter)
  /-- one of `w` does something named, with something matching `f` (the creature that crews, the card
  that is plotted), to something matching `g` -/
  | doesTo (w : Who) (d : Deed) (f g : Filter)
  /-- "when the `n`th [kind] counter is put on [f]" (122.7) -/
  | nthCounter (k : CounterKind) (n : Nat) (f : Filter)
  /-- day becomes night, or night becomes day (732.1a) -/
  | becomesNight | becomesDay
  /-- "whenever [w] attacks [v]": once for each player attacked (508.3e) -/
  | playerAttacksPlayer (w v : Who)
  /-- "attacks a player alone" (506.6) -/
  | attacksPlayerAlone (f : Filter)
  /-- blocks, or becomes blocked by, a number of creatures that fits (509.3e) -/
  | blocksNumber (f : Filter) (c : Cmp) (n : Nat)
  | blockedByNumber (f : Filter) (c : Cmp) (n : Nat)
  | playsLand (w : Who)
  | losesGame (w : Who)
  /-- "When you unlock this door", for the left or the right door of this Room (709.5h) -/
  | unlocks (right : Bool)
  /-- "Whenever you fully unlock a Room" (709.5i) -/
  | fullyUnlocks (w : Who)
  | mutates (f : Filter)
  /-- commits a crime (700.13) -/
  | commitsCrime (w : Who)
  /-- "Whenever you expend `n`" (700.14) -/
  | expends (w : Who) (n : Nat)
  /-- "Whenever [w] taps [f] for mana" (106.12a) -/
  | tapsForMana (w : Who) (f : Filter)
  /-- a state trigger (603.8) -/
  | state (c : Cond)
  /-- a chapter ability of a Saga (715.2) -/
  | chapter (ns : List Nat)
  /-- "whenever one or more …": once, however many matching things happen at the same time -/
  | oneOrMore (t : Trigger)
  /-- … once for each player that they happen to: "deal damage to a player", "a player discards one or more
  cards" -/
  | perPlayer (t : Trigger)
  | either (a b : Trigger)

end

deriving instance Repr, BEq, Inhabited for Amount, Cond, Filter, Sel, Trigger

/-- See `Trigger.doesTo`; the objects don't have to be anything in particular. -/
@[match_pattern] abbrev Trigger.does (w : Who) (d : Deed) (f : Filter := .any) (g : Filter := .any) : Trigger :=
  .doesTo w d f g

instance : AndOp Filter := ⟨.and⟩
instance : OrOp Filter := ⟨.or⟩
instance : Complement Filter := ⟨.not⟩
instance : AndOp Cond := ⟨.and⟩
instance : OrOp Cond := ⟨.or⟩
instance : Complement Cond := ⟨.not⟩
instance (n : Nat) : OfNat Amount n := ⟨.lit n⟩
instance : Coe Nat Amount := ⟨fun n => .lit n⟩
instance : Neg Amount := ⟨fun | .lit n => .lit (-n) | a => .sub (.lit 0) a⟩
instance : Add Amount := ⟨.add⟩
instance : Sub Amount := ⟨.sub⟩
instance : Mul Amount := ⟨.mul⟩
instance : Coe Ref Sel := ⟨.ref⟩
instance : Coe CardType Filter := ⟨.type⟩
instance : Coe Color Filter := ⟨.color⟩
instance : Coe Subtype Filter := ⟨.subtype⟩

/-! ## Costs -/

inductive LibraryPos where
  | top | bottom
  | bottomRandom
  | shuffled
  /-- the owner chooses top or bottom -/
  | ownersChoice
  /-- `n`th from the top; on the bottom if the library is too small (401.7) -/
  | nth (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A cost is an action or payment (118.1). -/
@[cr "118.1" "118.8" "602.1a" "606.4" "107.5" "107.6"]
inductive Cost where
  | mana (m : ManaCost)
  /-- `{T}` -/
  | tap
  /-- `{Q}` -/
  | untap
  | life (n : Amount)
  | sacrificeSelf
  | sacrifice (n : Nat) (f : Filter)
  /-- sacrifice something chosen as costs are announced; the spell costs less by its mana value, or by
  its mana cost symbol by symbol if `byCost` (702.119, 702.48) -/
  | sacrificeToReduce (f : Filter) (byCost : Bool)
  | discardSelf
  | discard (n : Nat) (f : Filter)
  | exileSelf
  /-- exile other cards from one of your zones -/
  | exileFrom (z : ZoneKind) (n : Nat) (f : Filter)
  | removeCounters (k : CounterKind) (n : Nat)
  /-- remove counters, of one kind if it's given, from among permanents you control -/
  | removeCountersAmong (n : Nat) (f : Filter) (k : Option CounterKind := none)
  | putCounters (k : CounterKind) (n : Nat)
  /-- `[+n]`, `[−n]` -/
  | loyalty (n : Int)
  /-- `[−X]` -/
  | loyaltyMinusX
  | tapOthers (n : Nat) (f : Filter)
  /-- tap any number of untapped creatures with total power `n` or greater (crew, saddle) -/
  | tapPower (n : Nat) (f : Filter)
  /-- tap the object that granted this ability -/
  | tapGranter
  | returnToHand (n : Nat) (f : Filter)
  | mill (n : Nat)
  | energy (n : Nat)
  | revealSelf
  /-- `n` generic mana, any of which may be paid by tapping an artifact or creature (701.67) -/
  | waterbend (n : Nat)
  /-- exile `n` objects from among permanents you control and cards in your graveyard (702.167b) -/
  | exileMaterials (n : Nat) (f : Filter)
  /-- exile cards from your graveyard with total mana value `n` or greater (701.59) -/
  | collectEvidence (n : Nat)
  /-- put counters on one permanent you control matching `f`, as in "blight" (701.68) -/
  | putCountersOnOne (k : CounterKind) (n : Nat) (f : Filter)
  /-- blight `n` (701.68) -/
  | blight (n : Amount)
  /-- generic mana equal to an amount worked out as it's paid, as in "ward {X}, where X is …" -/
  | generic (n : Amount)
  /-- this won't untap during your next untap step (701.43) -/
  | exertSelf
  /-- reveal matching cards from your hand or choose matching permanents you control (701.4), and perhaps exile
  them -/
  | behold (f : Filter) (n : Nat := 1) (exile : Bool := false)
  /-- choose a creature type and behold `n` creatures of that type -/
  | beholdKin (n : Nat)
  /-- choose up to one untapped creature matching `f`; tap it, and the spell costs {1} less for each
  point of its power (702.180) -/
  | tapToReduce (f : Filter)
  /-- a cost paid `n` times (702.24) -/
  | repeated (n : Amount) (c : Cost)
  /-- `a` or `b`, chosen as the cost is announced -/
  | either (a b : Cost)
  | both (a b : Cost)
  /-- exile any number of cards from one of your zones, if `what`, added up for each of them as
  `Ref.current`, is at least `n` -/
  | exileTotal (z : ZoneKind) (f : Filter) (what : Amount) (n : Nat)
  /-- remove X counters of this kind from it, where X is chosen as the ability is activated -/
  | removeXCounters (k : CounterKind)
  /-- the player who pays gets `n` counters of this kind -/
  | getCounters (k : CounterKind) (n : Nat)
  /-- put this card into its owner's library -/
  | selfToLibrary (pos : LibraryPos)
  deriving Repr, BEq, Inhabited

/-- A keyword ability together with its parameters.  Unused parameters keep their defaults. -/
@[cr "702.1" "702.1a"]
structure Keyword where
  kind : KeywordKind
  /-- the number in "crew 3", "toxic 1" -/
  n : Nat := 0
  /-- the cost in "ward {2}", "equip {1}" -/
  cost : List Cost := []
  /-- the quality in "protection from red", "affinity for Cats", "enchant creature" -/
  quality : Filter := .any
  /-- for "enchant player" -/
  players : Option Who := none
  /-- a number that isn't fixed, as in "modular—sunburst" (702.44c) -/
  var : Option Amount := none
  /-- the ability it stands for can be activated only this often each turn -/
  perTurn : Option Nat := none
  deriving Repr, BEq, Inhabited

/-! ## Targets -/

/-- One instance of the word "target". -/
@[cr "115.1" "115.2" "115.4" "115.6" "601.2c" "601.2d"]
structure TargetSpec where
  /-- which zone object targets are in; the battlefield unless the text says otherwise -/
  zone : ZoneKind := .battlefield
  /-- which objects can be chosen, if objects can be chosen at all -/
  filter : Option Filter := none
  /-- which players can be chosen, if players can be chosen at all -/
  players : Option Who := none
  lo : Amount := 1
  hi : Amount := 1
  /-- "controlled by different players" -/
  differentControllers : Bool := false
  /-- "from a single graveyard" -/
  singleOwner : Bool := false
  /-- "that share a creature type" -/
  sharingType : Bool := false
  /-- "that share a card type" -/
  sharingCardType : Bool := false
  /-- objects on the stack can be chosen as well, as in "target spell or creature" -/
  orSpell : Bool := false
  /-- "divided as you choose among" -/
  divide : Option Amount := none
  /-- "other targets": different from everything chosen for earlier instances of "target" -/
  distinct : Bool := false
  /-- "with total mana value 6 or less": what is added up, and the most it can come to -/
  totalAtMost : Option (Stat × Amount) := none
  /-- other zones where object targets can be as well -/
  alsoIn : List ZoneKind := []
  /-- "target creature of an opponent's choice": who chooses it, if not the controller (601.7, 602.3) -/
  chooser : Option Who := none
  deriving Repr, BEq, Inhabited

/-! ## Statements that aren't abilities -/

/-- Qualities of an object stated by an effect (113.12). -/
@[cr "113.12" "508.1c" "508.1d" "509.1b" "509.1c" "702.122d" "702.196b" "702.184c"]
inductive Quality where
  | cantAttack | cantBlock | cantBeBlocked
  | cantBeBlockedBy (f : Filter)
  | mustAttack | mustBeBlocked
  /-- attacks this player if able -/
  | mustAttackPlayer (p : PlayerId)
  /-- blocks this attacker if able -/
  | mustBlock (a : ObjId)
  | cantUntap
  /-- "doesn't untap during its controller's untap step" -/
  | staysTapped
  | cantBeCountered
  | cantBeCopied
  | cantActivate
  | cantBeRegenerated
  | goadedBy (p : PlayerId)
  | blocksAdditional (n : Nat)
  /-- counters can't be put on it, not even as it enters (113.6i) -/
  | cantHaveCounters
  /-- "can't have more than `n` counters of this kind on it" (122.4) -/
  | maxCounters (k : CounterKind) (n : Nat)
  /-- "can't crew Vehicles", "can't be beamed up" (702.122d, 702.196b) -/
  | cant (d : Deed)
  /-- "stations permanents using its toughness rather than its power" (702.184c) -/
  | stationsWith (s : Stat)
  /-- "assigns combat damage equal to its toughness rather than its power" (510.1a) -/
  | assignsWith (s : Stat)
  | cantBeBlockedByMoreThan (n : Nat)
  /-- can attack as though it didn't have defender -/
  | attacksDespiteDefender
  | cantAttackAlone
  /-- no more than `n` creatures can attack it each combat -/
  | attackedByAtMost (n : Nat)
  /-- isn't put into a graveyard for having loyalty 0 -/
  | survivesNoLoyalty
  /-- its abilities with {T} or {Q} can be activated as though it had haste -/
  | readyToActivate
  /-- its controller may choose not to untap it during their untap step -/
  | mayStayTapped
  /-- its triggered abilities trigger an additional time -/
  | triggersAgain
  /-- can't be the target of spells and abilities matching `f` -/
  | cantBeTargetedBy (f : Filter)
  deriving Repr, BEq, Inhabited

/-- Statements about players (113.1b, 613.10, 613.11). -/
@[cr "113.1b" "613.10" "613.11" "119.7" "119.8" "305.2" "402.2" "702.11c" "702.16b"]
inductive PlayerQuality where
  | hexproof | shroud
  | protection (f : Filter)
  | noMaxHandSize
  | cantGainLife | cantLoseLife
  | cantLose | cantWin
  | extraLands (n : Nat)
  | flashFor (f : Filter)
  | cantCast (f : Filter)
  | cantPlayLand (f : Filter)
  | cantDraw
  | lookAtTop
  /-- plays with the top card of their library revealed (401.5) -/
  | topRevealed
  | anyManaFor (f : Filter)
  /-- skips this step; skipping the beginning of combat step skips the whole combat phase -/
  | skips (s : Step)
  /-- coins this player flips come up heads, and the player wins those flips (705.3) -/
  | winsFlips
  /-- adds this to the result of each die roll; optional if there is a cost (706.2) -/
  | dieModifier (n : Int) (cost : Option (List Cost))
  /-- may reroll each die once, for a cost (706.2) -/
  | mayReroll (cost : List Cost)
  /-- votes this many additional times (701.38d) -/
  | extraVotes (n : Nat)
  /-- faces each villainous choice this many additional times (701.55c) -/
  | extraDilemmas (n : Nat)
  /-- searches only the top `n` cards when searching a library (701.23f) -/
  | searchesTop (n : Nat)
  /-- you control this player while they search a library (724.2) -/
  | controlledWhileSearching
  /-- gains life rather than losing it because of rad counters (729.1a) -/
  | radiationHeals
  /-- may activate loyalty abilities of matching permanents whenever they could cast an instant -/
  | loyaltyAnyTime (f : Filter)
  /-- the "legend rule" doesn't apply to permanents they control -/
  | noLegendRule
  | maxHandSize (n : Nat)
  /-- creatures they control can't attack -/
  | cantAttack
  /-- doesn't lose the game for having 0 or less life -/
  | survivesNoLife
  | cantSacrifice (f : Filter)
  deriving Repr, BEq, Inhabited

@[cr "601.2f" "118.7"]
inductive CostChange where
  | less (n : Amount)
  | more (n : Amount)
  /-- reduced by an amount of mana given as symbols (118.7b–g) -/
  | lessMana (m : ManaCost)
  deriving Repr, BEq, Inhabited

/-- What must be paid to use a permission to play a card.  An effect may insist on an alternative cost. -/
@[cr "118.9b"]
inductive PlayCost where
  | normal
  | free
  /-- pay these instead of the mana cost -/
  | alternative (cs : List Cost)
  deriving Repr, BEq, Inhabited

/-- Permission to play cards from somewhere, or for something, unusual. -/
@[cr "601.3" "118.9" "604.6" "118.14" "611.3d"]
structure Permission where
  who : Who := .you
  zone : ZoneKind := .hand
  filter : Filter := .self
  lands : Bool := false
  spells : Bool := true
  cost : PlayCost := .normal
  additional : List Cost := []
  anyMana : Bool := false
  /-- "one spell of each permanent type each turn" -/
  oncePerType : Bool := false
  /-- "once each turn, you may …" -/
  oncePerTurn : Bool := false
  /-- only the top card of the library -/
  topOnly : Bool := false
  asFlash : Bool := false
  /-- exile the spell instead of putting it anywhere else when it would leave the stack -/
  exileAfter : Bool := false
  /-- which casting method this is, for "if its evoke cost was paid" and the like -/
  tag : String := ""
  /-- cast or play the other face or half of the card -/
  back : Bool := false
  /-- put it on the stack face down (708.4) -/
  faceDown : Bool := false
  /-- the permission can be used only if this holds -/
  cond : Cond := .always
  /-- only during your main phase while the stack is empty, even for an instant (702.170d) -/
  sorcerySpeed : Bool := false
  /-- cast both halves of a split card (702.102) -/
  fused : Bool := false
  /-- only the normal face, as for a card that went on an adventure -/
  frontOnly : Bool := false
  /-- only on turns after the one in which the permission was given, as for a plotted card -/
  laterTurns : Bool := false
  /-- a permission given by an effect that ends as soon as one card has been played with it -/
  single : Bool := false
  /-- the card can be cast only with an ability of its own that has this tag, like `"sneak"` -/
  onlyOwn : Option String := none
  /-- if the spell becomes a creature, it enters with these counters -/
  counters : List (CounterKind × Nat) := []
  /-- the object that gave the card this way of being cast, which the engine fills in for costs that name
  it (201.5a) -/
  granter : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- "Change the target": how many of the targets may or must be changed (115.7). -/
@[cr "115.7"]
inductive TargetChange where
  /-- all of them, or none -/
  | all
  /-- one of them -/
  | one
  /-- any number of them -/
  | any
  /-- "choose new targets": any may stay as it is -/
  | new
  deriving DecidableEq, Repr, Inhabited

/-- What companion abilities ask of a starting deck (702.139a). -/
@[cr "702.139a"]
inductive DeckCond where
  /-- every card that matches `among` matches `f` -/
  | each (among f : Filter)
  | differentNames (among : Filter)
  /-- at least `n` more cards than the minimum deck size -/
  | extraCards (n : Nat)
  /-- all cards that match share a card type -/
  | sameType (among : Filter)
  deriving Repr, BEq, Inhabited

@[cr "611.2a" "611.2b" "500.5" "514.2"]
inductive Duration where
  | endOfTurn
  | endOfCombat
  | untilYourNextTurn
  | endOfYourNextTurn
  | untilYourNextEndStep
  | whileSourceRemains
  /-- "for as long as you control this creature" -/
  | whileYouControlSource
  /-- until the source, a card in exile, is cast from there -/
  | untilCast
  /-- "for as long as this remains tapped" -/
  | whileSourceTapped
  | forever
  deriving DecidableEq, Repr, Inhabited

/-- How a replacement effect changes a number. -/
inductive Change where
  | times (n : Nat)
  | plus (n : Nat)
  deriving DecidableEq, Repr, Inhabited

@[cr "614.9" "615.1" "615.7" "615.10" "701.10g"]
inductive DamageChange where
  | prevent
  /-- a shield that prevents the next `n` damage -/
  | preventNext (n : Nat)
  /-- "the next time … would deal damage, prevent that damage" (615.8) -/
  | preventNextTime
  /-- "prevent n of that damage" -/
  | reduce (n : Nat)
  | change (c : Change)
  /-- that damage is dealt to an object or a player instead (614.9) -/
  | redirect (obj : Option Ref) (player : Option Who)
  /-- the next `n` damage is dealt to an object or a player instead -/
  | redirectNext (n : Nat) (obj : Option Ref) (player : Option Who)
  /-- that much more, worked out as the damage would be dealt -/
  | more (n : Amount)
  /-- the damage already marked on it is removed as this damage is dealt -/
  | healFirst
  deriving BEq, Repr, Inhabited

@[cr "614.12a" "614.1c"]
inductive AsEnters where
  | creatureType | color | cardName | opponent
  /-- "you may pay any amount of life"; the amount is noted on the object (607.2g) -/
  | anyAmountOfLife
  /-- "you may attach it to something": for an Aura that is being turned face up (303.4k) -/
  | host
  /-- look at an opponent's hand, then choose a card name -/
  | cardNameAfterLooking
  /-- the name of a card with stated characteristics (201.4a) -/
  | nameOf (f : Filter)
  /-- a permanent, whose copiable values are noted for `Static.hostIsCopy` (707.2c) -/
  | permanentToCopy (f : Filter)
  /-- one of these anchor words (607.2f, 614.12c) -/
  | word (ws : List String)
  /-- one of these creature types -/
  | creatureTypeAmong (ts : List CreatureType)
  /-- a number from `lo` to `hi`, noted on the object -/
  | number (lo hi : Nat)
  deriving BEq, Repr, Inhabited

/-- What mana an effect adds. -/
@[cr "106.3" "106.5"]
inductive ManaSpec where
  | exactly (ms : List ManaType)
  /-- one mana, chosen among these types -/
  | oneOf (ms : List ManaType)
  /-- `n` mana of any one color -/
  | anyOneColor (n : Amount)
  /-- `n` mana of one of these types -/
  | manyOf (n : Amount) (ms : List ManaType)
  | many (n : Amount) (m : ManaType)
  | chosenColor
  /-- one mana of any color in your commander's color identity (903.4f) -/
  | commanderIdentity
  /-- mana given by symbols, which may be hybrid, Phyrexian or generic (106.8–106.10) -/
  | symbols (ms : ManaCost)
  /-- one mana of each color found among these objects -/
  | eachColorAmong (s : Sel)
  /-- one mana of any type that the permanent in the event produced -/
  | typeProduced
  deriving Repr, BEq, Inhabited

/-- Restrictions and extra effects attached to mana (106.6). -/
@[cr "106.6"]
structure ManaRider where
  /-- may be spent only to cast spells matching this -/
  onlyCast : Option Filter := none
  /-- … or to activate abilities of sources matching this -/
  orActivate : Option Filter := none
  /-- … or to activate the abilities that this keyword stands for -/
  orKeyword : Option KeywordKind := none
  /-- may be spent on anything but casting spells that match this -/
  notCast : Option Filter := none
  /-- a spell matching the filter that this mana is spent on gains haste until end of turn -/
  givesHaste : Option Filter := none
  /-- a spell matching the filter that this mana is spent on is copied -/
  copies : Option Filter := none
  /-- stays in the pool until end of turn -/
  untilEndOfTurn : Bool := false
  /-- stays in the pool until end of combat -/
  untilEndOfCombat : Bool := false
  deriving Repr, BEq, Inhabited

/-- When a card may be exiled from hand with a special action. -/
@[cr "116.2f" "116.2h" "116.2k"]
inductive SetAsideTiming where
  /-- whenever you could begin to cast it (suspend) -/
  | whenCastable
  /-- any time you have priority during your turn (foretell) -/
  | yourTurn
  /-- during your main phase while the stack is empty (plot) -/
  | sorcery
  deriving DecidableEq, Repr, Inhabited

inductive DiscardHow where
  | theyChoose | youChoose | random
  deriving DecidableEq, Repr, Inhabited

/-! ## Effects, abilities and card faces

These are mutually recursive because effects grant abilities and create tokens that have abilities. -/

/-- What a copy effect may leave as it was (707.9c). -/
@[cr "707.9c"]
inductive CopyPart where
  | colors | name | powerToughness | types | abilities | manaCost
  deriving DecidableEq, Repr, Inhabited

/-- One word of a text replaced by another of the same sort. -/
@[cr "612.1" "612.2"]
inductive Reword where
  | color (old new : Color)
  | land (old new : LandType)
  | creature (old new : CreatureType)
  deriving DecidableEq, Repr, Inhabited

/-- The sorts of words that a text-changing effect may replace. -/
inductive WordKind where
  | color | basicLand | creature
  deriving DecidableEq, Repr, Inhabited

mutual

/-- Instructions carried out during resolution (608.2c). -/
inductive Effect where
  /- control -/
  /-- `w` may pay a cost whenever they have priority to end the lasting effects that `e` creates and to
  stop its delayed triggered abilities (116.2c) -/
  | stoppable (w : Who) (cost : List Cost) (e : Effect)
  /-- you control this player while `e` is carried out (724.2) -/
  | controlDuring (w : Who) (e : Effect)
  /-- the current player faces a villainous choice, perhaps more than once (701.55c) -/
  | dilemma (e : Effect)
  | skip
  /-- the game ends and starts again without these cards; after that, `e` happens, and `it` is those cards
  (728) -/
  | restartGame (without : Sel) (e : Effect)
  /-- the players play a subgame with their libraries as their decks; after that, `e` happens (730) -/
  | playSubgame (e : Effect)
  | seq (a b : Effect)
  | ite (c : Cond) (a b : Effect)
  /-- `w` may do `e`; if they do, `yes`, otherwise `no` (118.12, 608.2d) -/
  | mayDo (w : Who) (e yes no : Effect)
  /-- each of these players decides whether to do it, one after the other; then those who agreed do it, each
  as `Who.current` (101.4) -/
  | eachMay (w : Who) (e : Effect)
  /-- `w` may pay a cost; if they do, `yes`, otherwise `no` (118.12) -/
  | mayPay (w : Who) (cost : List Cost) (yes no : Effect)
  /-- carry out `e` for each of these players in APNAP order (608.2f) -/
  | eachPlayer (w : Who) (e : Effect)
  | eachObject (s : Sel) (e : Effect)
  | times (n : Amount) (e : Effect)
  /-- `w` chooses one of two options -/
  | choose (w : Who) (labelA : String) (a : Effect) (labelB : String) (b : Effect)
  /-- you choose one of these players, who is `Who.current` while `e` is carried out -/
  | choosePlayer (w : Who) (e : Effect)
  /-- carry out `e` as though `w` controlled it: "its controller creates …" -/
  | as (w : Who) (e : Effect)
  /-- store the current "it" so that later instructions can refer to it -/
  | note (slot : Nat)
  /-- make a selection the current "it" -/
  | consider (s : Sel)
  /-- look at cards; they become "it" (701.20e) -/
  | lookAt (s : Sel)
  /-- reveal cards to all players; they become "it" (701.20a) -/
  | reveal (s : Sel)
  /-- choose one of these objects as the current "it" -/
  | oneOf (s : Sel)
  /- life, damage and cards -/
  | damage (src : Ref) (objs : Option Sel) (players : Option Who) (n : Amount)
  /-- several amounts dealt by one source at the same time -/
  | damageParts (src : Ref) (parts : List (Option Sel × Option Who × Amount))
  /-- damage divided as chosen when target slot `i` was chosen -/
  | damageDivided (src : Ref) (slot : Nat)
  | fight (a b : Ref)
  | gainLife (w : Who) (n : Amount)
  | loseLife (w : Who) (n : Amount)
  | setLife (w : Who) (n : Amount)
  | draw (w : Who) (n : Amount)
  | discard (w : Who) (n : Amount) (f : Filter := .any) (how : DiscardHow := .theyChoose)
  | discardHand (w : Who)
  | revealHand (w : Who)
  | mill (w : Who) (n : Amount)
  /-- look at the top cards of an opponent's library (701.29) -/
  | fateseal (n : Amount)
  | scry (n : Amount)
  | surveil (n : Amount)
  /-- look at the top `n`, or reveal them; put up to `m` matching cards into `dest`, the rest into `rest` -/
  | dig (n : Amount) (f : Filter) (m : Amount) (dest : ZoneKind := .hand)
      (rest : ZoneKind := .library) (pos : LibraryPos := .bottomRandom) (tapped : Bool := false)
      (reveal : Bool := false)
  /-- look at the top `n`; you may put one back on top, the rest into your graveyard -/
  | digKeepTop (n : Nat)
  /-- reveal until a matching card; that card to `dest`, the rest to `rest` -/
  | revealUntil (w : Who) (f : Filter) (dest rest : ZoneKind) (tapped : Bool := false)
  /-- top five in two piles; an opponent chooses one for your hand, the other to the graveyard -/
  | piles (n : Nat)
  | search (w : Who) (f : Filter) (n : Amount) (dest : ZoneKind) (tapped : Bool := false)
      (differentNames : Bool := false)
  /-- search a library once for several things, then shuffle: which cards, how many, where they go, and
  whether they are tapped (701.23h) -/
  | searchMany (w : Who) (parts : List (Filter × Amount × ZoneKind × Bool))
  /-- search, then shuffle and put the card on top -/
  | searchToTop (f : Filter)
  /-- search a library for up to `n` cards; they stay there and become "it" (701.23) -/
  | find (w : Who) (f : Filter) (n : Amount)
  /-- find exactly `n` cards with different names, in the library or among the cards the player owns outside
  the game, or none; they stay where they are and become "it" -/
  | findAnywhere (w : Who) (f : Filter) (n : Nat) (zones : List ZoneKind := [.library, .outside])
  /-- reveal, or exile, cards from the top of each of these libraries one after another until the condition
  holds, with those of that library as "it"; then "it" is all of them -/
  | turnOver (w : Who) (untilThis : Cond) (exile : Bool := false)
  | shuffle (w : Who)
  | shuffleGraveyardIntoLibrary (w : Who)
  | exileTop (w : Who) (n : Amount)
  /- objects changing zones -/
  | destroy (s : Sel) (noRegen : Bool := false)
  | sacrifice (w : Who) (n : Amount) (f : Filter := .any)
  /-- each object's controller sacrifices it -/
  | sacrificeThose (s : Sel)
  | exile (s : Sel)
  /-- exile until the source leaves the battlefield (610.3) -/
  | exileUntilLeaves (s : Sel)
  | exileGraveyard (w : Who)
  /-- exile face down; `lookers` may look at the cards for as long as they stay there (406.3) -/
  | exileFaceDown (s : Sel) (lookers : Option Who)
  /-- `w` may bring up to `n` cards they own into the game from outside it (108.3b, 701.23j) -/
  | wish (w : Who) (f : Filter) (n : Nat) (dest : ZoneKind)
  /-- exchange cards of `a`, which are in `za`, with cards of `b`, in `zb` (701.12d, 701.12e) -/
  | exchangeCards (a : Sel) (za : ZoneKind) (b : Sel) (zb : ZoneKind)
  /-- exchange two zones of a player (701.12f) -/
  | exchangeZones (w : Who) (a b : ZoneKind)
  /-- each of these players chooses a party from among creatures they control (700.8d) -/
  | chooseParty (w : Who)
  /-- the card discarded for madness goes to the graveyard, where other effects can find it (400.7k) -/
  | giveUpMadness
  /-- the chosen creature gains the abilities printed below "backup" (702.165) -/
  | backup (below : List Ability)
  | toHand (s : Sel)
  | toLibrary (s : Sel) (pos : LibraryPos)
  | toGraveyard (s : Sel)
  /-- see `Effect.toBattlefield` -/
  | putOnto (s : Sel) (how : EnterHow)
  /-- counter spells and abilities; a spell countered this way may go to another zone than usual -/
  | counterSpell (s : Sel) (dest : ZoneKind := .graveyard)
  | create (w : Who) (n : Amount) (t : Face) (tapped : Bool := false) (attacking : Bool := false)
  /-- create an Aura token attached to an object (303.4i) -/
  | createAttached (w : Who) (t : Face) (to : Ref)
  /-- create double-faced tokens that enter with +1/+1 counters (111.10i) -/
  | createDoubleFaced (w : Who) (n : Amount) (front back : Face) (counters : Amount)
  /-- see `Effect.createCopy` -/
  | copyToken (w : Who) (n : Amount) (r : Ref) (exceptions : List Mod) (tapped attacking : Bool)
  | copySpell (r : Ref) (n : Amount)
  | changeTarget (r : Ref) (how : TargetChange := .all)
  /-- copy a spell or ability for each of these that it could target (707.10d) -/
  | copyForEach (r : Ref) (f : Option Filter) (players : Option Who)
  /-- copy a spell or ability; the copy targets this object (707.10e) -/
  | copyTargeting (r : Ref) (to : Ref)
  /- counters and status -/
  | putCounters (s : Sel) (k : CounterKind) (n : Amount)
  | removeCounters (s : Sel) (k : CounterKind) (n : Amount)
  | doubleCounters (s : Sel) (k : Option CounterKind)
  /-- put on these as many counters of each kind as `r` has, or had when it was last there -/
  | putSameCounters (s : Sel) (r : Ref)
  /-- move counters of a kind, or of every kind, from `r` to another object; if that isn't possible, they stay
  where they are (122.5) -/
  | moveCounters (r to : Ref) (k : Option CounterKind) (n : Amount)
  /-- remove all counters, or any number of them -/
  | takeCounters (s : Sel) (any : Bool := false)
  /-- remove between `lo` and `hi` counters, of whatever kinds, from among these; "it" is what lost some -/
  | removeAmong (s : Sel) (lo hi : Amount)
  /-- one more counter of each kind that these objects and players have -/
  | addEachCounter (s : Sel) (w : Option Who)
  /-- one more counter of a kind that the object has, chosen by you -/
  | anotherCounter (s : Sel)
  /-- counters distributed as chosen when target slot `i` was chosen -/
  | distributeCounters (slot : Nat) (k : CounterKind)
  | playerCounters (w : Who) (k : CounterKind) (n : Amount)
  | proliferate
  | tap (s : Sel)
  | untap (s : Sel)
  | attach (what : Ref) (to : Ref)
  /-- … as though the object were a creature (702.6e) -/
  | attachAnyway (what : Ref) (to : Ref)
  /-- exchange this Aura with an Aura card in your hand (702.65) -/
  | auraSwap
  /-- creatures become blocked though nothing blocks them -/
  | becomeBlocked (s : Sel)
  /-- choose again what attacking creatures are attacking (508.7) -/
  | reselectAttack (s : Sel)
  /-- choose a sector; `it` becomes every creature in it (702.158d) -/
  | chooseSector
  /-- pair two creatures you control (702.95) -/
  | pair (a b : Ref)
  | unattach (s : Sel)
  /-- exile `a` and the first of `b`, which you own and control, then put them onto the battlefield as
  one permanent: the back face of `a` (701.42) -/
  | meld (a : Ref) (b : Sel)
  /-- unlock a door of each of these Rooms (709.5f) -/
  | unlockDoor (s : Sel)
  /-- lock an unlocked half (709.5g) -/
  | lockDoor (s : Sel)
  /-- these permanents become copies of `r`, with exceptions (707.4) -/
  | becomeCopy (s : Sel) (r : Ref) (exceptions : List Mod) (d : Duration)
  /-- "replacing all instances of one color word with another, or …" (612.2) -/
  | changeText (s : Sel) (kinds : List WordKind) (d : Duration := .forever)
  /-- exchange the text boxes of two objects (612.5, 701.12h) -/
  | exchangeText (a b : Ref) (d : Duration := .forever)
  /-- create a token that has the characteristics of the card with this name (111.11) -/
  | createNamed (w : Who) (n : Amount) (name : String)
  /-- choose the name of a card that matches, possibly from a list; it's the source's chosen name -/
  | nameCard (f : Filter) (among : List String := [])
  /-- choose a creature type or a color; it's the source's chosen type or color -/
  | chooseValue (c : AsEnters)
  /-- these objects note a card (707.14) -/
  | noteCard (card : Sel) (on : Sel)
  /-- create a copy of the card with the chosen name, or of the noted card, outside the game.  You may cast
  it (707.13, 707.14) -/
  | castOracleCopy (noted : Bool) (free : Bool)
  | exchangeControl (a b : Ref)
  /-- you and this player exchange life totals (701.12c) -/
  | exchangeLife (w : Who)
  /-- this player's life total and the power or toughness of this creature are exchanged (701.12g) -/
  | exchangeLifeWith (w : Who) (r : Ref) (s : Stat)
  | regenerate (s : Sel)
  | transform (s : Sel)
  /-- flip a flip card (710) -/
  | flip (s : Sel)
  | removeFromCombat (s : Sel)
  | phaseOut (s : Sel)
  /-- phase out until the source leaves the battlefield (610.4) -/
  | phaseOutUntilLeaves (s : Sel)
  /-- every phased-out permanent that matches phases in -/
  | phaseIn (f : Filter)
  /-- turn face down or face up (708.2, 708.7) -/
  | turnFaceDown (s : Sel)
  | turnFaceUp (s : Sel)
  | designate (s : Sel) (tag : String)
  | undesignate (s : Sel) (tag : String)
  /-- remove all marked damage (701.69) -/
  | heal (s : Sel)
  /-- these creatures attack each combat if able, and someone other than you if able (701.15) -/
  | goad (s : Sel)
  /-- these creatures attack this player this turn if able -/
  | mustAttack (s : Sel) (w : Who)
  /-- these creatures block this attacker this turn if able -/
  | mustBlock (s : Sel) (attacker : Ref)
  | playerDesignate (w : Who) (tag : String)
  /-- you control this player during their next turn (724) -/
  | controlNextTurn (w : Who)
  /-- skips the next occurrence of this step, or the whole combat phase for the first step of it -/
  | skipNext (w : Who) (s : Step)
  | skipTurn (w : Who)
  /-- venture into the dungeon, or into the dungeon with this name (701.49) -/
  | venture (into : Option String)
  | takeInitiative (w : Who)
  /- continuous and delayed effects -/
  | modify (s : Sel) (mods : List Mod) (d : Duration := .endOfTurn)
  /-- "creatures you control get …" applies to a set fixed on resolution (611.2c); this one instead
  creates a rule that applies to whatever matches at each moment -/
  | playerGets (w : Who) (q : PlayerQuality) (d : Duration)
  /-- for a while, this holds as though a permanent said it.  Changes to the characteristics of objects are for
  `modify`, which settles at once what it applies to -/
  | rule (s : Static) (d : Duration)
  /-- the next spell matching `f` that you cast is changed like this (611.2f) -/
  | nextSpell (f : Filter) (mods : List Mod) (d : Duration)
  /-- you may cast the next spell matching `f` without paying its mana cost -/
  | nextSpellFree (f : Filter) (d : Duration)
  /-- you choose a source of damage matching `f`: a permanent, a spell, something that an ability or an
  effect refers to, or a face-up object in the command zone (609.7a) -/
  | chooseSource (f : Filter)
  /-- a replacement or prevention effect protecting or following these objects -/
  | shield (s : Sel) (r : Replacement) (d : Duration)
  /-- a replacement or prevention effect not tied to particular objects -/
  | replace (r : Replacement) (d : Duration)
  /-- a delayed triggered ability (603.7); it triggers once unless it says "whenever" -/
  | delayed (t : Trigger) (b : Body) (once : Bool := true) (d : Duration := .forever)
  /-- "when you do": a reflexive triggered ability (603.12) -/
  | whenYouDo (b : Body)
  /-- `w` may pay a cost any number of times; if they do at all, `yes` once, with `Amount.thatMuch` saying
  how often (603.12a) -/
  | mayPayOften (w : Who) (cost : List Cost) (yes : Effect)
  /-- "Do this only once each turn" (603.2h) -/
  | onceEachTurn (e : Effect)
  /-- say that you do something the rules have a name for, with `what`, to `to` -/
  | deed (d : Deed) (what : Ref) (to : Option Ref)
  /-- note a number for an object (607.2e, 701.37c) -/
  | noteNumber (r : Ref) (n : Amount)
  | emblem (w : Who) (as : List Ability)
  | mayPlay (s : Sel) (p : Permission) (d : Duration)
  /-- … whatever matches `f` at the time -/
  | mayPlayAny (f : Filter) (p : Permission) (d : Duration)
  /-- cast up to `n` of these cards during resolution, without paying their mana costs unless `how`
  says otherwise -/
  | castFree (s : Sel) (n : Amount) (how : Permission := { cost := .free })
  /-- cast this "if able": there is no choice, except where rule 118.8c gives one -/
  | mustCast (r : Ref) (how : Permission := { cost := .free })
  /-- exile cards from the top of your library until you exile a nonland card with mana value less than
  (or, if `orEqual`, at most) `limit`; you may cast it free; if you don't, it may go to your hand; the
  rest go to the bottom at random (702.85, 701.57) -/
  | exileUntilCheaper (limit : Amount) (orEqual toHand : Bool)
  /-- copy a card; you may cast the copy without paying its mana cost (707.12) -/
  | castCopy (r : Ref)
  /-- copy each of these cards `n` times; the copies are in exile, become "it", and cease to exist unless
  they're cast at once (707.12) -/
  | copyCards (s : Sel) (n : Amount)
  /-- cast any number of these for free, as long as the mana values of the spells add up to `total` at most -/
  | castWithin (s : Sel) (total : Amount)
  | addMana (m : ManaSpec) (rider : ManaRider := {})
  /-- double the amount of each type of unspent mana you have, or of just this type (701.10f) -/
  | doubleMana (t : Option ManaType)
  /-- these players lose their unspent mana, and you add the mana lost this way (106.13) -/
  | drainMana (w : Who)
  /-- `w` chooses between `lo` and `hi` objects; they become "it" -/
  | chooseObjects (w : Who) (z : ZoneKind) (f : Filter) (lo hi : Amount)
  /-- … among these -/
  | pick (w : Who) (s : Sel) (lo hi : Amount)
  /-- `n` of these objects, chosen at random, become "it" -/
  | atRandom (s : Sel) (n : Amount)
  /-- each of these players chooses a permanent of each permanent type and sacrifices the rest -/
  | keepOneOfEachType (w : Who)
  /- the game itself -/
  | extraTurn (w : Who)
  /-- an extra turn during which this holds as well -/
  | extraTurnWith (w : Who) (rule : Static)
  /-- `r` would do this now: replacement effects can put something in front of it, and it counts as done
  afterward -/
  | wouldDo (d : Deed) (r : Ref) (e : Effect)
  | extraCombat (withMain : Bool)
  /-- additional steps after this one, or after this combat phase; "you get" means only on your turn
  (500.10a) -/
  | extraSteps (steps : List Step) (youGet : Bool)
  | endTheTurn
  /-- end the combat phase (725.2) -/
  | endCombat
  /-- each player votes for one of two things; what happens depends on which gets more votes, and a tie
  counts for the second (701.38) -/
  | vote (labelA : String) (a : Effect) (labelB : String) (b : Effect)
  /-- clash with an opponent; `won` happens if you win (701.30) -/
  | clash (won : Effect)
  /-- add or remove a time counter on any of your permanents and suspended cards (701.56) -/
  | timeTravel
  /-- the game is a draw (104.4c) -/
  | drawGame
  /-- flip a coin (705) -/
  | flipCoin (won lost : Effect)
  /-- flip `n` coins that nobody wins or loses; `Amount.thatMuch` is how many came up heads (705.2) -/
  | flipCoins (n : Amount)
  /-- roll a die with this many sides; the result is `Amount.thatMuch` in `e` (706) -/
  | rollDie (sides : Nat) (e : Effect)
  /-- roll `n` dice, ignoring the lowest `ignore`; `Amount.thatMuch` is their total (706.5, 706.6) -/
  | rollDice (n : Amount) (sides : Nat) (ignore : Nat) (e : Effect)
  /-- within `rollDie` or `rollDice`: "Roll again" (706.3c) -/
  | rollAgain
  /-- store the dice just rolled on an object (706.8a) -/
  | storeRolls (r : Ref)
  /-- reroll any number of the results stored on an object (706.8b) -/
  | rerollStored (r : Ref)
  | winGame (w : Who)
  | loseGame (w : Who)
  /-- some players win and others lose at the same moment; doing both means losing (104.3f) -/
  | winAndLose (winning losing : Who)
  /-- what rad counters do in the main phase (729.1) -/
  | radiation
  | becomeMonarch (w : Who)
  | setDay (night : Bool)

/-- How an effect puts something onto the battlefield. -/
structure EnterHow where
  /-- under the control of the effect's controller rather than the owner -/
  underYou : Bool := false
  tapped : Bool := false
  attacking : Bool := false
  /-- with its back face up -/
  back : Bool := false
  /-- attached to this, if it's an Aura (303.4i) -/
  attachedTo : Option Ref := none
  /-- blocking a creature its controller chooses, or this one (509.4) -/
  blocking : Option (Option Ref) := none
  /-- as a face-down 2/2 creature (701.40) -/
  faceDown : Bool := false
  /-- designations it has from the start -/
  marks : List String := []
  counters : List (CounterKind × Amount) := []
  /-- "It's a Demon in addition to its other types": changes that last as long as it remains -/
  mods : List Mod := []

/-- A part of a copy effect that comes with the copying: more exceptions, counters it enters with, or a
triggered ability linked to it (707.9e–g). -/
structure CopyExtra where
  /-- what the copy has to be for this to apply -/
  onlyIf : Filter := .any
  mods : List Mod := []
  counters : List (CounterKind × Amount) := []
  /-- it also enters with as many counters of each kind as the original has -/
  sameCounters : Bool := false
  /-- "when you do, …" -/
  trigger : Option Body := none

/-- One mode, or the whole text of a nonmodal spell or ability. -/
structure Mode where
  targets : List TargetSpec := []
  effect : Effect
  /-- additional cost of choosing this mode (spree, tiered) -/
  cost : List Cost := []
  /-- the mode can be chosen only if this holds -/
  cond : Cond := .always
  /-- how many pawprint symbols are in front of it (700.2i, 107.18) -/
  pawprints : Nat := 0

/-- The instructions of a spell or ability, possibly modal (700.2). -/
structure Body where
  modes : List Mode
  lo : Amount := 1
  hi : Amount := 1
  mayRepeat : Bool := false
  /-- "choose one that hasn't been chosen" -/
  unchosenOnly : Bool := false
  /-- "… this turn" -/
  unchosenThisTurn : Bool := false
  modal : Bool := false
  /-- "choose up to n pawprints worth of modes" (700.2i) -/
  pawprints : Option Nat := none
  /-- somebody else chooses the modes: "an opponent chooses one" (700.2e) -/
  chooser : Option Who := none
  /-- the modes are only the two texts of a spell with overload, cleave or awaken, not a choice -/
  altText : Bool := false

/-- Changes made by continuous effects; each belongs to one layer (613.1). -/
inductive Mod where
  /-- layer 2 -/
  | control (w : Who)
  /-- layer 3 -/
  | name (s : String)
  /-- has no mana cost, as an exception to copying -/
  | noManaCost
  /-- some words of its text are replaced by others (612.2) -/
  | reword (r : Reword)
  /-- its rules text is replaced by this (612.5) -/
  | rulesText (as : List Ability)
  /-- has the full text of an object (612.6) -/
  | fullText (s : Sel)
  /-- has the names of all cards that match (612.7) -/
  | allNames (f : Filter)
  /- layer 4 -/
  | addTypes (ts : List CardType)
  | setTypes (ts : List CardType)
  | removeTypes (ts : List CardType)
  | addSupertypes (ts : List Supertype)
  | removeSupertypes (ts : List Supertype)
  | addSubtypes (ts : List Subtype)
  | setSubtypes (ts : List Subtype)
  | allCreatureTypes
  | addChosenType
  | loseCreatureTypes
  /-- sets the land type and removes old abilities (305.7) -/
  | setLandType (t : LandType)
  /- layer 5 -/
  | setColors (cs : List Color)
  /-- "is the chosen color" -/
  | isChosenColor
  | addColors (cs : List Color)
  /- layer 6 -/
  | addAbility (a : Ability)
  /-- can't have this ability: loses it, and nothing can add it (113.11) -/
  | cantHave (k : KeywordKind)
  /-- has every activated ability of these objects -/
  | activatedAbilitiesOf (s : Sel)
  | loseAllAbilities
  | loseKeyword (k : KeywordKind)
  /-- gains flashback with cost equal to its mana cost -/
  | flashbackForManaCost
  /-- … or beam me up with that cost, for which the source of this effect can't be returned -/
  | beamUpForManaCost
  /- layer 7 -/
  | setPT (p t : Option Amount)
  /-- in an exception to a copy effect: this isn't copied, and the original value stays (707.9c) -/
  | keep (part : CopyPart)
  | modPT (p t : Amount)
  | switchPT
  /-- a statement about the object, applied after its characteristics are known (613.11) -/
  | quality (q : Quality)

/-- Replacement and prevention effects (614, 615). -/
inductive Replacement where
  | entersTapped (f : Filter)
  /-- "as this enters, you may pay 2 life (or behold something); if you don't, it enters tapped" -/
  | entersTappedUnless (cs : List Cost)
  /-- something matching `f` that would enter tapped enters untapped -/
  | entersUntapped (f : Filter)
  | entersWithCounters (f : Filter) (k : CounterKind) (n : Amount)
  /-- you may have it enter with counters; if you don't, it gets `otherwise` -/
  | mayEnterWithCounters (k : CounterKind) (n : Amount) (otherwise : List Mod)
  | asEnters (c : AsEnters)
  /-- the same choice as this transforms (701.27i) or is turned face up (614.1e, 708.11) -/
  | asTransforms (c : AsEnters)
  | asTurnedFaceUp (c : AsEnters)
  /-- "as this enters, it becomes your choice of …": the choice is part of its copiable values (208.2b) -/
  | asEntersBecomes (options : List (List Mod))
  /-- objects matching `f` enter with their back face up (616.1d) -/
  | entersBackUp (f : Filter)
  /-- enters with a designation, such as "prepared" -/
  | entersDesignated (tag : String)
  | entersAsCopy (f : Filter) (mods : List Mod) (extra : List CopyExtra)
  /-- as it enters, sacrifice any number of these; `n` +1/+1 counters for each (702.82) -/
  | devour (f : Filter) (n : Nat)
  /-- as it enters, reveal any number of cards that share a creature type; `n` +1/+1 counters for each
  (702.38) -/
  | amplify (n : Nat)
  /-- as it enters, exile any number of these cards from its controller's graveyard -/
  | entersExiling (f : Filter)
  /-- as it enters, exile that many cards from the top of its controller's library -/
  | entersExilingTop (n : Amount)
  /-- it enters attacking: a certain player, or anyone its controller chooses -/
  | entersAttacking (f : Filter) (whom : Option Who)
  /-- as it enters, an opponent may have it enter with `n` more +1/+1 counters (702.104) -/
  | tribute (n : Nat)
  /-- something matching `f` that would go to `dest` (from `source`, or from anywhere) goes to
  `insteadTo` -/
  | goesElsewhere (f : Filter) (source : Option ZoneKind) (dest : ZoneKind) (insteadTo : ZoneKind)
      (pos : LibraryPos)
  | damage (src : Filter) (obj : Option Filter) (player : Option Who) (combat : Option Bool)
      (c : DamageChange)
  | gainLife (w : Who) (c : Change)
  /-- a permanent matching `f` that `w` taps for mana makes more (106.6a, 106.12b) -/
  | mana (w : Who) (f : Filter) (c : Change)
  | createTokens (w : Who) (c : Change)
  /-- you may create that many tokens that are copies of this instead -/
  | tokensAreCopies (r : Ref)
  /-- instead of tokens matching `f` that you would create, you create that many of these -/
  | tokensAre (f : Filter) (t : Face)
  /-- as this spell resolves, it's exiled with a counter instead of going to its owner's graveyard -/
  | exiledAsItResolves (k : CounterKind)
  | putCounters (f : Filter) (k : Option CounterKind) (c : Change) (by_ : Who := .each)
  /-- draw a different number of cards instead -/
  | draw (w : Who) (c : Change)
  /-- instead of drawing, mill `n` and return this card from the graveyard to hand (702.52) -/
  | dredge (n : Nat)
  /-- every time this would be destroyed, regenerate it instead (701.19b) -/
  | regenerate
  /-- if the attached permanent would be destroyed, destroy this Aura instead (702.89) -/
  | umbra
  /-- something matching `f` that would be destroyed isn't; `e` happens instead, with it as `Ref.event` -/
  | notDestroyed (f : Filter) (e : Effect)
  /-- if something matching `f` would do this, `e` happens first; see `Effect.wouldDo` -/
  | first (d : Deed) (f : Filter) (e : Effect)
  /-- if an opponent's spell or ability makes you discard this, put it onto the battlefield -/
  | discardedByOpponent
  /-- `r`, with something else that happens immediately afterward: "prevent that damage and draw that many
  cards", or a delayed triggered ability (603.7f, 615.5).  `Amount.eventAmount` is the amount prevented -/
  | andThen (r : Replacement) (e : Effect)

/-- What a static ability says (604). -/
inductive Static where
  /-- permanents matching `f` -/
  | modify (f : Filter) (mods : List Mod)
  | modifySelf (mods : List Mod)
  /-- the enchanted or equipped object -/
  | modifyAttached (mods : List Mod)
  /-- objects in another zone, e.g. spells you control -/
  | modifyIn (z : ZoneKind) (f : Filter) (mods : List Mod)
  /-- a characteristic-defining ability (604.3) -/
  | defines (mods : List Mod)
  | player (w : Who) (q : PlayerQuality)
  /-- spells matching `f` cast by `w` cost more or less -/
  | spellCost (w : Who) (f : Filter) (c : CostChange)
  | selfCost (c : CostChange)
  /-- abilities that these players activate cost more or less, if their source matches `f` and the ability on the
  stack matches `about`; perhaps only those that a certain keyword stands for -/
  | abilityCost (w : Who) (f : Filter) (keyword : Option KeywordKind) (c : CostChange) (about : Filter := .any)
  /-- these players may pay `cs` instead of the cost of abilities that this keyword stands for -/
  | otherAbilityCost (w : Who) (keyword : KeywordKind) (cs : List Cost)
  | additionalCost (cs : List Cost)
  /-- "X can't be greater than …" -/
  | xAtMost (n : Amount)
  /-- an optional additional cost, remembered under a tag; may be payable many times -/
  | optionalCost (tag : String) (cs : List Cost) (many : Bool)
  | permission (p : Permission)
  | replacement (r : Replacement)
  | cantActivate (f : Filter) (exceptMana : Bool)
  /-- for each mode chosen beyond the first, pay these as well (702.120) -/
  | perExtraMode (cs : List Cost)
  /-- an optional cost to have this creature attack; `whenYouDo` is the linked trigger (508.1g) -/
  | mayAsAttacks (tag : String) (cost : List Cost) (whenYouDo : Body)
  /-- a special action: exile this card from your hand by paying a cost; it gets the counters, and
  while it's exiled its owner may cast it as `later` says (702.62, 702.143, 702.170) -/
  | setAside (name : String) (cost : List Cost) (when : SetAsideTiming)
      (counters : List (CounterKind × Nat)) (later : Option Permission)
  /-- creatures matching `f` can't attack (you, if `onlyYou`) unless their controller pays this for each
  of them (508.1h) -/
  | attackCost (f : Filter) (onlyYou : Bool) (cs : List Cost)
  /-- creatures matching `f` can't attack you -/
  | cantAttackYou (f : Filter)
  /-- … and the same for blocking (509.1d) -/
  | blockCost (f : Filter) (cs : List Cost)
  /-- if `cause`, or anything at all, causes a triggered ability of an object matching `f` to trigger, it
  triggers an additional time (603.2d) -/
  | extraTrigger (cause : Option Trigger) (f : Filter)
  /-- a permanent matching `f` that enters doesn't cause abilities to trigger -/
  | quietArrival (f : Filter)
  /-- power-up abilities of permanents matching `f` can be activated one more time -/
  | morePowerUps (f : Filter)
  /-- nobody can activate abilities that this keyword stands for -/
  | cantActivateKeyword (k : KeywordKind)
  /-- damage from these sources can't be prevented (615.12) -/
  | cantPrevent (f : Filter)
  /-- loyalty abilities of permanents matching `f` cost you this many more loyalty counters (606.5) -/
  | loyaltyCost (f : Filter) (n : Int)
  /-- if you would begin a turn, you may skip it instead; then `e` is the first thing to happen in the next
  turn (614.10b) -/
  | maySkipTurn (e : Effect)
  /-- do this with the exiled cards as you cascade (702.85b) -/
  | asYouCascade (e : Effect)
  /-- you may use this special action (`"plotted"`, `"foretold"`) on cards in another zone (702.170f) -/
  | asideFrom (name : String) (z : ZoneKind) (f : Filter)
  /-- a statement about players that each of them can ignore for a turn by paying a cost (116.2d) -/
  | ignorable (cost : List Cost) (w : Who) (q : PlayerQuality)
  /-- "you may discard this any time you could cast an instant" (116.2e) -/
  | discardAnyTime
  /-- spells matching `f` that these players cast are changed like this as they're cast (610.5) -/
  | asCast (w : Who) (f : Filter) (mods : List Mod)
  /-- "any time you could mulligan", you may do this with this card in your hand (103.5b) -/
  | whenMulligan (e : Effect)
  /-- you may reveal this from your opening hand; if you do, `e` (103.6b) -/
  | revealOpening (e : Effect)
  /-- "before you shuffle your deck to start the game": the player may do this with a card in their library
  (607.2n) -/
  | beforeShuffle (e : Effect)
  /-- "choose … before the game begins"; the choice stays with the card for the whole game (607.2p) -/
  | beforeGame (c : AsEnters)
  /-- companion, with the condition on your starting deck (702.139a) -/
  | companion (c : DeckCond)
  /-- objects matching `f` can't enter the battlefield from these zones (614.17d) -/
  | cantEnter (f : Filter) (froms : List ZoneKind)
  /-- permanents matching `f` can't phase in -/
  | cantPhaseIn (f : Filter)
  /-- "enchanted creature is a copy of the chosen creature" (707.2c) -/
  | hostIsCopy
  /-- "cast this spell only …": a condition for casting it at all -/
  | castOnly
  /-- you may begin the game with this on the battlefield (103.6a) -/
  | beginOnBattlefield
  /-- a deck can have any number of this card -/
  | anyNumberInDeck
  /-- partner, and its variants (702.124); see `Card.canPartner` -/
  | partner (p : Partner)

structure Activated where
  cost : List Cost
  body : Body
  zone : ZoneKind := .battlefield
  sorcerySpeed : Bool := false
  /-- "activate only n times each turn" -/
  perTurn : Option Nat := none
  /-- "activate only once" -/
  once : Bool := false
  cond : Cond := .always
  /-- "only during your turn" -/
  yourTurnOnly : Bool := false
  /-- costs less by the permanent's mana cost if it entered this turn (702.193) -/
  cheaperIfNew : Bool := false
  /-- what activating it is called: boasting, exhausting -/
  deed : Option Deed := none

structure Triggered where
  event : Trigger
  /-- a restriction on the event itself, checked only when it happens -/
  whenever : Cond := .always
  /-- an intervening "if" clause, checked again on resolution (603.4) -/
  cond : Cond := .always
  body : Body
  /-- the zones this ability functions in (113.6) -/
  zones : List ZoneKind := [.battlefield]
  /-- "this ability triggers only n times each turn" -/
  perTurn : Option Nat := none

/-- The four categories of abilities, plus keywords (113.3). -/
inductive Ability where
  | keyword (k : Keyword)
  | spell (b : Body)
  | activated (a : Activated)
  | triggered (t : Triggered)
  | static (s : Static) (cond : Cond := .always) (zones : List ZoneKind := [.battlefield])

/-- The characteristics printed on one face of a card, or given to a token by the effect that creates
it (109.3, 111.3). -/
structure Face where
  name : String := ""
  /-- names that are interchangeable with that one (201.3) -/
  alsoNamed : List String := []
  /-- `none` is the absence of a mana cost, an unpayable cost (118.6) -/
  manaCost : Option ManaCost := none
  colorIndicator : List Color := []
  /-- colors that replace all others, for "a copy, except it's white" (707.9b) -/
  colorsAre : Option (List Color) := none
  line : TypeLine := {}
  abilities : List Ability := []
  power : Option Int := none
  toughness : Option Int := none
  loyalty : Option Nat := none
  defense : Option Nat := none
  /-- the prepare spell in its inset frame, which is copied along with everything else (723.2a, 723.2b) -/
  prepare : Option Face := none

end

deriving instance Inhabited for
  Effect, EnterHow, CopyExtra, Mode, Body, Mod, Replacement, Static, Activated, Triggered, Ability, Face

attribute [cr "608.2c" "609.1" "610.1"] Effect
attribute [cr "700.2" "700.2h"] Mode Body
attribute [cr "613.1"] Mod
attribute [cr "614.1" "615.1"] Replacement
attribute [cr "604.1" "604.2" "113.3d"] Static
attribute [cr "602.1" "602.1b" "113.3b"] Activated
attribute [cr "603.1" "603.4" "113.3c"] Triggered
attribute [cr "113.3" "113.3a"] Ability
attribute [cr "109.3" "111.3" "200.1"] Face

/-- How the two faces or halves of a card are used. -/
@[cr "709.1" "712.1" "712.2" "716.1" "721.1" "710.1"]
inductive Layout where
  | normal
  /-- a nonmodal double-faced card -/
  | transforming
  | modalDoubleFaced
  | split
  | adventure
  | omen
  | flip
  /-- the "back" is the card cast for its prototype cost: a smaller version of itself (719) -/
  | prototype
  /-- a split card that becomes a permanent whose halves are unlocked separately (709.5) -/
  | room
  /-- the back face is the permanent that this card and its counterpart meld into (713) -/
  | meld
  /-- the "back" is the prepare spell (723) -/
  | preparation
  deriving DecidableEq, Repr, Inhabited

/-- A Magic card (108). -/
@[cr "108.1" "108.2" "200.1"]
structure Card where
  front : Face
  back : Option Face := none
  layout : Layout := .normal
  deriving Inhabited

def Card.name (c : Card) : String := c.front.name

private def TypeLine.union (a b : TypeLine) : TypeLine :=
  { supertypes := (a.supertypes ++ b.supertypes).eraseDups, types := (a.types ++ b.types).eraseDups
    subtypes := (a.subtypes ++ b.subtypes).eraseDups }

/-- The characteristics of both halves of a split card together. -/
@[cr "709.4" "709.4a" "709.4b" "709.4c" "709.4d" "702.102b" "202.3d"]
def Face.combine (a b : Face) : Face :=
  { name := s!"{a.name} // {b.name}", line := a.line.union b.line
    manaCost := match a.manaCost, b.manaCost with
      | some m, some n => some (m ++ n)
      | m, n => m.orElse fun _ => n
    colorIndicator := (a.colorIndicator ++ b.colorIndicator).eraseDups
    abilities := a.abilities ++ b.abilities }

/-- A Room on the battlefield has only the name, mana cost and abilities of its unlocked halves.  The
abilities of a locked left half keep their places, so that those of the right half stay the same. -/
@[cr "709.5" "709.5a"]
def Face.room (a b : Face) (left right : Bool) : Face :=
  let locked := a.abilities.map fun _ => Ability.static (.modifySelf [])
  match left, right with
  | true, true => { a.combine b with line := a.line }
  | true, false => a
  | false, true => { b with line := a.line, abilities := locked ++ b.abilities }
  | false, false => { line := a.line }

/-! ## Shorthand used by card definitions -/

namespace Effect

/-- Carry out several instructions in order. -/
def all : List Effect → Effect
  | [] => .skip
  | [e] => e
  | e :: es => .seq e (all es)

def toBattlefield (s : Sel) (underYou : Bool := false) (tapped : Bool := false)
    (counters : List (CounterKind × Amount) := []) (mods : List Mod := []) : Effect :=
  .putOnto s { underYou, tapped, counters, mods }

/-- Create tokens that are copies of something, with exceptions (707.9). -/
def createCopy (w : Who) (n : Amount) (r : Ref) (exceptions : List Mod := [])
    (tapped attacking : Bool := false) : Effect :=
  .copyToken w n r exceptions tapped attacking

def may (e : Effect) (yes : Effect := .skip) (no : Effect := .skip) : Effect := .mayDo .you e yes no
def whenC (c : Cond) (e : Effect) : Effect := .ite c e .skip
def pump (s : Sel) (p t : Amount) (extra : List Mod := []) (d : Duration := .endOfTurn) : Effect :=
  .modify s (.modPT p t :: extra) d

end Effect

instance : HAndThen Effect Effect Effect := ⟨fun a b => .seq a (b ())⟩
instance : AndThen Effect := ⟨fun a b => .seq a (b ())⟩

/-- "Whenever [w] cycles or discards a card": cycling a card discards it, so this triggers once. -/
@[cr "702.29d"]
def Trigger.cyclesOrDiscards (w : Who) (f : Filter := .any) : Trigger := .discards w f

/-- Does an effect contain a primitive instruction satisfying `p`? -/
def Effect.has (p : Effect → Bool) : Effect → Bool
  | .seq a b | .ite _ a b | .choose _ _ a _ b => a.has p || b.has p
  | .mayDo _ a b c => a.has p || b.has p || c.has p
  | .mayPay _ _ a b => a.has p || b.has p
  | .eachPlayer _ a | .eachObject _ a | .times _ a | .as _ a | .clash a | .rollDie _ a
  | .rollDice _ _ _ a | .mayPayOften _ _ a | .choosePlayer _ a => a.has p
  | .onceEachTurn a => p (.onceEachTurn a) || a.has p
  | .stoppable _ _ a | .controlDuring _ a | .dilemma a => a.has p
  | .flipCoin a b | .vote _ a _ b => a.has p || b.has p
  | .wouldDo _ _ a => a.has p
  | e => p e

/-- The body of a nonmodal ability. -/
def Body.of (e : Effect) (targets : List TargetSpec := []) : Body := { modes := [{ targets, effect := e }] }

def Body.chooseOne (ms : List Mode) : Body := { modes := ms, modal := true }

end MTG
