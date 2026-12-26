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
  deriving DecidableEq, Repr, Inhabited

/-- What the game remembers about each player's current turn, for effects that look back (608.2i). -/
@[cr "608.2i"]
inductive TurnStat where
  | lifeGained | lifeGainEvents | lifeLost | cardsDrawn | spellsCast | instantsAndSorceriesCast
  | landsPlayed | attackers | descended | damageTaken | dilemmas | crimes | manaOnSpells
  deriving DecidableEq, Repr, Inhabited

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
  /-- "the exiled card", "cards exiled with this": rule 607 -/
  | linked
  /-- objects used to pay the cost: "the sacrificed creature" -/
  | paid
  /-- the creature this one is paired with (702.95) -/
  | partner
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
  deriving DecidableEq, Repr, Inhabited

/-! ## Amounts, conditions, filters and selections -/

mutual

/-- Number-valued expressions, evaluated when an effect is applied (608.2h). -/
inductive Amount where
  | lit (n : Int)
  /-- the value of X (107.3) -/
  | x
  /-- "that much", "this way": the number produced by the previous instruction -/
  | thatMuch
  /-- excess damage dealt by the previous instruction (120.10) -/
  | excess
  /-- the amount in the trigger event -/
  | eventAmount
  | count (s : Sel)
  | countPlayers (w : Who)
  /-- number of different mana values among the selection -/
  | differentManaValues (s : Sel)
  | differentNames (s : Sel)
  | greatest (stat : Stat) (s : Sel)
  | least (stat : Stat) (s : Sel)
  | total (stat : Stat) (s : Sel)
  | stat (stat : Stat) (r : Ref)
  | counters (k : CounterKind) (r : Ref)
  | playerCounters (k : CounterKind) (w : Who)
  | colorsOf (r : Ref)
  | manaSpent
  /-- how many instant and sorcery spells its caster had cast before this spell that turn -/
  | spellsBefore (r : Ref)
  | colorsSpent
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
  | add (a b : Amount)
  | sub (a b : Amount)
  | mul (a b : Amount)
  | half (roundUp : Bool) (a : Amount)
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
  | youAttackedThisTurn
  | creatureDiedThisTurn
  /-- a named designation held by the source ("monstrous", "renowned", …) -/
  | designated (tag : String)
  | playerHas (w : Who) (tag : String)
  | day | night
  /-- the target in slot `i` was still legal on resolution -/
  | targetLegal (i : Nat)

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
  | sharesColorWith (r : Ref)
  | sharesTypeWith (r : Ref)
  /-- of the type / color / name chosen for the source as it entered -/
  | chosenType
  | chosenColor
  | chosenName
  | spell
  | ability
  /-- a spell or ability that targets something matching `f` (115.9b) -/
  | targeting (f : Filter)
  /-- a spell or ability with exactly this many targets (115.9a) -/
  | withTargets (n : Nat)
  /-- entered the zone it's in this turn -/
  | arrivedThisTurn
  /-- "dealt damage by [r] this turn" -/
  | damagedThisTurnBy (r : Ref)
  /-- "whose controller was dealt combat damage by [r] this turn" -/
  | controllerCombatDamagedBy (r : Ref)
  | exiledWith (r : Ref)
  /-- dealt combat damage to a player this turn -/
  | hitPlayerThisTurn
  | commander
  | designated (tag : String)
  | historic
  | enchanted
  | equipped
  | wasCastBy (w : Who)

/-- Sets of objects. -/
inductive Sel where
  | ref (r : Ref)
  | all (z : ZoneKind) (f : Filter)
  | union (a b : Sel)
  /-- the top `n` cards of a library -/
  | top (w : Who) (n : Amount)
  /-- those of `s` that match `f`: "each creature card milled this way" -/
  | only (s : Sel) (f : Filter)

end

deriving instance Repr, BEq, Inhabited for Amount, Cond, Filter, Sel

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
  | removeCountersAmong (n : Nat) (f : Filter)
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
  /-- this won't untap during your next untap step (701.43) -/
  | exertSelf
  /-- reveal a matching card from your hand or choose a matching permanent you control (701.4) -/
  | behold (f : Filter)
  /-- choose up to one untapped creature matching `f`; tap it, and the spell costs {1} less for each
  point of its power (702.180) -/
  | tapToReduce (f : Filter)
  /-- a cost paid `n` times (702.24) -/
  | repeated (n : Amount) (c : Cost)
  /-- `a` or `b`, chosen as the cost is announced -/
  | either (a b : Cost)
  | both (a b : Cost)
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
  /-- "divided as you choose among" -/
  divide : Option Amount := none
  /-- "other targets": different from everything chosen for earlier instances of "target" -/
  distinct : Bool := false
  deriving Repr, BEq, Inhabited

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
  | attacks (f : Filter)
  /-- a player attacks with at least `n` creatures matching `f` -/
  | playerAttacks (w : Who) (f : Filter) (n : Nat)
  | attacksAlone (f : Filter)
  | blocks (f : Filter)
  | becomesBlocked (f : Filter)
  /-- once for each blocker matching `g` -/
  | becomesBlockedBy (f g : Filter)
  | attacksUnblocked (f : Filter)
  /-- a source matching `src` deals damage to an object matching `obj` or a player among `player`;
  `combat` restricts to combat or noncombat damage -/
  | dealsDamage (src : Filter) (obj : Option Filter) (player : Option Who) (combat : Option Bool)
  | casts (w : Who) (f : Filter)
  /-- becomes the target of a spell or ability controlled by one of `w` -/
  | becomesTarget (f : Filter) (w : Who)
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
  | turnedFaceUp (f : Filter)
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
  | either (a b : Trigger)
  deriving Repr, BEq, Inhabited

/-! ## Statements that aren't abilities -/

/-- Qualities of an object stated by an effect (113.12). -/
@[cr "113.12" "508.1c" "508.1d" "509.1b" "509.1c"]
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
  | cantActivate
  | cantBeRegenerated
  | goadedBy (p : PlayerId)
  | blocksAdditional (n : Nat)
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
  | cantDraw
  | lookAtTop
  | anyManaFor (f : Filter)
  /-- skips this step; skipping the beginning of combat step skips the whole combat phase -/
  | skips (s : Step)
  deriving Repr, BEq, Inhabited

@[cr "601.2f" "118.7"]
inductive CostChange where
  | less (n : Amount)
  | more (n : Amount)
  deriving Repr, BEq, Inhabited

/-- What must be paid to use a permission to play a card. -/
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
  deriving Repr, BEq, Inhabited

@[cr "611.2a" "611.2b" "500.5" "514.2"]
inductive Duration where
  | endOfTurn
  | endOfCombat
  | untilYourNextTurn
  | endOfYourNextTurn
  | whileSourceRemains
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
  /-- "prevent n of that damage" -/
  | reduce (n : Nat)
  | change (c : Change)
  deriving DecidableEq, Repr, Inhabited

@[cr "614.12a" "614.1c"]
inductive AsEnters where
  | creatureType | color | cardName | opponent
  /-- look at an opponent's hand, then choose a card name -/
  | cardNameAfterLooking
  deriving DecidableEq, Repr, Inhabited

/-- What mana an effect adds. -/
@[cr "106.3" "106.5"]
inductive ManaSpec where
  | exactly (ms : List ManaType)
  /-- one mana, chosen among these types -/
  | oneOf (ms : List ManaType)
  /-- `n` mana of any one color -/
  | anyOneColor (n : Amount)
  | many (n : Amount) (m : ManaType)
  | chosenColor
  deriving Repr, BEq, Inhabited

/-- Restrictions and extra effects attached to mana (106.6). -/
@[cr "106.6"]
structure ManaRider where
  /-- may be spent only to cast spells matching this -/
  onlyCast : Option Filter := none
  /-- … or to activate abilities of sources matching this -/
  orActivate : Option Filter := none
  /-- a spell matching the filter that this mana is spent on gains haste until end of turn -/
  givesHaste : Option Filter := none
  /-- a spell matching the filter that this mana is spent on is copied -/
  copies : Option Filter := none
  /-- stays in the pool until end of turn -/
  untilEndOfTurn : Bool := false
  /-- stays in the pool until end of combat -/
  untilEndOfCombat : Bool := false
  deriving Repr, BEq, Inhabited

inductive LibraryPos where
  | top | bottom
  | bottomRandom
  | shuffled
  /-- the owner chooses top or bottom -/
  | ownersChoice
  deriving DecidableEq, Repr, Inhabited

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

mutual

/-- Instructions carried out during resolution (608.2c). -/
inductive Effect where
  /- control -/
  | skip
  | seq (a b : Effect)
  | ite (c : Cond) (a b : Effect)
  /-- `w` may do `e`; if they do, `yes`, otherwise `no` (118.12, 608.2d) -/
  | mayDo (w : Who) (e yes no : Effect)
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
  /- life, damage and cards -/
  | damage (src : Ref) (objs : Option Sel) (players : Option Who) (n : Amount)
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
  | scry (n : Amount)
  | surveil (n : Amount)
  /-- look at the top `n`; put up to `m` matching cards into `dest`, the rest into `rest` -/
  | dig (n : Amount) (f : Filter) (m : Amount) (dest : ZoneKind := .hand)
      (rest : ZoneKind := .library) (pos : LibraryPos := .bottomRandom) (tapped : Bool := false)
  /-- look at the top `n`; you may put one back on top, the rest into your graveyard -/
  | digKeepTop (n : Nat)
  /-- reveal until a matching card; that card to `dest`, the rest to `rest` -/
  | revealUntil (w : Who) (f : Filter) (dest rest : ZoneKind) (tapped : Bool := false)
  /-- top five in two piles; an opponent chooses one for your hand, the other to the graveyard -/
  | piles (n : Nat)
  | search (w : Who) (f : Filter) (n : Amount) (dest : ZoneKind) (tapped : Bool := false)
  /-- search, then shuffle and put the card on top -/
  | searchToTop (f : Filter)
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
  | toHand (s : Sel)
  | toLibrary (s : Sel) (pos : LibraryPos)
  | toGraveyard (s : Sel)
  /-- see `Effect.toBattlefield` -/
  | putOnto (s : Sel) (how : EnterHow)
  | counterSpell (s : Sel)
  | create (w : Who) (n : Amount) (t : Face) (tapped : Bool := false) (attacking : Bool := false)
  /-- create double-faced tokens that enter with +1/+1 counters (111.10i) -/
  | createDoubleFaced (w : Who) (n : Amount) (front back : Face) (counters : Amount)
  /-- see `Effect.createCopy` -/
  | copyToken (w : Who) (n : Amount) (r : Ref) (exceptions : List Mod) (tapped attacking : Bool)
  | copySpell (r : Ref) (n : Amount)
  | changeTarget (r : Ref)
  /- counters and status -/
  | putCounters (s : Sel) (k : CounterKind) (n : Amount)
  | removeCounters (s : Sel) (k : CounterKind) (n : Amount)
  | doubleCounters (s : Sel) (k : Option CounterKind)
  /-- counters distributed as chosen when target slot `i` was chosen -/
  | distributeCounters (slot : Nat) (k : CounterKind)
  | playerCounters (w : Who) (k : CounterKind) (n : Amount)
  | proliferate
  | tap (s : Sel)
  | untap (s : Sel)
  | attach (what : Ref) (to : Ref)
  /-- pair two creatures you control (702.95) -/
  | pair (a b : Ref)
  | unattach (s : Sel)
  /-- exile `a` and the first of `b`, which you own and control, then put them onto the battlefield as
  one permanent: the back face of `a` (701.42) -/
  | meld (a : Ref) (b : Sel)
  /-- unlock a door of each of these Rooms (709.5f) -/
  | unlockDoor (s : Sel)
  | exchangeControl (a b : Ref)
  /-- you and this player exchange life totals (701.12c) -/
  | exchangeLife (w : Who)
  | regenerate (s : Sel)
  | transform (s : Sel)
  /-- flip a flip card (710) -/
  | flip (s : Sel)
  | removeFromCombat (s : Sel)
  | phaseOut (s : Sel)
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
  /-- a replacement or prevention effect protecting or following these objects -/
  | shield (s : Sel) (r : Replacement) (d : Duration)
  /-- a replacement or prevention effect not tied to particular objects -/
  | replace (r : Replacement) (d : Duration)
  /-- a delayed triggered ability (603.7); it triggers once unless it says "whenever" -/
  | delayed (t : Trigger) (b : Body) (once : Bool := true) (d : Duration := .forever)
  /-- "when you do": a reflexive triggered ability (603.12) -/
  | whenYouDo (b : Body)
  | emblem (w : Who) (as : List Ability)
  | mayPlay (s : Sel) (p : Permission) (d : Duration)
  /-- cast up to `n` of these cards during resolution, without paying their mana costs unless `how`
  says otherwise -/
  | castFree (s : Sel) (n : Amount) (how : Permission := { cost := .free })
  /-- exile cards from the top of your library until you exile a nonland card with mana value less than
  (or, if `orEqual`, at most) `limit`; you may cast it free; if you don't, it may go to your hand; the
  rest go to the bottom at random (702.85, 701.57) -/
  | exileUntilCheaper (limit : Amount) (orEqual toHand : Bool)
  /-- copy a card; you may cast the copy without paying its mana cost (707.12) -/
  | castCopy (r : Ref)
  | addMana (m : ManaSpec) (rider : ManaRider := {})
  /-- `w` chooses between `lo` and `hi` objects; they become "it" -/
  | chooseObjects (w : Who) (z : ZoneKind) (f : Filter) (lo hi : Amount)
  /-- each of these players chooses a permanent of each permanent type and sacrifices the rest -/
  | keepOneOfEachType (w : Who)
  /- the game itself -/
  | extraTurn (w : Who)
  | extraCombat (withMain : Bool)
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
  /-- roll a die with this many sides; the result is `Amount.thatMuch` in `e` (706) -/
  | rollDie (sides : Nat) (e : Effect)
  | winGame (w : Who)
  | loseGame (w : Who)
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
  /-- as a face-down 2/2 creature (701.40) -/
  faceDown : Bool := false
  /-- designations it has from the start -/
  marks : List String := []
  counters : List (CounterKind × Amount) := []
  /-- "It's a Demon in addition to its other types": changes that last as long as it remains -/
  mods : List Mod := []

/-- One mode, or the whole text of a nonmodal spell or ability. -/
structure Mode where
  targets : List TargetSpec := []
  effect : Effect
  /-- additional cost of choosing this mode (spree, tiered) -/
  cost : List Cost := []
  /-- the mode can be chosen only if this holds -/
  cond : Cond := .always

/-- The instructions of a spell or ability, possibly modal (700.2). -/
structure Body where
  modes : List Mode
  lo : Amount := 1
  hi : Amount := 1
  mayRepeat : Bool := false
  /-- "choose one that hasn't been chosen" -/
  unchosenOnly : Bool := false
  modal : Bool := false

/-- Changes made by continuous effects; each belongs to one layer (613.1). -/
inductive Mod where
  /-- layer 2 -/
  | control (w : Who)
  /-- layer 3 -/
  | name (s : String)
  /-- has no mana cost, as an exception to copying -/
  | noManaCost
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
  /-- sets the land type and removes old abilities (305.7) -/
  | setLandType (t : LandType)
  /- layer 5 -/
  | setColors (cs : List Color)
  | addColors (cs : List Color)
  /- layer 6 -/
  | addAbility (a : Ability)
  | loseAllAbilities
  | loseKeyword (k : KeywordKind)
  /-- gains flashback with cost equal to its mana cost -/
  | flashbackForManaCost
  /- layer 7 -/
  | setPT (p t : Option Amount)
  | modPT (p t : Amount)
  | switchPT
  /-- a statement about the object, applied after its characteristics are known (613.11) -/
  | quality (q : Quality)

/-- Replacement and prevention effects (614, 615). -/
inductive Replacement where
  | entersTapped (f : Filter)
  | entersWithCounters (f : Filter) (k : CounterKind) (n : Amount)
  /-- you may have it enter with counters; if you don't, it gets `otherwise` -/
  | mayEnterWithCounters (k : CounterKind) (n : Amount) (otherwise : List Mod)
  | asEnters (c : AsEnters)
  /-- enters with a designation, such as "prepared" -/
  | entersDesignated (tag : String)
  | entersAsCopy (f : Filter) (mods : List Mod)
  /-- as it enters, sacrifice any number of these; `n` +1/+1 counters for each (702.82) -/
  | devour (f : Filter) (n : Nat)
  /-- as it enters, reveal any number of cards that share a creature type; `n` +1/+1 counters for each
  (702.38) -/
  | amplify (n : Nat)
  /-- as it enters, an opponent may have it enter with `n` more +1/+1 counters (702.104) -/
  | tribute (n : Nat)
  /-- something matching `f` that would go to `dest` (from `source`, or from anywhere) goes to
  `insteadTo` -/
  | goesElsewhere (f : Filter) (source : Option ZoneKind) (dest : ZoneKind) (insteadTo : ZoneKind)
      (pos : LibraryPos)
  | damage (src : Filter) (obj : Option Filter) (player : Option Who) (combat : Option Bool)
      (c : DamageChange)
  | gainLife (w : Who) (c : Change)
  | createTokens (w : Who) (c : Change)
  | putCounters (f : Filter) (k : Option CounterKind) (c : Change)
  /-- draw a different number of cards instead -/
  | draw (w : Who) (c : Change)
  /-- instead of drawing, mill `n` and return this card from the graveyard to hand (702.52) -/
  | dredge (n : Nat)
  /-- the next time this would be destroyed, regenerate it instead (701.19) -/
  | regenerate
  /-- if the attached permanent would be destroyed, destroy this Aura instead (702.89) -/
  | umbra
  /-- if an opponent's spell or ability makes you discard this, put it onto the battlefield -/
  | discardedByOpponent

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
  | additionalCost (cs : List Cost)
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
  /-- … and the same for blocking (509.1d) -/
  | blockCost (f : Filter) (cs : List Cost)
  /-- if `cause` causes a triggered ability of a permanent you control matching `f` to trigger, it
  triggers an additional time (603.2d) -/
  | extraTrigger (cause : Trigger) (f : Filter)
  /-- damage from these sources can't be prevented (615.12) -/
  | cantPrevent (f : Filter)
  /-- you may begin the game with this on the battlefield (103.6a) -/
  | beginOnBattlefield
  /-- a deck can have any number of this card -/
  | anyNumberInDeck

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

end

deriving instance Inhabited for
  Effect, EnterHow, Mode, Body, Mod, Replacement, Static, Activated, Triggered, Ability, Face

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

/-- The body of a nonmodal ability. -/
def Body.of (e : Effect) (targets : List TargetSpec := []) : Body := { modes := [{ targets, effect := e }] }

def Body.chooseOne (ms : List Mode) : Body := { modes := ms, modal := true }

end MTG
