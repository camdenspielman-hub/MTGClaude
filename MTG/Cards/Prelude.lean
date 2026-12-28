import MTG.Actions

/-!
# Shorthand for writing cards

Everything here is an abbreviation for terms of the card language in `MTG.Syntax`.  Card files open
the namespace `MTG.Cards`.
-/

namespace MTG

namespace Filter
def creature : Filter := .type .creature
def artifact : Filter := .type .artifact
def enchantment : Filter := .type .enchantment
def land : Filter := .type .land
def planeswalker : Filter := .type .planeswalker
def instant : Filter := .type .instant
def sorcery : Filter := .type .sorcery
def instantOrSorcery : Filter := .instant ||| .sorcery
def basicLand : Filter := .land &&& .supertype .basic
def nonland : Filter := ~~~.land
def noncreature : Filter := ~~~.creature
def nontoken : Filter := ~~~.token
def legendary : Filter := .supertype .legendary
/-- "you control" -/
def yours : Filter := .controlledBy .you
/-- "an opponent controls" -/
def theirs : Filter := .controlledBy .opponents
/-- "creatures you control" -/
def mine : Filter := .creature &&& .yours
/-- "creatures your opponents control" -/
def enemy : Filter := .creature &&& .theirs
/-- "you own", for cards in graveyards and hands -/
def owned : Filter := .ownedBy .you
/-- "another", "other" -/
def other : Filter := ~~~.self
def flying : Filter := .keyword .flying
def withP1P1 : Filter := .counter .p1p1
def oneOf : List Filter → Filter
  | [] => ~~~.any
  | [f] => f
  | f :: fs => f ||| oneOf fs
/-- a creature type -/
def tribe (t : CreatureType) : Filter := .subtype (.creature t)
def powerGE (n : Amount) : Filter := .stat .power .ge n
def powerLE (n : Amount) : Filter := .stat .power .le n
def mvLE (n : Amount) : Filter := .stat .manaValue .le n
end Filter

namespace Ability
def kw (k : KeywordKind) : Ability := .keyword { kind := k }
def flying : Ability := kw .flying
def reach : Ability := kw .reach
def trample : Ability := kw .trample
def haste : Ability := kw .haste
def vigilance : Ability := kw .vigilance
def lifelink : Ability := kw .lifelink
def deathtouch : Ability := kw .deathtouch
def firstStrike : Ability := kw .firstStrike
def doubleStrike : Ability := kw .doubleStrike
def menace : Ability := kw .menace
def defender : Ability := kw .defender
def flash : Ability := kw .flash
def hexproof : Ability := kw .hexproof
def shroud : Ability := kw .shroud
def indestructible : Ability := kw .indestructible
def prowess : Ability := kw .prowess
def hexproofFrom (f : Filter) : Ability := .keyword { kind := .hexproof, quality := f }
def protection (f : Filter) : Ability := .keyword { kind := .protection, quality := f }
def ward (c : List Cost) : Ability := .keyword { kind := .ward, cost := c }
def equip (m : ManaCost) (f : Filter := .any) : Ability :=
  .keyword { kind := .equip, cost := [.mana m], quality := f }
def enchant (f : Filter) : Ability := .keyword { kind := .enchant, quality := f }
def enchantPlayer (w : Who := .each) : Ability := .keyword { kind := .enchant, players := some w }
def crew (n : Nat) : Ability := .keyword { kind := .crew, n }
def kicker (m : ManaCost) : Ability := .keyword { kind := .kicker, cost := [.mana m] }
def multikicker (m : ManaCost) : Ability := .keyword { kind := .kicker, cost := [.mana m], n := 1 }
def flashback (cs : List Cost) : Ability := .keyword { kind := .flashback, cost := cs }
def cycling (m : ManaCost) (f : Filter := .any) : Ability :=
  .keyword { kind := .cycling, cost := [.mana m], quality := f }
def morph (m : ManaCost) : Ability := .keyword { kind := .morph, cost := [.mana m] }
def affinity (f : Filter) : Ability := .keyword { kind := .affinity, quality := f }
/-- a keyword with a number, such as `.kwN .toxic 1` -/
def kwN (k : KeywordKind) (n : Nat) : Ability := .keyword { kind := k, n }
/-- a keyword with a cost, such as `.kwCost .sneak [.mana (mana! "{1}{U}")]` -/
def kwCost (k : KeywordKind) (cost : List Cost) (n : Nat := 0) : Ability := .keyword { kind := k, cost, n }
end Ability

/-- "gains flying", "has flying" -/
def Mod.has (k : KeywordKind) : Mod := .addAbility (.kw k)

namespace Cards

/-! ## Faces -/

/-- A noncreature card. -/
def card (name : String) (cost : ManaCost) (line : TypeLine) (abilities : List Ability := []) : Card :=
  { front := { name, manaCost := some cost, line, abilities } }

def creature (name : String) (cost : ManaCost) (line : TypeLine) (p t : Int)
    (abilities : List Ability := []) : Card :=
  { front := { name, manaCost := some cost, line, abilities, power := some p, toughness := some t } }

def planeswalker (name : String) (cost : ManaCost) (line : TypeLine) (loyalty : Nat)
    (abilities : List Ability := []) : Card :=
  { front := { name, manaCost := some cost, line, abilities, loyalty := some loyalty } }

/-- Lands have no mana cost (202.1b). -/
@[cr "202.1b" "305.9"]
def land (name : String) (line : TypeLine) (abilities : List Ability := []) : Card :=
  { front := { name, line, abilities } }

/-! ## Targets -/

def tgt (f : Filter) (lo hi : Amount := 1) : TargetSpec := { filter := some f, lo, hi }
def upTo (n : Amount) (f : Filter) : TargetSpec := { filter := some f, lo := 0, hi := n }
def tgtIn (z : ZoneKind) (f : Filter) (lo hi : Amount := 1) : TargetSpec :=
  { zone := z, filter := some f, lo, hi }
/-- "target spell" -/
def tgtSpell (f : Filter := .any) : TargetSpec := { zone := .stack, filter := some (.spell &&& f) }
def tgtPlayer : TargetSpec := { players := some .each }
def tgtOpponent : TargetSpec := { players := some .opponents }

/-- "any target": a creature, player, planeswalker or battle. -/
@[cr "115.4"]
def anyTarget : TargetSpec :=
  { filter := some (.creature ||| .planeswalker ||| .type .battle), players := some .each }

/-- "any number of" -/
def anyNumber : Amount := 1000

/-- the first target, as a set of objects -/
def T : Sel := .ref (.target 0)
def T2 : Sel := .ref (.target 1)
/-- this object -/
def me : Sel := .ref .self
/-- "it", "them" -/
def it : Sel := .ref .it
def field (f : Filter) : Sel := .all .battlefield f
/-- how many permanents match -/
def countField (f : Filter) : Amount := .count (field f)
def countYard (f : Filter) : Amount := .count (.all .graveyard (.owned &&& f))

/-! ## Abilities -/

def spell (e : Effect) (targets : List TargetSpec := []) : Ability := .spell (Body.of e targets)

def mode (e : Effect) (targets : List TargetSpec := []) : Mode := { targets, effect := e }

/-- "Choose one —" -/
def spellModes (ms : List Mode) (lo hi : Amount := 1) : Ability :=
  .spell { modes := ms, lo, hi, modal := true }

/-- "Whenever …, …".  `cond` is an intervening "if"; `given` restricts the event. -/
def whenever (t : Trigger) (e : Effect) (targets : List TargetSpec := []) (cond : Cond := .always)
    (given : Cond := .always) (perTurn : Option Nat := none) : Ability :=
  .triggered { event := t, body := Body.of e targets, cond, whenever := given, perTurn }

def wheneverModes (t : Trigger) (ms : List Mode) (cond : Cond := .always) : Ability :=
  .triggered { event := t, body := Body.chooseOne ms, cond }

/-- "When this enters, …" -/
def etb (e : Effect) (targets : List TargetSpec := []) (cond : Cond := .always) : Ability :=
  whenever (.enters .self) e targets cond

/-- "When this dies, …" -/
def dies (e : Effect) (targets : List TargetSpec := []) (cond : Cond := .always) : Ability :=
  whenever (.dies .self) e targets cond

/-- "Whenever this attacks, …" -/
def attacks (e : Effect) (targets : List TargetSpec := []) (cond : Cond := .always)
    (given : Cond := .always) : Ability :=
  whenever (.attacks .self) e targets cond given

/-- "At the beginning of your …" -/
def atYour (s : Step) (e : Effect) (targets : List TargetSpec := []) (cond : Cond := .always) : Ability :=
  whenever (.begins s .you) e targets cond

/-- A chapter ability of a Saga: `chapter [2, 3]` is "II, III — …". -/
def chapter (ns : List Nat) (e : Effect) (targets : List TargetSpec := []) : Ability :=
  whenever (.chapter ns) e targets

/-- "Whenever this deals combat damage to a player, …" -/
def hitsPlayer (e : Effect) (targets : List TargetSpec := []) : Ability :=
  whenever (.dealsDamage .self none (some .each) (some true)) e targets

def act (cost : List Cost) (e : Effect) (targets : List TargetSpec := []) : Ability :=
  .activated { cost, body := Body.of e targets }

def actSorcery (cost : List Cost) (e : Effect) (targets : List TargetSpec := []) : Ability :=
  .activated { cost, body := Body.of e targets, sorcerySpeed := true }

/-- A loyalty ability (606). -/
@[cr "606.1" "606.2"]
def loyalty (n : Int) (e : Effect) (targets : List TargetSpec := []) : Ability :=
  .activated { cost := [.loyalty n], body := Body.of e targets }

def static (s : Static) (cond : Cond := .always) : Ability := .static s cond

/-- A static ability that functions while its card is in these zones. -/
def staticIn (zones : List ZoneKind) (s : Static) (cond : Cond := .always) : Ability :=
  .static s cond zones

def everywhere : List ZoneKind := [.battlefield, .stack, .hand, .graveyard, .exile, .library, .command]

/-- "{T}: Add …" -/
def tapFor (ms : List ManaType) : Ability := act [.tap] (.addMana (.exactly ms))
def tapForAny : Ability := act [.tap] (.addMana (.anyOneColor 1))
def tapForOneOf (cs : List Color) : Ability := act [.tap] (.addMana (.oneOf (cs.map .color)))

/-- "This land enters tapped." -/
def entersTapped (cond : Cond := .always) : Ability := static (.replacement (.entersTapped .self)) cond

/-- "Enchanted creature gets +p/+t and has …" -/
def attachedGets (p t : Amount) (more : List Mod := []) (cond : Cond := .always) : Ability :=
  static (.modifyAttached (.modPT p t :: more)) cond

/-- "Creatures you control get +p/+t and have …" -/
def teamGets (f : Filter) (p t : Amount) (more : List Mod := []) (cond : Cond := .always) : Ability :=
  static (.modify f (.modPT p t :: more)) cond

/-- "This creature gets +p/+t and has … as long as …" -/
def selfGets (p t : Amount) (more : List Mod := []) (cond : Cond := .always) : Ability :=
  static (.modifySelf (.modPT p t :: more)) cond

/-- "This spell costs {n} less to cast …" -/
def costsLess (n : Amount) (cond : Cond := .always) : Ability :=
  .static (.selfCost (.less n)) cond [.stack]

def cantBeCountered : Ability := .static (.modifySelf [.quality .cantBeCountered]) .always [.stack]

/-- "Threshold": seven or more cards are in your graveyard. -/
def threshold : Cond := .cmp (countYard .any) .ge 7

/-- "if you control …" -/
def youControl (f : Filter) (n : Amount := 1) : Cond := .cmp (countField (f &&& .yours)) .ge n

/-- "for the first time each turn" for life gain, checked as the life is gained -/
def firstGain : Cond := .cmp (.thisTurn .lifeGainEvents .you) .eq 1
/-- "your second card each turn" -/
def secondDraw : Cond := .cmp (.thisTurn .cardsDrawn .you) .eq 2

/-- "This creature has …" / "is …" -/
def selfHas (ms : List Mod) (cond : Cond := .always) : Ability := static (.modifySelf ms) cond
def attachedHas (ms : List Mod) (cond : Cond := .always) : Ability := static (.modifyAttached ms) cond
def teamHas (f : Filter) (ms : List Mod) (cond : Cond := .always) : Ability := static (.modify f ms) cond

/-- "This creature enters with n counters on it." -/
def entersWith (n : Amount) (k : CounterKind := .p1p1) (cond : Cond := .always) : Ability :=
  static (.replacement (.entersWithCounters .self k n)) cond

/-- "Landfall — Whenever a land you control enters, …" -/
def landfall (e : Effect) (targets : List TargetSpec := []) : Ability :=
  whenever (.enters (.land &&& .yours)) e targets

/-- An ordinary creature token; see `Token.creature`. -/
def tok (name : String) (colors : List Color) (ts : List CreatureType) (p t : Int)
    (keywords : List KeywordKind := []) (abilities : List Ability := []) : Face :=
  Token.creature name colors ts p t keywords abilities

def treasure : Face := Token.treasure
def food : Face := Token.food

/-- "Create …" -/
def make (n : Amount) (t : Face) (tapped : Bool := false) : Effect := .create .you n t tapped

/-- "Until end of turn, … gets +p/+t and gains …" -/
def pump (s : Sel) (p t : Amount) (more : List Mod := []) : Effect := .modify s (.modPT p t :: more) .endOfTurn
def gain (s : Sel) (ms : List Mod) : Effect := .modify s ms .endOfTurn
def damageTo (s : Sel) (n : Amount) : Effect := .damage .self (some s) none n
/-- damage to "any target" in slot 0 -/
def damageAny (n : Amount) (slot : Nat := 0) : Effect :=
  .damage .self (some (.ref (.target slot))) (some (.target slot)) n
def damageEach (w : Who) (n : Amount) : Effect := .damage .self none (some w) n
/-- "Put n +1/+1 counters on …" -/
def grow (s : Sel) (n : Amount := 1) : Effect := .putCounters s .p1p1 n
/-- "Each opponent loses n life and you gain n life." -/
def drain (n : Amount) : Effect := .loseLife .opponents n >> .gainLife .you n
def surveil (n : Amount) : Effect := .surveil n
/-- the permission in "you may play that card" -/
def playIt : Permission := { zone := .exile, lands := true }
/-- "Draw a card, then discard a card." -/
def loot : Effect := .draw .you 1 >> .discard .you 1

end Cards

end MTG
