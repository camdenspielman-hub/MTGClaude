import MTG.State
import MTG.Text

/-!
# Reading card text

Interpretation of noun phrases, numbers and conditions against a position.  These functions only
read; nothing here changes the game.
-/

namespace MTG

namespace Chars

def hasType (c : Chars) (t : CardType) : Bool := c.types.contains t

/-- Changeling and similar effects give every creature type at once. -/
@[cr "205.3m" "702.73a"]
def hasSubtype (c : Chars) (s : Subtype) : Bool :=
  c.subtypes.contains s ||
    match s with
    | .creature _ => c.everyCreatureType && (c.hasType .creature || c.hasType .kindred)
    | _ => false

/-- Two objects share a creature type if at least one is a creature type of both.  An object without any
creature types shares none, not even with one that has them all. -/
@[cr "205.3m" "702.73a"]
def sharesCreatureType (a b : Chars) : Bool :=
  let own (c : Chars) := c.subtypes.filter fun | .creature _ => true | _ => false
  let every (c : Chars) := c.everyCreatureType && (c.hasType .creature || c.hasType .kindred)
  if every a then every b || !(own b).isEmpty
  else if every b then !(own a).isEmpty
  else (own a).any (own b).contains

def keywords (c : Chars) : List Keyword :=
  c.abilities.filterMap fun a => match a.ability with | .keyword k => some k | _ => none

@[cr "702.1d"]
def hasKeyword (c : Chars) (k : KeywordKind) : Bool :=
  c.abilities.any fun a => match a.ability with | .keyword k' => k'.kind == k | _ => false

def isCreature (c : Chars) : Bool := c.hasType .creature
def isLand (c : Chars) : Bool := c.hasType .land
def isPermanentCard (c : Chars) : Bool := c.types.any (·.isPermanent)
def isAura (c : Chars) : Bool := c.hasSubtype (.enchantment .aura)
def isEquipment (c : Chars) : Bool := c.hasSubtype (.artifact .equipment)
/-- The names of an object: two for a split card, none for a face-down permanent. -/
@[cr "201.2a" "201.3" "201.3a" "201.3b" "201.3c" "201.4g" "709.4a"]
def names (c : Chars) : List String := (c.name.splitOn " // ").filter (· != "") ++ c.moreNames

/-- Two objects have the same name if they have at least one name in common; those without a name don't. -/
@[cr "201.2a" "201.2b"]
def sameName (a b : Chars) : Bool := a.names.any b.names.contains

def isLegendary (c : Chars) : Bool := c.supertypes.contains .legendary

def quality (c : Chars) (q : Quality) : Bool := c.qualities.any (·.1 == q)

end Chars

/-- The colors of a face: its color indicator and the colored symbols in its mana cost. -/
@[cr "105.2" "202.2" "202.2e" "204.1"]
def Face.colors (f : Face) : List Color :=
  match f.colorsAre with
  | some cs => cs
  | none => Color.all.filter fun c =>
      f.colorIndicator.contains c || (f.manaCost.getD []).colors.contains c

/-- The characteristics an object starts with, before continuous effects. -/
@[cr "613.1" "109.3"]
def Obj.baseChars (o : Obj) : Chars :=
  let f := o.copiable
  { name := f.name, moreNames := f.alsoNamed, manaCost := f.manaCost, colors := f.colors
    supertypes := f.line.supertypes, types := f.line.types, subtypes := f.line.subtypes
    abilities := f.abilities.zipIdx.map fun (a, i) => { ability := a, key := { obj := o.id, index := i } }
    power := f.power, toughness := f.toughness
    basePower := f.power, baseToughness := f.toughness
    loyalty := f.loyalty, defense := f.defense
    controller := match o.zone with
      | .battlefield | .stack | .command => o.controller
      | _ => o.owner }

/-- The most party roles that can be filled by distinct creatures (700.8). -/
@[cr "700.8" "700.8a"]
def partySize (roles : List Subtype) (creatures : List (ObjId × Chars)) : Nat :=
  match roles with
  | [] => 0
  | r :: rs =>
    let without := partySize rs creatures
    let withR := (creatures.filter (·.2.hasSubtype r)).map fun c =>
      1 + partySize rs (creatures.filter (·.1 != c.1))
    withR.foldl max without

namespace Env

/-- The characteristics of an object now, or as it last existed if it has left its zone. -/
@[cr "113.7a" "608.2h" "400.7" "603.10"]
def chars (e : Env) (o : ObjId) : Chars :=
  match e.was.lookup o with
  | some c => c
  | none => match (e.g.obj o).lki with
    | some c => c
    | none => (e.v.map[o]?).getD (e.g.current o).baseChars

def controller (e : Env) (o : ObjId) : PlayerId := (e.chars o).controller

/-- Mana value (202.3).  X counts only on the stack; the back face of a transforming card uses the
front face's cost. -/
@[cr "202.3c" "202.3" "202.3a" "202.3b" "202.3e" "708.2a"]
def manaValue (e : Env) (o : ObjId) : Nat :=
  let ob := e.g.current o
  let cost :=
    if ob.back && ob.card.layout == .transforming && ob.copyOf.isNone && !ob.faceDown then
      ob.card.front.manaCost
    -- a melded permanent has the combined mana cost of the front faces (202.3c)
    else if ob.back && ob.card.layout == .meld && ob.copyOf.isNone && !ob.faceDown then
      some ((ob.card.front.manaCost.getD []) ++
        ob.components.flatMap fun x => (e.g.obj x).card.front.manaCost.getD [])
    else (e.chars o).manaCost
  (cost.getD []).manaValue (if ob.zone == .stack then ob.cast.x else 0)

/-- The commander that this object is or contains: a merged or melded permanent counts as the commander
that is part of it. -/
@[cr "903.3b" "903.3c"]
def _root_.MTG.Game.commanderIn (g : Game) (o : ObjId) : Option ObjId :=
  (o :: (g.obj o).components).find? fun x => (g.obj x).isCommander

/-- The colors in the color identity of a player's commanders; none if they don't have one. -/
@[cr "702.124c" "903.4" "903.4f"]
def _root_.MTG.Game.commanderColors (g : Game) (p : PlayerId) : List Color :=
  let mine := g.objs.toList.filter fun ob => ob.isCommander && ob.owner == p
  Color.all.filter fun c => mine.any fun ob => ob.card.colorIdentity.contains c

/-- If an object moved while the current spell or ability was resolving, the object it became. -/
@[cr "400.7" "400.7e" "400.7j"]
def follow (e : Env) (o : ObjId) : ObjId :=
  match (e.g.obj o).movedTo with
  | some n => if (e.g.obj n).timestamp ≥ e.c.began then n else o
  | none => o

/-- The objects a noun phrase refers to. -/
@[cr "903.3e" "400.7f" "109.5" "608.2k" "607.1" "607.2"]
def refs (e : Env) : Ref → List ObjId
  | .self => [e.c.source]
  | .selfCard => [((e.g.obj e.c.source).movedTo).getD e.c.source]
  | .target i => (e.c.targets.getD i []).filterMap fun | .object o => some o | .player _ => none
  | .event => e.c.event.object.toList
  | .eventCard => e.c.event.newObject.toList
  | .eventSource => e.c.event.source.toList
  | .attached => match (e.g.obj e.c.source).attachedTo with
    | some (.object o) => [o]
    | _ => []
  | .it => e.c.it
  | .noted i => (e.c.notes.lookup i).getD []
  | .current => e.c.current.toList
  | .granter => e.c.granter.toList
  | .yourCommander => (List.range e.g.objs.size).filter fun o =>
      (e.g.obj o).live && (e.g.obj o).owner == e.c.you && (e.g.commanderIn o).isSome
  | .linked => (e.g.obj e.c.source).linked.filter fun o => (e.g.obj o).live
  | .paid => e.c.cast.paid
  | .partner => (e.g.obj e.c.source).pairedWith.toList
  | .devoured => (e.g.obj e.c.source).devoured
  | .eventOthers => e.c.event.others
  | .eventTargets => (e.c.event.object.map fun s => (e.g.obj s).cast.modes.flatMap fun m =>
      m.targets.flatten.filterMap fun
        | .object o => some o
        | .player _ => none).getD []

/-- The players a noun phrase refers to, in turn order starting with the active player. -/
@[cr "102.2" "109.5" "608.2f"]
def players (e : Env) : Who → List PlayerId
  | .you => [e.c.you]
  | .opponents => e.g.apnap.filter (· != e.c.you)
  | .otherOpponents =>
    let attacked := (e.g.combat.attackers.filter (·.obj == e.c.source)).map fun a =>
      match a.defender with | .player p => p | .object o => e.controller o
    e.g.apnap.filter fun p => p != e.c.you && !attacked.contains p
  | .each => e.g.apnap
  | .target i => (e.c.targets.getD i []).filterMap fun | .player p => some p | .object _ => none
  | .controller r => ((e.refs r).map e.controller).eraseDups
  | .owner r => ((e.refs r).map fun o => (e.g.obj o).owner).eraseDups
  | .event => e.c.event.player.toList
  | .current => e.c.currentPlayer.toList
  | .active => [e.g.active]
  | .defending =>
    ((e.g.combat.attackers.filter (·.obj == e.c.source)).map fun a => match a.defender with
      | .player p => p
      | .object o => e.controller o).eraseDups
  | .chosen => (e.g.obj e.c.source).chosenPlayer.toList
  | .promised => e.c.cast.promised.toList
  | .losers => e.c.losers

def player? (e : Env) (w : Who) : Option PlayerId := (e.players w).head?

def loyaltyOf (e : Env) (o : ObjId) : Int := (e.g.obj o).counter .loyalty

/-- Read a number off an object.  `none` if it has no such number. -/
@[cr "208.1" "208.5"]
def readStat (e : Env) (s : Stat) (o : ObjId) : Option Int :=
  match s with
  | .power => (e.chars o).power
  | .toughness => (e.chars o).toughness
  | .basePower => (e.chars o).basePower
  | .baseToughness => (e.chars o).baseToughness
  | .manaValue => some (e.manaValue o)
  | .loyalty => some (e.loyaltyOf o)
  | .powerAndToughness => match (e.chars o).power, (e.chars o).toughness with
    | some p, some t => some (p + t)
    | _, _ => none
  | .toughnessMinusPower => match (e.chars o).power, (e.chars o).toughness with
    | some p, some t => some (t - p)
    | _, _ => none
  | .absPower => (e.chars o).power.map fun p => (p.natAbs : Int)

def readTurnStat (s : TurnStats) : TurnStat → Nat
  | .lifeGained => s.lifeGained
  | .lifeGainEvents => s.lifeGainEvents
  | .lifeLost => s.lifeLost
  | .cardsDrawn => s.cardsDrawn
  | .spellsCast => s.spellsCast
  | .instantsAndSorceriesCast => s.instantsAndSorceriesCast
  | .landsPlayed => s.landsPlayed
  | .attackers => s.attackers
  | .descended => s.descended
  | .damageTaken => s.damageTaken
  | .crimes => s.crimes
  | .manaOnSpells => s.manaOnSpells
  | .lostToRadiation => s.lostToRadiation
  | .tokensCreated => s.tokensCreated
  | .countersOnCreatures => s.countersOnCreatures
  | .attackPower => s.attackPower
  | .drawnThisStep => s.drawnThisStep

/-- Objects in a zone that effects can see; phased-out permanents are treated as though they don't
exist (702.26d). -/
@[cr "702.26b" "702.26d" "110.5d"]
def visible (e : Env) (z : ZoneKind) : List ObjId :=
  (e.g.zone z).filter fun o => !(e.g.obj o).phasedOut

/-- What is attached to an object, or was when it left the battlefield (608.2h). -/
@[cr "608.2h"]
def attachments (e : Env) (o : ObjId) : List ObjId :=
  let ob := e.g.obj o
  if ob.live then (e.visible .battlefield).filter fun a => (e.g.obj a).attachedTo == some (.object o)
  else ob.hadAttached

/-- The targets of a spell or ability on the stack (115.9). -/
@[cr "115.9" "115.9a"]
def targetsOf (e : Env) (o : ObjId) : List Target :=
  (e.g.obj o).cast.modes.flatMap fun m => m.targets.flatten

def basicLandTypes : List Subtype := [.land .plains, .land .island, .land .swamp, .land .mountain, .land .forest]

mutual

/-- The value of an amount (107.1, 107.3). Division rounds as the text says. -/
@[cr "107.1a" "107.1b" "107.3" "107.3e" "700.17" "702.177b" "702.185c" "607.2e" "701.37c" "706.8c" "702.184c" "608.2h" "700.5" "700.6"]
def amount (e : Env) : Amount → Int
  | .lit n => n
  | .x => e.c.cast.x
  | .xOf r => match (e.refs r).head? with
    | some o => (e.g.obj o).cast.x
    | none => 0
  | .thatMuch => e.c.num
  | .excess => e.c.excess
  | .eventAmount => e.c.event.amount
  | .count s => (e.select s).length
  | .countPlayers w => (e.players w).length
  | .different st s => ((e.select s).filterMap (e.readStat st)).eraseDups.length
  | .differentNames s => ((e.select s).foldl (init := ([] : List Chars)) fun seen o =>
      let c := e.chars o
      if c.names.isEmpty || seen.any c.sameName then seen else c :: seen).length
  | .greatest st s => match (e.select s).filterMap (e.readStat st) with
    | [] => 0
    | n :: ns => ns.foldl max n
  | .least st s => match (e.select s).filterMap (e.readStat st) with
    | [] => 0
    | n :: ns => ns.foldl min n
  | .total st s => ((e.select s).filterMap (e.readStat st)).foldl (· + ·) 0
  | .stat st r => ((e.refs r).filterMap (e.readStat st)).headD 0
  | .counters k r => (e.refs r).foldl (fun n o => n + (e.g.obj o).counter k) 0
  | .playerCounters k w => (e.players w).foldl (fun n p => n + getCount (e.g.player p).counters k) 0
  | .allCounters r => (e.refs r).foldl (fun n o => n + ((e.g.obj o).counters.map (·.2)).sum) 0
  | .colorsOf s =>
    let os := e.select s
    (Color.all.filter fun k => os.any fun o => (e.chars o).colors.contains k).length
  | .cardTypesOf s => ((e.select s).flatMap fun o => (e.chars o).types).eraseDups.length
  | .creatureTypes s =>
    let cs := (e.select s).map e.chars
    if cs.any fun c => c.everyCreatureType && (c.hasType .creature || c.hasType .kindred) then
      CreatureType.table.length
    else (cs.flatMap fun c => c.subtypes.filter fun | .creature _ => true | _ => false).eraseDups.length
  | .symbols k s => ((e.select s).map fun o =>
      (((e.chars o).manaCost.getD []).filter fun m => m.colors.contains k).length).sum
  | .manaSpent => e.c.cast.manaSpent.length
  | .playersWith w c => ((e.players w).filter fun p =>
      ({ e with c := { e.c with currentPlayer := some p } } : Env).cond c).length
  | .manaSpentOn r => ((e.refs r).map fun o => (e.g.obj o).cast.manaSpent.length).sum
  | .colorsSpentOn r => ((e.refs r).flatMap fun o => (e.g.obj o).cast.manaSpent.filterMap fun
      | .color c => some c
      | .colorless => none).eraseDups.length
  | .manaSpentOf t => e.c.cast.manaSpent.count t
  | .spellsBefore r anyone => ((e.refs r).map fun o =>
      let c := (e.g.obj o).cast
      if anyone then c.earlierByAnyone else c.earlier).headD 0
  | .colorsSpent => (e.c.cast.manaSpent.eraseDups.filter (· != .colorless)).length
  | .life w => (e.players w).foldl (fun n p => n + (e.g.player p).life) 0
  | .startingLife w => (e.players w).foldl (fun n p => n + (e.g.player p).startingLife) 0
  | .thisTurn s w => (e.players w).foldl (fun n p => n + readTurnStat (e.g.player p).stats s) 0
  | .creaturesDiedThisTurn => e.g.creaturesDied
  | .permanentsDiedThisTurn => e.g.permanentsDied
  | .mostLife => match e.g.livingPlayers.map fun p => (e.g.player p).life with
    | [] => 0
    | n :: ns => ns.foldl max n
  | .timesKicked => e.c.cast.tags.count "kicked"
  | .timesPaid tag => e.c.cast.tags.count tag
  | .timesResolved => e.c.timesResolved
  | .devotion cs =>
    let mine := (e.visible .battlefield).filter fun o => e.controller o == e.c.you
    (mine.map fun o => (((e.chars o).manaCost.getD []).filter fun s =>
      s.colors.any cs.contains).length).sum
  | .party w =>
    let ps := e.players w
    partySize [.creature .cleric, .creature .rogue, .creature .warrior, .creature .wizard] <|
      ((e.visible .battlefield).filter fun o =>
        (e.chars o).isCreature && ps.contains (e.controller o)).map fun o => (o, e.chars o)
  | .domain w =>
    let ps := e.players w
    let lands := (e.visible .battlefield).filter fun o =>
      (e.chars o).isLand && ps.contains (e.controller o)
    (basicLandTypes.filter fun t => lands.any fun o => (e.chars o).hasSubtype t).length
  | .happened t => ((e.g.memory.map fun m =>
      let then_ := { e with was := m.was.get }
      (t.matches then_ then_ m.fact).length).sum : Nat)
  | .happenedLastTurn t => ((e.g.lastMemory.map fun m =>
      let then_ := { e with was := m.was.get }
      (t.matches then_ then_ m.fact).length).sum : Nat)
  | .deeds d w => (e.g.deeds.filter fun r => r.deed == d && (e.players w).contains r.who).length
  | .creaturesEntered w another =>
    (e.g.arrivals.filter fun (o, p) => (e.players w).contains p && !(another && o == e.c.source)).length
  | .attackedWith w t => (e.g.attacks.filter fun a => (e.players w).contains a.who &&
      (a.everyCreatureType || a.subtypes.contains (.creature t))).length
  | .notedNumber r => ((e.refs r).filterMap fun o => (e.g.obj o).noted).headD 0
  | .storedRolls r matching =>
    let rolls := ((e.refs r).flatMap fun o => (e.g.obj o).stored).map (·.2)
    if matching then ((rolls.map fun n => rolls.count n).foldl max 0 : Nat) else rolls.sum
  | .stationPower r => ((e.refs r).map fun o =>
      let c := e.chars o
      let other := c.qualities.findSome? fun | (.stationsWith s, _) => some s | _ => none
      max 0 ((e.readStat (other.getD .power) o).getD 0)).sum
  | .add a b => e.amount a + e.amount b
  | .sub a b => e.amount a - e.amount b
  | .mul a b => e.amount a * e.amount b
  | .difference a b => ((e.amount a - e.amount b).natAbs : Nat)
  | .half up a => if up then (e.amount a + 1) / 2 else e.amount a / 2
  | .per n a => e.amount a / n
  | .ite c a b => if e.cond c then e.amount a else e.amount b

/-- Whether a condition holds. -/
@[cr "603.4" "307.5a" "503.2" "506.8" "506.8a" "506.8b" "506.8c" "506.8d" "506.8e" "506.8f" "506.8g" "608.2h" "702.33d" "706.5" "702.76a" "702.173a" "700.4"]
def cond (e : Env) : Cond → Bool
  | .always => true
  | .not c => !e.cond c
  | .and a b => e.cond a && e.cond b
  | .or a b => e.cond a || e.cond b
  | .cmp a c b => c.holds (e.amount a) (e.amount b)
  | .isA r f => !(e.refs r).isEmpty && (e.refs r).all fun o => e.sat f o
  | .yourTurn => e.g.active == e.c.you
  | .step s => e.g.step == s
  | .duringCombat => e.g.step.isCombat
  | .kicked => e.c.cast.tags.contains "kicked"
  | .paid t => e.c.cast.tags.contains t
  | .wasCast => e.c.cast.wasCast
  | .wasCastFromHand => e.c.cast.wasCast && e.c.cast.zone == some .hand
  | .youAttackedThisTurn => (e.g.player e.c.you).stats.attackers > 0
  | .creatureDiedThisTurn => e.g.creaturesDied > 0
  | .designated t => (e.g.obj e.c.source).designations.contains t
  | .playerHas w t => (e.players w).any fun p =>
      if t == "monarch" then e.g.monarch == some p else (e.g.player p).designations.contains t
  | .day => e.g.night == some false
  | .night => e.g.night == some true
  | .targetLegal i => !(e.c.targets.getD i []).isEmpty
  | .castAtSorceryTime => e.c.cast.wasCast && e.c.cast.sorceryTime
  | .combatTiming during before point =>
    let h := e.g.history
    -- the current combat phase, or else the first one of the turn (506.8c, 506.8d)
    let first := h.dropWhile (!·.isCombat)
    let phase := if during then (h.reverse.takeWhile (·.isCombat)).reverse else first.takeWhile (·.isCombat)
    let later := !during && (!(first.dropWhile (·.isCombat)).isEmpty ||
      first.isEmpty && h.any (· matches .main2 | .endStep | .cleanup))
    (!during || e.g.step.isCombat) &&
      if before then !later && !phase.any (·.rank ≥ point.rank)
      else if point == .beginCombat then later else phase.any (·.rank == point.rank)
  | .afterStep s => (e.g.history.dropWhile (· != s)).length ≥ 2
  | .firstCombat => (e.g.history.filter (· == .beginCombat)).length ≤ 1
  | .beheld => e.c.cast.beheld
  | .rolledDoubles => e.c.rolls.length ≥ 2 && e.c.rolls.all fun r => some r.2 == e.c.rolls.head?.map (·.2)
  | .chosenWord w => (e.g.obj e.c.source).chosenWord == some w
  | .attackingPlayer => e.g.combat.attackers.any fun a =>
      a.obj == e.c.source && (a.defender matches .player _)
  | .prowling => e.g.damageLog.any fun d =>
      d.combat && (d.to matches .player _) && d.controller == e.c.you &&
        (e.chars e.c.source).sharesCreatureType
          { types := [.creature], subtypes := d.subtypes, everyCreatureType := d.everyCreatureType }
  | .freerunning => e.g.damageLog.any fun d => d.combat && (d.to matches .player _) &&
      d.controller == e.c.you && (d.commander || d.everyCreatureType ||
        d.subtypes.contains (.creature .assassin))
  | .firstSpellOfGame => e.c.cast.wasCast && e.c.cast.first
  | .shareCardType s => match (e.select s).map fun o => (e.chars o).types with
    | [] => true
    | ts :: rest => ts.any fun t => rest.all (·.contains t)

/-- Whether an object fits a description. -/
@[cr "702.124n" "109.2" "115.9b" "115.9c" "702.158e" "701.27h" "506.6" "506.7" "700.10" "702.122c" "700.6" "700.9" "701.60b" "201.2b" "201.2c" "607.5" "607.5a"]
def sat (e : Env) (f : Filter) (o : ObjId) : Bool :=
  match f with
  | .any => true
  | .and a b => e.sat a o && e.sat b o
  | .or a b => e.sat a o || e.sat b o
  | .not a => !e.sat a o
  | .type t => (e.chars o).hasType t
  | .supertype t => (e.chars o).supertypes.contains t
  | .subtype t => (e.chars o).hasSubtype t
  | .color c => (e.chars o).colors.contains c
  | .colorless => (e.chars o).colors.isEmpty
  | .multicolored => (e.chars o).colors.length ≥ 2
  | .permanentCard => (e.chars o).isPermanentCard
  | .keyword k => (e.chars o).hasKeyword k
  | .token => ((e.g.obj o).topKind.getD (e.g.obj o).kind) == .token
  | .self => o == e.c.source
  | .is r => (e.refs r).any fun a => a == o || e.follow a == o
  | .controlledBy w => (e.players w).contains (e.controller o)
  | .ownedBy w => (e.players w).contains (e.g.obj o).owner
  | .tapped => (e.g.obj o).tapped
  | .attacking => e.g.combat.attackers.any (·.obj == o)
  | .blocking => e.g.combat.attackers.any (·.blockers.contains o)
  | .blocked => e.g.combat.attackers.any fun a => a.obj == o && a.blocked
  | .unblocked => (e.g.step matches .declareBlockers | .firstStrikeDamage | .combatDamage | .endCombat)
      && e.g.combat.attackers.any fun a => a.obj == o && !a.blocked
  | .sick => (e.g.obj o).sick && !(e.chars o).hasKeyword .haste
  | .faceDown => (e.g.obj o).faceDown
  | .paired => (e.g.obj o).pairedWith.isSome
  | .modified => (e.g.obj o).counters.any (·.2 > 0) || (e.attachments o).any fun a =>
      (e.chars a).isEquipment || (e.chars a).isAura && e.controller a == e.controller o
  | .attachedTo r => (e.refs r).any fun a => (e.attachments a).contains o
  | .stat s c n => match e.readStat s o with
    | some k => c.holds k (e.amount n)
    | none => false
  | .counter k => (e.g.obj o).counter k > 0
  | .anyCounter => (e.g.obj o).counters.any (·.2 > 0)
  | .named s => (e.chars o).names.contains s
  | .hasPartner p => (e.chars o).abilities.any fun a => match a.ability with
    | .static (.partner q) .. => p.elim (q matches .partner | .group _ | .with _) (q == ·)
    | _ => false
  | .namedAmong ns => (e.chars o).names.any ns.contains
  | .sameNameAs r => (e.refs r).any fun a => (e.chars a).names.any (e.chars o).names.contains
  | .sameNameAsAny s => (e.select s).any fun a => (e.chars a).names.any (e.chars o).names.contains
  | .sharesColorWith r => (e.refs r).any fun a =>
      (e.chars a).colors.any (e.chars o).colors.contains
  | .sharesTypeWith r => (e.refs r).any fun a => (e.chars a).sharesCreatureType (e.chars o)
  | .sharesCardTypeWith r => (e.refs r).any fun a => (e.chars a).types.any (e.chars o).types.contains
  | .inZone z => (e.g.obj o).zone == z
  | .hasX => (e.chars o).manaCost.any (·.hasX)
  | .paidWithManaFrom f => (e.g.obj o).cast.manaFrom.any (e.sat f)
  | .chosenType => match (e.g.obj e.c.source).chosenType with
    | some t => (e.chars o).hasSubtype (.creature t)
    | none => false
  | .chosenColor => match (e.g.obj e.c.source).chosenColor with
    | some c => (e.chars o).colors.contains c
    | none => false
  | .chosenName => match (e.g.obj e.c.source).chosenName with
    | some n => (e.chars o).names.contains n
    | none => false
  | .spell => (e.g.obj o).zone == .stack && (e.g.obj o).kind != .ability
  | .ability => (e.g.obj o).kind == .ability
  | .triggered => (e.g.obj o).text.any (·.triggered)
  | .cameFrom z => (e.g.obj o).cameFrom == some z ||
      ((e.g.obj o).cast.wasCast && (e.g.obj o).cast.zone == some z)
  | .attackingPlayer w => e.g.combat.attackers.any fun a => a.obj == o && match a.defender with
      | .player p => (e.players w).contains p
      | .object _ => false
  -- a target that has left is a different object now (400.7)
  | .targeting f => (e.targetsOf o).any fun
    | .object t => (e.g.obj t).live && e.sat f t
    | .player _ => false
  | .targetingOnly f => match (e.targetsOf o).eraseDups with
    | [.object t] => (e.g.obj t).live && e.sat f t
    | _ => false
  | .withTargets n => (e.targetsOf o).length == n
  | .arrivedThisTurn => (e.g.obj o).arrivedTurn == e.g.turn
  | .damagedThisTurnBy r => e.g.damageLog.any fun d =>
      d.to == .object o && (e.refs r).contains d.src
  | .controllerCombatDamagedBy r => e.g.damageLog.any fun d =>
      d.combat && d.to == .player (e.controller o) && (e.refs r).contains d.src
  | .exiledWith r => match (e.g.obj o).exiledBy with
    | some s => (e.refs r).contains s && (r != .self || (e.g.obj o).exiledVia == e.c.granter)
    | none => false
  | .exiledWithNamesake => match (e.g.obj o).exiledBy with
    | some s => let name (x : ObjId) := (((e.g.obj x).lki.map (·.name)).getD (e.chars x).name)
      name s == name e.c.source
    | none => false
  | .madeWith r => (e.g.obj o).madeBy.any (e.refs r).contains
  | .hitPlayerThisTurn => e.g.damageLog.any fun d =>
      d.combat && d.src == o && (d.to matches .player _)
  | .commander => (e.g.commanderIn o).isSome
  | .designated t => (e.g.obj o).designations.contains t
  | .historic => (e.chars o).hasType .artifact || (e.chars o).isLegendary
      || (e.chars o).hasSubtype (.enchantment .saga)
  | .enchanted => (e.attachments o).any fun a => (e.chars a).isAura
  | .equipped => (e.attachments o).any fun a => (e.chars a).isEquipment
  | .hasAttached f => (e.attachments o).any (e.sat f)
  | .wasCastBy w => match (e.g.obj o).cast.caster with
    | some p => (e.g.obj o).cast.wasCast && (e.players w).contains p
    | none => false
  | .did d to => e.g.deeds.any fun r => r.deed == d && r.what == some o &&
      match to with
      | none => true
      | some t => r.to.any (e.refs t).contains
  | .ableTo d => !(e.chars o).quality (.cant d)
  | .attackingAlone => e.g.combat.attackers.any fun a => a.obj == o && (a.defender matches .player _) &&
      e.g.combat.attackers.all fun b => b.obj == o || b.defender != a.defender
  | .hadToAttack => e.g.combat.attackers.any fun a => a.obj == o && a.forced
  | .sameSector r => (e.refs r).any fun x => ["alpha sector", "beta sector", "gamma sector"].any fun s =>
      (e.g.obj o).designations.contains s && (e.g.obj x).designations.contains s
  | .linkedTo r => (e.g.obj o).linkedTo.any (e.refs r).contains
  | .transformed => let ob := e.g.current o
    ob.zone == .battlefield && ob.back && (ob.card.layout matches .transforming | .modalDoubleFaced) && !ob.faceDown &&
      ob.components.isEmpty && ob.copyOf.isNone
  | .among s => (e.select s).any fun a => a == o || e.follow a == o
  | .dealtDamageThisTurn => e.g.damageLog.any (·.src == o)
  | .targetingPlayer w => (e.targetsOf o).any fun
    | .player p => (e.players w).contains p
    | .object _ => false
  | .fromSource f => (e.g.obj o).text.any fun t => e.sat f t.ctx.source
  | .prepareSpell => (e.g.obj o).cast.tags.contains "prepare spell"
  | .attackingSide w => e.g.combat.attackers.any fun a => a.obj == o && match a.defender with
      | .player p => (e.players w).contains p
      | .object x => (e.chars x).hasType .planeswalker && (e.players w).contains (e.controller x)

/-- How many times a trigger condition matches what just happened, and what each match remembers.
`before` and `after` are the two positions seen by the ability's source. -/
@[cr "106.12a" "122.7" "732.1a" "508.3e" "509.3e" "506.6" "702.122e" "702.134c" "702.142b" "702.149c" "603.2" "603.2c" "603.2e" "603.2g" "603.6" "603.6a" "603.6b" "603.6c" "603.6d" "508.3a"
     "508.3b" "508.3c" "508.3d" "509.3a" "509.3b" "509.3c" "509.3d" "120.3" "119.9" "121.2"
     "700.4" "700.13" "700.14" "709.5h" "709.5i" "702.140d" "715.2b" "603.7a"]
def _root_.MTG.Trigger.matches (before after : Env) (t : Trigger) (fact : Fact) : List EventInfo :=
  match t, fact with
  | .enters f, .moved _ new _ .battlefield =>
    if after.sat f new then
      [{ object := some new, newObject := some new, player := some (after.controller new) }] else []
  | .leaves f, .moved old new .battlefield _ =>
    if before.sat f old then
      [{ object := some old, newObject := some new, player := some (before.controller old) }] else []
  | .dies f, .moved old new .battlefield .graveyard =>
    if before.sat f old then
      [{ object := some old, newObject := some new, player := some (before.controller old) }] else []
  | .putIntoGraveyard f src, .moved old new z .graveyard =>
    let fits := if z == .battlefield then before.sat f old else after.sat f new
    if (src.isNone || src == some z) && fits then
      [{ object := some old, newObject := some new, player := some (after.g.obj new).owner }] else []
  | .goes f src dest, .moved old new z z' =>
    -- cards that go to a hidden zone, or come from one, are judged by the public side (603.10a)
    let fits := if z.isPublic then before.sat f old else after.sat f new
    if src.all (· == z) && dest.all (· == z') && fits then
      [{ object := some old, newObject := some new, player := some (after.g.obj new).owner }] else []
  | .exiled f, .moved old new _ .exile =>
    if after.sat f new then [{ object := some old, newObject := some new }] else []
  | .attacks f, .attacked p as =>
    as.filterMap fun (o, d) =>
      if after.sat f o then
        -- the defending player: a battle is defended by its protector (508.5, 310.9d)
        let dp := match d with
          | .player q => q
          | .object x => if (after.chars x).hasType .battle then
              ((after.g.obj x).chosenPlayer).getD (after.controller x) else after.controller x
        some { object := some o, player := some dp, source := some o
               amount := ((as.map (·.2)).eraseDups.filter fun
                 | .player q => q != p
                 | _ => false).length }
      else none
  | .playerAttacks w f n, .attacked p as =>
    let k := (as.filter fun (o, _) => after.sat f o).length
    if (after.players w).contains p && k ≥ max n 1 then [{ player := some p, amount := k }] else []
  | .attacksAlone f, .attacked p [(o, _)] =>
    if after.sat f o then [{ object := some o, player := some p }] else []
  | .blocks f, .blocks b as =>
    if after.sat f b then [{ object := some b, source := as.head?, others := as }] else []
  | .blocksA f h, .blocks b as =>
    if after.sat f b then (as.filter (after.sat h)).map fun a => { object := some b, source := some a }
    else []
  | .becomesBlocked f, .blocked a bs =>
    if after.sat f a then [{ object := some a, amount := bs.length }] else []
  | .becomesBlockedBy f h, .blocked a bs =>
    if after.sat f a then (bs.filter (after.sat h)).map fun b => { object := some a, source := some b }
    else []
  | .becomesBlockedBy f h, .blockerJoined a b =>
    if after.sat f a && after.sat h b then [{ object := some a, source := some b }] else []
  | .damagePrevented src obj pl, .prevented s to n =>
    if !after.sat src s then [] else match to with
    | .object o => if after.satSome obj o then [{ object := some o, source := some s, amount := n }] else []
    | .player p => if pl.any fun w => (after.players w).contains p then
        [{ player := some p, source := some s, amount := n }] else []
  | .attacksUnblocked f, .unblocked a _ => if after.sat f a then [{ object := some a }] else []
  | .dealsDamage src obj pl combat, .damaged s to n c =>
    if !(after.sat src s) || (combat.isSome && combat != some c) then [] else
    match to with
    | .object o => if after.satSome obj o then
        [{ object := some o, source := some s, amount := n
           player := some (after.controller o) }] else []
    | .player p => match pl with
      | some w => if (after.players w).contains p then
          [{ player := some p, source := some s, amount := n }] else []
      | none => []
  | .isDealtDamage obj pl combat, .damaged s to n c =>
    if combat.isSome && combat != some c then [] else
    match to with
    | .object o => if after.satSome obj o then
        [{ object := some o, source := some s, amount := n, player := some (after.controller o) }] else []
    | .player p => if pl.any fun w => (after.players w).contains p then
        [{ player := some p, source := some s, amount := n }] else []
  | .casts w f, .cast p o =>
    if (after.players w).contains p && after.sat f o then
      [{ object := some o, player := some p
         amount := (after.g.obj o).cast.manaSpent.length }] else []
  | .becomesTarget f w, .targeted (.object o) s =>
    if after.sat f o && (after.players w).contains (after.controller s) then
      [{ object := some o, source := some s, player := some (after.controller s) }] else []
  | .playerBecomesTarget w by_, .targeted (.player p) s =>
    if (after.players w).contains p && (after.players by_).contains (after.controller s) then
      [{ player := some p, source := some s }] else []
  | .gainsLife w, .gainedLife p n | .losesLife w, .lostLife p n =>
    if (after.players w).contains p then [{ player := some p, amount := n }] else []
  | .draws w, .drew p o =>
    if (after.players w).contains p then [{ player := some p, object := some o }] else []
  | .discards w f, .discarded p old new =>
    -- "when you discard this card" is an ability of the card where it ends up
    if (after.players w).contains p && (after.sat f old || f == .self && new == after.c.source) then
      [{ player := some p, object := some old, newObject := some new }] else []
  | .sacrifices w f, .sacrificed p old new =>
    if (before.players w).contains p && before.sat f old then
      [{ player := some p, object := some old, newObject := some new }] else []
  | .countersPut w k f, .countersPut p o k' _ n =>
    if (after.players w).contains p && (k.isNone || k == some k') && after.sat f o then
      [{ object := some o, player := some p, amount := n }] else []
  | .lastCounterRemoved k f, .countersRemoved o k' _ left =>
    if k == k' && left == 0 && before.sat f o then [{ object := some o }] else []
  | .taps f, .tapped o | .untaps f, .untapped o | .transforms f, .transformed o
  | .turnedFaceUp f, .turnedFaceUp o =>
    if after.sat f o then [{ object := some o }] else []
  | .begins s w, .began s' =>
    if s == s' && (after.players w).contains after.g.active then
      [{ player := some after.g.active }] else []
  | .scries w, .scried p | .surveils w, .surveiled p | .losesGame w, .lostGame p =>
    if (after.players w).contains p then [{ player := some p }] else []
  | .becomes tag f, .designated o tag' => if tag == tag' && after.sat f o then [{ object := some o }] else []
  | .cycles f, .cycled p o => if after.sat f o then [{ object := some o, player := some p }] else []
  | .playsLand w, .playedLand p o =>
    if (after.players w).contains p then [{ player := some p, object := some o }] else []
  | .unlocks right, .unlocked p o r _ =>
    if o == after.c.source && r == right then [{ object := some o, player := some p }] else []
  | .fullyUnlocks w, .unlocked p o _ full =>
    if full && (after.players w).contains p then [{ object := some o, player := some p }] else []
  | .mutates f, .mutated o => if after.sat f o then [{ object := some o }] else []
  | .commitsCrime w, .crime p =>
    if (after.players w).contains p then [{ player := some p }] else []
  | .expends w n, .spentOnSpells p old new =>
    if (after.players w).contains p && old < n && n ≤ new then [{ player := some p }] else []
  | .tapsForMana w f, .tappedForMana p o ms =>
    if (after.players w).contains p && after.sat f o then
      [{ object := some o, player := some p, amount := ms.length, mana := ms }] else []
  | .does w d f h, .did d' p what to n others =>
    let e := if d.looksBack then before else after
  if d == d' && (e.players w).contains p && what.elim (f == .any) (fun o => e.sat f o) &&
        to.elim (h == .any) (fun o => e.sat h o) then
      [{ object := what, source := to, player := some p, amount := n, others }] else []
  | .nthCounter k n f, .countersPut p o k' old m =>
    if k == k' && old < n && n ≤ old + m && after.sat f o then
      [{ object := some o, player := some p, amount := (n : Nat) }] else []
  | .becomesNight, .dayNight true | .becomesDay, .dayNight false => [{}]
  | .playerAttacksPlayer w v, .attacked p as =>
    if !(after.players w).contains p then [] else
    let hit := as.filterMap fun (_, d) => match d with
      | .player q => if (after.players v).contains q then some q else none
      | .object _ => none
    hit.eraseDups.map fun q => { player := some q, amount := hit.count q
                                 others := (as.filter (·.2 == .player q)).map (·.1) }
  | .attacksPlayerAlone f, .attacked _ as =>
    as.filterMap fun (o, d) => match d with
      | .player q => if after.sat f o && as.all (fun x => x.1 == o || x.2 != d) then
          some { object := some o, player := some q } else none
      | .object _ => none
  | .blocksNumber f c k, .blocks b as =>
    if c.holds as.length k && after.sat f b then
      [{ object := some b, amount := as.length, others := as }] else []
  | .blockedByNumber f c k, .blocked a bs =>
    if c.holds bs.length k && after.sat f a then
      [{ object := some a, amount := bs.length, others := bs }] else []
  | .chapter ns, .countersPut _ o .lore old n =>
    if o == after.c.source then
      -- with read ahead, only the chosen chapter triggers on the turn the Saga enters (702.155a)
      let exactly := (after.chars o).hasKeyword .readAhead && (after.g.obj o).arrivedTurn == after.g.turn
      (ns.filter fun i => (if exactly then i == old + n else old < i) && i ≤ old + n).map fun i => { object := some o, amount := (i : Nat) }
    else []
  | .either a b, fact => a.matches before after fact ++ b.matches before after fact
  | .oneOrMore t, fact | .perPlayer t, fact => t.matches before after fact
  | _, _ => []

/-- Whether an object fits a description, if there is one. -/
def satSome (e : Env) : Option Filter → ObjId → Bool
  | some f, o => e.sat f o
  | none, _ => false

/-- The objects a selection picks out. -/
def select (e : Env) : Sel → List ObjId
  | .ref r => e.refs r
  | .all z f => (e.visible z).filter fun o => e.sat f o
  | .union a b => (e.select a ++ e.select b).eraseDups
  | .only s f => (e.select s).filter fun o => e.sat f o
  | .topOfGraveyard w => (e.players w).flatMap fun p => (e.g.player p).graveyard.take 1
  | .past t => (e.g.memory.flatMap fun m =>
      let then_ := { e with was := m.was.get }
      (t.matches then_ then_ m.fact).filterMap fun ev => ev.newObject.or ev.object).eraseDups
  | .top w n => (e.players w).flatMap fun p => (e.g.player p).library.take (e.amount n).toNat

end

/-- Amounts that count things can't go below zero when used to do something (107.1b). -/
@[cr "107.1b"]
def nat (e : Env) (a : Amount) : Nat := (e.amount a).toNat

/-- The objects an instruction acts on: those picked out, wherever this effect has just moved them or paying
its costs moved them, as long as they still exist.  Cards that a player found outside the game are among
them (400.11b). -/
@[cr "608.2b" "400.7j" "400.11b"]
def acting (e : Env) (s : Sel) : List ObjId :=
  let now (o : ObjId) : ObjId := match e.c.cast.became.lookup o with
    | some n => if (e.g.obj n).zone.isPublic then e.follow n else o
    | none => e.follow o
  ((e.select s).map now).eraseDups.filter fun o =>
    (e.g.obj o).live || (e.g.player (e.g.obj o).owner).outside.contains o

end Env

end MTG
