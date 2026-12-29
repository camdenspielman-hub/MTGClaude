import MTG.Keywords

/-!
# Continuous effects (613)

`Game.view` computes the characteristics of every object from its copiable values by applying
continuous effects layer by layer.  Nothing is cached in the game itself: the view is recomputed
from scratch whenever it is needed, which is how rule 611.3a ("not locked in") is met.
-/

namespace MTG

/-- Layers 2–7 with their sublayers; layer 1 is `Obj.copiable`.  `rules` comes after all of them and
holds effects that don't change characteristics (613.11). -/
@[cr "613.1" "613.1a" "613.1b" "613.1c" "613.1d" "613.1e" "613.1f" "613.1g" "613.4" "613.4a" "613.4b"
     "613.4c" "613.4d" "613.11"]
inductive Layer where
  | control | text | types | colors
  /-- "can't have" an ability: decided before any ability is added or removed (113.11) -/
  | forbid
  | abilities
  /-- 7a: characteristic-defining abilities -/
  | ptDefine
  /-- 7b: set to a value -/
  | ptSet
  /-- 7c: modify without setting, including +1/+1 counters -/
  | ptModify
  /-- 7d -/
  | ptSwitch
  | rules
  deriving DecidableEq, Repr, Inhabited

def Layer.order : List Layer :=
  [.control, .text, .types, .colors, .forbid, .abilities, .ptDefine, .ptSet, .ptModify, .ptSwitch, .rules]

/-- The layer in which a change is made. -/
@[cr "613.1" "613.3"]
def Mod.layer (cda : Bool) : Mod → Layer
  | .control _ => .control
  | .name _ | .noManaCost | .reword _ | .rulesText _ | .fullText _ | .allNames _ => .text
  | .cantHave _ => .forbid
  | .keep _ => .rules
  | .addTypes _ | .setTypes _ | .removeTypes _ | .addSupertypes _ | .removeSupertypes _ | .addSubtypes _
  | .setSubtypes _ | .allCreatureTypes | .addChosenType | .loseCreatureTypes | .setLandType _ => .types
  | .setColors _ | .addColors _ | .isChosenColor => .colors
  | .addAbility _ | .activatedAbilitiesOf _ | .loseAllAbilities | .loseKeyword _ | .flashbackForManaCost
  | .beamUpForManaCost => .abilities
  | .setPT _ _ => if cda then .ptDefine else .ptSet
  | .modPT _ _ => .ptModify
  | .switchPT => .ptSwitch
  | .quality _ => .rules

/-- The intrinsic mana ability of a basic land type. -/
@[cr "305.6"]
def basicLandAbility (c : Color) : Ability :=
  .activated { cost := [.tap], body := Body.of (.addMana (.exactly [.color c])) }

/-- When a land's type is set, abilities from its rules text go away (305.7). -/
@[cr "205.1a" "305.7"]
def replaceSubtypes (c : Chars) (new : List Subtype) : Chars :=
  -- new subtypes replace the old ones from the same set
  let sameSet (a b : Subtype) : Bool := match a, b with
    | .artifact _, .artifact _ | .battle _, .battle _ | .creature _, .creature _
    | .enchantment _, .enchantment _ | .land _, .land _ | .planeswalker _, .planeswalker _
    | .spell _, .spell _ => true
    | _, _ => false
  { c with
    subtypes := c.subtypes.filter (fun s => !new.any (sameSet s)) ++ new
    everyCreatureType := c.everyCreatureType && !new.any fun | .creature _ => true | _ => false }

/-- Subtypes that no longer go with any of the object's card types disappear (205.1a). -/
@[cr "205.1a" "205.1b"]
def dropMisfits (c : Chars) : Chars :=
  { c with subtypes := c.subtypes.filter fun s => c.types.any s.fits }

/-- The faces and halves of a card, each as an object of its own whose characteristics can be looked at.
Half of a split card, or a flipped card, is described by that part alone; the back of a double-faced card
keeps the mana value of its front. -/
@[cr "201.4b" "201.4c" "201.4d" "201.4e" "201.4f"]
def Card.parts (c : Card) : List Obj :=
  let whole : Obj := { id := 0, owner := 0, controller := 0, zone := .outside, card := c }
  match c.back with
  | none => [whole]
  | some b => match c.layout with
    | .transforming | .modalDoubleFaced | .meld => [whole, { whole with back := true }]
    | .flip => [{ whole with copyOf := some c.front }, { whole with copyOf := some { b with manaCost := c.front.manaCost } }]
    | _ => [{ whole with copyOf := some c.front }, { whole with copyOf := some b }]

/-- The cards an effect may ask for by name. -/
@[cr "108.1" "201.4"]
def Game.knownCards (g : Game) : List Card :=
  if !g.oracle.isEmpty then g.oracle else
  (g.objs.toList.filter fun ob => ob.kind == .card).map (·.card)

/-- The names of cards with stated characteristics: any face or half may be named. -/
@[cr "201.4" "201.4a"]
def Game.cardNames (g : Game) (e : Env) (f : Filter) : List String :=
  let parts := g.knownCards.flatMap Card.parts
  let fits (ob : Obj) : Bool :=
    let id := g.objs.size
    let g' := { g with objs := g.objs.push { ob with id } }
    ({ e with g := g', v := { map := e.v.map.erase id } } : Env).sat f id
  ((parts.filter fun ob => ob.copiable.name != "" && (f == .any || fits ob)).map (·.copiable.name)).eraseDups

/-! ## Abilities in effect -/

/-- "When the last defense counter is removed from this permanent, exile it, then you may cast it
transformed without paying its mana cost." -/
@[cr "310.12b"]
def siegeAbility : Ability :=
  let e : Effect := .seq (.exile (.ref .self)) (.castFree (.ref .it) 1 { cost := .free, back := true })
  .triggered { event := .lastCounterRemoved .defense .self, body := Body.of e }

/-- An ability, and the text that it stands for if it's a keyword. -/
@[cr "702.1"]
def AbilityInst.expanded (a : AbilityInst) : List AbilityInst := match a.ability with
  | .keyword k => a :: k.expand.zipIdx.map fun (b, j) =>
      { a with ability := b, key.index := 1000 + a.key.index * 20 + j }
  | _ => [a]

/-- All abilities of an object: those in its text or granted to it, the text that its keywords stand
for, and the mana abilities that come with basic land types. -/
@[cr "113.3" "305.6" "702.1"]
def Chars.allAbilities (c : Chars) (o : ObjId) : List AbilityInst :=
  let expanded := c.abilities.flatMap (·.expanded)
  -- those abilities come from layer 4, so an effect in layer 6 takes them away too
  if c.lostAbilities then expanded else
  let defeated : List AbilityInst := if !c.hasSubtype (.battle .siege) then [] else
    [{ ability := siegeAbility, key := { obj := o, index := 600 } }]
  let intrinsic := if !c.isLand then [] else c.subtypes.zipIdx.filterMap fun
    | (.land t, i) => t.basicColor?.map fun col =>
        { ability := basicLandAbility col, key := { obj := o, index := 500 + i } }
    | _ => none
  expanded ++ intrinsic ++ defeated

/-- Apply one change to one object.  `tag` numbers the abilities that the effect grants. -/
@[cr "613.1" "205.1a" "205.1b" "613.4b" "613.4c" "613.4d" "105.3" "113.10" "113.10b" "113.11" "612.5" "612.6" "612.7" "707.9d"]
def Mod.apply (e : Env) (src : ObjId) (tag : Nat) (o : ObjId) (c : Chars) : Mod → Chars :=
  -- text that comes from another object is the object's own text (612.5, 612.6)
  let textFrom (as : List Ability) : List AbilityInst := as.zipIdx.map fun (a, i) =>
    { ability := a, key := { obj := o, granter := src + 1, index := 4000000 + tag * 100 + i } }
  fun
  | .control w => { c with controller := (e.player? w).getD c.controller }
  | .name s => { c with name := s, moreNames := [] }
  | .reword r => { c with
      subtypes := c.subtypes.map r.onSubtype
      abilities := c.abilities.map fun a => { a with ability := a.ability.reword r } }
  | .rulesText as => { c with abilities := textFrom as }
  | .fullText s => match (e.select s).head? with
    | none => c
    | some x =>
      let b := (e.g.current x).baseChars
      { b with
        controller := c.controller, textPT := some (b.power, b.toughness), qualities := c.qualities
        abilities := textFrom (b.abilities.map (·.ability)) }
  | .allNames f => { c with moreNames := c.moreNames ++ (e.g.cardNames e f) }
  | .cantHave k => { c with
      forbidden := k :: c.forbidden
      abilities := c.abilities.filter fun a => match a.ability with
        | .keyword k' => k'.kind != k
        | _ => true }
  | .addTypes ts => { c with types := c.types ++ ts.filter (!c.types.contains ·) }
  | .setTypes ts => dropMisfits { c with types := ts }
  | .removeTypes ts => dropMisfits { c with types := c.types.filter (!ts.contains ·) }
  | .noManaCost => { c with manaCost := none }
  | .addSupertypes ts => { c with supertypes := c.supertypes ++ ts.filter (!c.supertypes.contains ·) }
  | .removeSupertypes ts => { c with supertypes := c.supertypes.filter (!ts.contains ·) }
  | .addSubtypes ts => { c with subtypes := c.subtypes ++ ts.filter (!c.subtypes.contains ·) }
  | .setSubtypes ts => replaceSubtypes c ts
  | .allCreatureTypes => { c with everyCreatureType := true }
  | .loseCreatureTypes => { c with
      subtypes := c.subtypes.filter fun | .creature _ => false | _ => true
      everyCreatureType := false }
  | .addChosenType => match (e.g.obj src).chosenType with
    | some t => { c with subtypes := c.subtypes ++ [.creature t] }
    | none => c
  | .setLandType t => { replaceSubtypes c [.land t] with abilities := [] }
  | .setColors cs => { c with colors := cs }
  | .isChosenColor => match (e.g.obj src).chosenColor with
    | some k => { c with colors := [k] }
    | none => c
  | .addColors cs => { c with colors := Color.all.filter fun k => c.colors.contains k || cs.contains k }
  | .addAbility a =>
    let key : AbilityKey := { obj := o, granter := src + 1, index := tag }
    if (match a with | .keyword k => c.forbidden.contains k.kind | _ => false) then c else
    { c with abilities := c.abilities ++ [{ ability := a, key, granter := some src }] }
  | .activatedAbilitiesOf s => { c with abilities := c.abilities ++ (e.select s).flatMap fun x =>
      ((e.chars x).allAbilities x).filterMap fun a => match a.ability with
        -- in the ability, "this" is now the object that has it
        | .activated _ => some { ability := a.ability
                                 key := { obj := o, granter := src + 1
                                          index := 10000000 + (tag + x * 1000) * 100000 + a.key.index } }
        | _ => none }
  | .loseAllAbilities => { c with abilities := [], lostAbilities := true }
  | .loseKeyword k => { c with abilities := c.abilities.filter fun a => match a.ability with
      | .keyword k' => k'.kind != k
      | _ => true }
  | .flashbackForManaCost => match c.manaCost with
    | some m =>
      let key : AbilityKey := { obj := o, granter := src + 1, index := tag }
      let kw : Keyword := { kind := .flashback, cost := [.mana m] }
      { c with abilities := c.abilities ++ [{ ability := .keyword kw, key, granter := some src }] }
    | none => c
  | .beamUpForManaCost => match c.manaCost with
    | some m =>
      let key : AbilityKey := { obj := o, granter := src + 1, index := tag }
      let kw : Keyword := { kind := .beamMeUp, cost := [.mana m], quality := ~~~(.is .granter) }
      { c with abilities := c.abilities ++ [{ ability := .keyword kw, key, granter := some src }] }
    | none => c
  | .setPT p t =>
    let p' := (p.map e.amount).orElse fun _ => c.power
    let t' := (t.map e.amount).orElse fun _ => c.toughness
    { c with power := p', toughness := t', basePower := p', baseToughness := t' }
  | .modPT p t => { c with power := c.power.map (· + e.amount p)
                           toughness := c.toughness.map (· + e.amount t) }
  | .switchPT => { c with power := c.toughness, toughness := c.power }
  | .keep _ => c
  | .quality q => { c with qualities := c.qualities ++ [(q, src)] }

/-! ## Exceptions to copying -/

/-- What an ability that defines characteristics can define. -/
inductive Defined
  | creatureTypes | colors | powerToughness
  deriving BEq

/-- Without the abilities that define these characteristics.  When a copy gets its own values for them, those
abilities aren't copied (707.9d). -/
@[cr "707.9d"]
def Face.undefining (f : Face) (d : Defined) : Face :=
  let about : Mod → Bool
    | .addSubtypes _ | .setSubtypes _ | .allCreatureTypes => d == .creatureTypes
    | .setColors _ | .addColors _ => d == .colors
    | .setPT _ _ => d == .powerToughness
    | _ => false
  { f with abilities := f.abilities.filter fun
    | .keyword k => !(k.kind == .changeling && d == .creatureTypes || k.kind == .devoid && d == .colors)
    | .static (.defines ms) .. => !ms.any about
    | _ => true }

/-- "… except it has haste and its name is …": changes that become part of the copiable values of a
copy.  Only changes that make sense there have an effect. -/
@[cr "707.9" "707.9a" "707.9b" "707.9c" "707.9d"]
def Face.except (f : Face) (ms : List Mod) (original : Face := {}) : Face :=
  ms.foldl (init := f) fun f m => match m with
    | .keep .colors => { f.undefining .colors with colorsAre := some original.colors }
    | .keep .name => { f with name := original.name }
    | .keep .powerToughness => { f.undefining .powerToughness with power := original.power, toughness := original.toughness }
    | .keep .types => { f.undefining .creatureTypes with line := original.line }
    | .keep .abilities => { f with abilities := original.abilities }
    | .keep .manaCost => { f with manaCost := original.manaCost, colorsAre := some f.colors }
    | .name s => { f with name := s }
    | .addTypes ts => { f with line.types := f.line.types ++ ts.filter (!f.line.types.contains ·) }
    | .setTypes ts => { f with line.types := ts }
    | .addSupertypes ts =>
      { f with line.supertypes := f.line.supertypes ++ ts.filter (!f.line.supertypes.contains ·) }
    | .removeSupertypes ts =>
      { f with line.supertypes := f.line.supertypes.filter (!ts.contains ·) }
    | .addSubtypes ts =>
      { f with line.subtypes := f.line.subtypes ++ ts.filter (!f.line.subtypes.contains ·) }
    | .setSubtypes ts => { f.undefining .creatureTypes with line.subtypes := ts }
    | .removeTypes ts => { f with line.types := f.line.types.filter (!ts.contains ·) }
    | .noManaCost => { f with manaCost := none }
    | .setColors cs => { f.undefining .colors with colorsAre := some cs }
    | .addAbility a => { f with abilities := f.abilities ++ [a] }
    | .loseAllAbilities => { f with abilities := [] }
    | .setPT p t =>
      let lit : Option Amount → Option Int → Option Int
        | some (.lit n), _ => some n
        | _, old => old
      { f.undefining .powerToughness with power := lit p f.power, toughness := lit t f.toughness }
    | _ => f

/-- The point of view of one of an object's abilities. -/
@[cr "109.5" "113.8" "400.7d"]
def ctxFor (g : Game) (controller : PlayerId) (o : ObjId) (granter : Option ObjId := none) : Ctx :=
  { you := controller, source := o, granter, cast := (g.obj o).cast }

/-! ## Effects while they are being applied -/

/-- A continuous effect together with what it applies to at the moment. -/
structure LiveEffect where
  /-- which static ability (object, granter, index) or which lasting effect this is -/
  id : Nat × Nat × Nat
  src : ObjId
  timestamp : Nat
  cda : Bool := false
  objs : List ObjId
  mods : List Mod
  c : Ctx
  deriving Inhabited

/-- Whether a filter asks about something that changes in the same layer or a later one; only then
can the order of effects within a layer matter (613.8). -/
def Filter.asksAbout (p : Filter → Bool) : Filter → Bool
  | .and a b | .or a b => a.asksAbout p || b.asksAbout p
  | .not a => a.asksAbout p
  | f => p f

private def isStat : Stat → Bool
  | .manaValue | .loyalty => false
  | _ => true

mutual
/-- Does this text ask for a power or toughness? -/
def Amount.readsPT : Amount → Bool
  | .count s | .differentNames s | .colorsOf s | .cardTypesOf s | .creatureTypes s | .symbols _ s => s.readsPT
  | .different st s => isStat st || s.readsPT
  | .greatest s _ | .least s _ | .total s _ | .stat s _ => isStat s
  | .add a b | .sub a b | .mul a b | .difference a b => a.readsPT || b.readsPT
  | .half _ a | .per _ a => a.readsPT
  | .ite c a b => c.readsPT || a.readsPT || b.readsPT
  | _ => false
def Cond.readsPT : Cond → Bool
  | .not c => c.readsPT
  | .and a b | .or a b => a.readsPT || b.readsPT
  | .cmp a _ b => a.readsPT || b.readsPT
  | .isA _ f => f.readsPT
  | .shareCardType s => s.readsPT
  | _ => false
def Filter.readsPT : Filter → Bool
  | .and a b | .or a b => a.readsPT || b.readsPT
  | .not a => a.readsPT
  | .stat s _ _ => isStat s
  | .among s => s.readsPT
  | .fromSource f | .hasAttached f => f.readsPT
  | _ => false
def Sel.readsPT : Sel → Bool
  | .ref _ | .topOfGraveyard _ | .past _ => false
  | .all _ f => f.readsPT
  | .union a b => a.readsPT || b.readsPT
  | .only s f => s.readsPT || f.readsPT
  | .top _ n => n.readsPT
end

/-- The changes made by a static ability, if it is one that changes characteristics. -/
def Static.mods? : Static → Option (List Mod)
  | .modify _ ms | .modifySelf ms | .modifyAttached ms | .modifyIn _ _ ms | .defines ms => some ms
  | _ => none

namespace Game

/-- Has this object an ability that defines its characteristics wherever it is (604.3)? -/
def _root_.MTG.Obj.definesItself (o : Obj) : Bool := o.card.front.abilities.any fun
  | .keyword k => k.kind == .changeling || k.kind == .devoid
  | .static (.defines _) .. => true
  | _ => false

/-- Zones whose objects are included in the view.  Most cards in libraries and outside the game are left out,
because nothing changes their printed characteristics. -/
@[cr "604.3" "604.3a"]
def viewScope (g : Game) : List ObjId :=
  g.battlefield ++ g.stack ++ g.command ++ g.exile ++ g.zone .graveyard ++ g.zone .hand ++
    g.players.toList.flatMap fun p => (p.library ++ p.outside).filter fun o => (g.obj o).definesItself

def startView (g : Game) : View :=
  let copies := g.copying
  { map := g.viewScope.foldl (init := {}) fun m o =>
      let ob := g.obj o
      let ob := if copies.isEmpty then ob else match copies.reverse.lookup o with
        | some f => { ob with copyOf := some f }
        | none => ob
      m.insert o ob.baseChars }

/-- The static abilities of a certain kind that are functioning now, seen from their sources (113.6, 604.2).
`scope` is `g.viewScope`, worked out only once by a caller that asks more than once. -/
@[cr "113.6" "113.6a" "113.6b" "604.1" "604.2" "604.3" "611.3a" "611.3b"]
def staticsThat (g : Game) (v : View) (scope : List ObjId) (keep : Static → Bool) : List (AbilityInst × Ctx × Static) :=
  let lasting := g.lasting.filterMap fun l => match l.kind with
    | .rule s => if !keep s then none else
        some ({ ability := .static s, key := { obj := l.ctx.source, index := 200000 + l.id },
                         since := l.timestamp }, l.ctx, s)
    | _ => none
  lasting ++ scope.flatMap fun o =>
    let ob := g.obj o
    if ob.phasedOut then [] else
    let c := (v.map[o]?).getD ob.baseChars
    -- the abilities that come with a card type aren't static, so they needn't be looked at here
    c.abilities.flatMap fun a => if a.ability matches .activated _ | .triggered _ | .spell _ then [] else
      a.expanded.filterMap fun a => match a.ability with
        | .static s cond zones =>
          if !keep s then none else
          let ctx := ctxFor g c.controller o a.granter
          if (zones.contains ob.zone || s matches .defines _) && ({ g, v, c := ctx } : Env).cond cond then some (a, ctx, s)
          else none
        | _ => none

/-- Every static ability that is functioning now. -/
def statics (g : Game) (v : View) : List (AbilityInst × Ctx × Static) := g.staticsThat v g.viewScope fun _ => true

/-- Continuous effects from static abilities that change something in this layer, with the objects each applies
to right now. -/
@[cr "611.3" "613.6" "604.3" "613.7a"]
def staticEffects (g : Game) (scope : List ObjId) (ly : Layer) (v : View) : List LiveEffect :=
  let inLayer (s : Static) : Bool := (s.mods?.getD []).any fun m => m.layer (s matches .defines _) == ly
  (g.staticsThat v scope inLayer).filterMap fun (a, c, s) =>
    let e : Env := { g, v, c }
    let o := a.key.obj
    let mk (objs : List ObjId) (mods : List Mod) (cda := false) : Option LiveEffect :=
      if objs.isEmpty then none else some
        { id := (o + 1, a.key.granter, a.key.index), src := o
          -- an ability that was granted later than the object arrived counts from then (613.7a)
          timestamp := max (g.obj o).timestamp a.since
          cda, objs, mods, c }
    match s with
    | .modify f ms => mk ((e.visible .battlefield).filter (e.sat f)) ms
    | .modifyIn z f ms => mk ((e.visible z).filter (e.sat f)) ms
    | .modifySelf ms => mk [o] ms
    | .modifyAttached ms =>
      mk ((e.refs .attached).filter fun a => (g.obj a).live) ms
    | .defines ms => mk [o] ms true
    | _ => none

/-- Keyword counters give their ability in layer 6, with the time when the last one was put there. -/
@[cr "122.1b" "613.7c"]
def counterEffects (g : Game) : List LiveEffect :=
  g.battlefield.flatMap fun o =>
    let ob := g.obj o
    ob.counters.zipIdx.filterMap fun ((k, _), i) => match k with
      | .keyword kind => some
        { id := (0, o + 1, 900 + i), src := o, timestamp := (ob.counterTimes.lookup k).getD ob.timestamp
          objs := [o], mods := [.addAbility (.keyword { kind })], c := ctxFor g ob.controller o }
      | _ => none

/-- Continuous effects from resolved spells and abilities.  What they apply to was fixed when they
began (611.2c). -/
@[cr "611.2" "611.2c" "613.7b"]
def lastingEffects (g : Game) : List LiveEffect :=
  g.lasting.filterMap fun l => match l.kind with
    | .modify objs mods =>
      let objs := objs.filter fun o => (g.obj o).live
      if objs.isEmpty then none else some
        { id := (0, 0, l.id), src := l.ctx.source, timestamp := l.timestamp, objs, mods, c := l.ctx }
    | _ => none

end Game

/-! ## The layer algorithm -/

structure LayerState where
  v : View
  /-- effects that have started to apply, with the objects they apply to from then on (613.6) -/
  started : List LiveEffect := []

/-- Apply the parts of an effect that belong in a layer. -/
@[cr "613.6"]
def LiveEffect.applyIn (l : LiveEffect) (g : Game) (ly : Layer) (v : View) : View :=
  l.objs.foldl (init := v) fun v' o =>
    match v'.map[o]? with
    | none => v'
    | some c =>
      let env : Env := { g, v, c := { l.c with current := some o } }
      let base := if l.id.1 == 0 then 100000 + l.id.2.2 * 16 else l.id.2.2 * 16
      let c' := l.mods.zipIdx.foldl (init := c) fun c (m, i) =>
        if m.layer l.cda != ly then c else
        let c := m.apply env l.src (base + i) o c
        if m matches .addAbility _ then { c with abilities := c.abilities.map fun a =>
          if a.granter.isSome && a.since == 0 then { a with since := l.timestamp } else a } else c
      { map := v'.map.insert o c' }

/-- Whether applying `b` first would change whether `a` exists or what it applies to (613.8a). -/
@[cr "613.8" "613.8a"]
def dependsOn (g : Game) (scope : List ObjId) (ly : Layer) (v : View) (a b : LiveEffect) : Bool :=
  if a.id == b.id || a.id.1 == 0 || a.cda != b.cda then false else
  let after := g.staticEffects scope ly (b.applyIn g ly v)
  match after.find? (·.id == a.id) with
  | none => true
  | some a' => a'.objs != a.objs

/-- Could effects in this layer depend on one another at all?  Checking this first avoids running the
simulation in `dependsOn` when it can't make a difference. -/
def Layer.mayInteract (ly : Layer) (es : List LiveEffect) : Bool :=
  match ly with
  | .control | .types | .colors => true
  | .abilities => es.any fun e => e.mods.any fun
    | .loseAllAbilities | .loseKeyword _ => true
    | _ => false
  | _ => false

/-- The effect to apply next: characteristic-defining abilities first, then by timestamp, except that
an effect waits for the ones it depends on.  A loop of dependencies is broken by timestamp. -/
@[cr "613.3" "613.7" "613.8b" "613.8c"]
def nextEffect (g : Game) (scope : List ObjId) (ly : Layer) (v : View) (es : List LiveEffect) : Option LiveEffect :=
  let sorted := es.mergeSort fun a b =>
    (a.cda && !b.cda) || (a.cda == b.cda && a.timestamp ≤ b.timestamp)
  if es.length ≤ 1 || !ly.mayInteract es then sorted.head? else
  (sorted.find? fun a => !(es.any fun b => dependsOn g scope ly v a b)).orElse fun _ => sorted.head?

/-- Apply all effects of one layer.  After each one the list of effects is looked at again, because
abilities may have appeared or disappeared (613.8c).  `scope` is `g.viewScope`, `others` are the effects that
don't come from static abilities, and `fuel` bounds the number of effects. -/
@[cr "613.6" "613.8c"]
def runLayer (g : Game) (scope : List ObjId) (others : List LiveEffect) (ly : Layer) : Nat → List (Nat × Nat × Nat) → LayerState → LayerState
  | 0, _, s => s
  | fuel + 1, done, s =>
    let hasPart (e : LiveEffect) := e.mods.any fun m => m.layer e.cda == ly
    let fresh := (g.staticEffects scope ly s.v ++ others).filter fun e => !s.started.any (·.id == e.id)
    let todo := (s.started ++ fresh).filter fun e => hasPart e && !done.contains e.id
    match nextEffect g scope ly s.v todo with
    | none => s
    | some e =>
      -- effects that can't influence each other are applied together
      if todo.length > 1 && !ly.mayInteract todo && ly != .abilities then
        let sorted := todo.mergeSort fun a b =>
          (a.cda && !b.cda) || (a.cda == b.cda && a.timestamp ≤ b.timestamp)
        { v := sorted.foldl (fun v e => e.applyIn g ly v) s.v
          started := s.started ++ todo.filter fun e => !s.started.any (·.id == e.id) }
      else
        let started := if s.started.any (·.id == e.id) then s.started else s.started ++ [e]
        runLayer g scope others ly fuel (e.id :: done) { v := e.applyIn g ly s.v, started }

/-- Counters change characteristics in layer 7c.  For keyword counters see `counterEffects`. -/
@[cr "122.1a" "122.1j" "613.4c" "613.1f"]
def applyCounters (g : Game) (ly : Layer) (v : View) : View :=
  g.battlefield.foldl (init := v) fun v o =>
    let cs := (g.obj o).counters
    if cs.isEmpty then v else
    let hone := (g.obj o).counter .hone
    -- hone counters on an Equipment help the creature it's attached to (122.1j)
    let v := match ly, (g.obj o).attachedTo with
      | .ptModify, some (.object a) => match hone, v.map[a]? with
        | 0, _ | _, none => v
        | n, some c => { map := v.map.insert a { c with power := c.power.map (· + (n : Int)) } }
      | _, _ => v
    match v.map[o]? with
    | none => v
    | some c =>
      let c' := cs.foldl (init := c) fun c (k, n) => match ly, k with
        | .ptModify, .pt p t => { c with power := c.power.map (· + p * n)
                                         toughness := c.toughness.map (· + t * n) }
        | _, _ => c
      { map := v.map.insert o c' }

/-- One pass through all layers. -/
@[cr "613.1" "613.5" "208.3" "208.3a"]
def runLayers (g : Game) (start : View) (base : View) : View :=
  let scope := g.viewScope
  let others := g.counterEffects ++ g.lastingEffects
  let last := Layer.order.foldl (init := ({ v := start, started := [] } : LayerState)) fun s ly =>
    -- power and toughness are reset to their base values as layer 7 begins; see `Game.view`
    let s := if ly == .ptDefine then
        { s with v := { map := s.v.map.fold (init := {}) fun m o c =>
          match base.map[o]? with
          | some b =>
            let (p, t) := c.textPT.getD (b.power, b.toughness)
            m.insert o { c with power := p, toughness := t, basePower := p, baseToughness := t }
          | none => m.insert o c } }
      else s
    let s := { s with v := applyCounters g ly s.v }
    let total := 1 + g.lasting.length + 4 * g.objs.size
    runLayer g scope others ly total [] s
  -- a noncreature permanent has no power or toughness (208.3)
  g.battlefield.foldl (init := last.v) fun v o => match v.map[o]? with
    | some c => if c.isCreature || c.power.isNone && c.toughness.isNone then v else
        { map := v.map.insert o { c with power := none, toughness := none
                                         basePower := none, baseToughness := none } }
    | none => v

namespace Game

/-- The characteristics of every visible object, after all continuous effects.

An effect in layers 2–6 may ask for a power or toughness ("as long as you control a creature with
power 4 or greater"), which is only known after layer 7.  The rules don't say which value it sees.
We use the final one: a first pass computes powers and toughnesses, and a second pass uses them. -/
@[cr "613.1" "613.5" "611.3a"]
def view (g : Game) : View :=
  let base := g.startView
  let first := runLayers g base base
  let asks := (g.statics base).any fun (a, _, s) =>
    (match a.ability with | .static _ c _ => c.readsPT | _ => false) ||
    match s with
    | .modify f _ | .modifyIn _ f _ => f.readsPT
    | _ => false
  if !asks then first else
  let seeded : View := { map := base.map.fold (init := {}) fun m o c =>
    match first.map[o]? with
    | some f => m.insert o { c with power := f.power, toughness := f.toughness }
    | none => m.insert o c }
  runLayers g seeded base

/-- The game seen by nobody in particular, for questions about characteristics only. -/
def env (g : Game) : Env := { g, v := g.view, c := { you := g.active, source := g.objs.size } }

end Game

namespace Env

def withCtx (e : Env) (c : Ctx) : Env := { e with c }

/-- The point of view of an object's own abilities. -/
def ofObj (e : Env) (o : ObjId) (granter : Option ObjId := none) : Env :=
  { e with c := ctxFor e.g (e.controller o) o granter }

def abilities (e : Env) (o : ObjId) : List AbilityInst := (e.chars o).allAbilities o

/-- Can this phased-out permanent phase in? -/
@[cr "702.26c" "101.2"]
def canPhaseIn (e : Env) (o : ObjId) : Bool :=
  !(e.g.statics e.v).any fun (_, c, s) => match s with
    | .cantPhaseIn f => (e.withCtx c).sat f o
    | _ => false

/-- Statements about players that are true now. -/
@[cr "613.10" "613.11" "113.1b" "116.2d"]
def playerQualities (e : Env) (p : PlayerId) : List (PlayerQuality × Ctx) :=
  let fromStatics := (e.g.statics e.v).filterMap fun (_, c, s) => match s with
    | .player w q => if ((e.withCtx c).players w).contains p then some (q, c) else none
    | .ignorable _ w q => if ((e.withCtx c).players w).contains p && !e.g.ignoring.contains (p, c.source)
        then some (q, c) else none
    | _ => none
  let fromLasting := e.g.lasting.filterMap fun l => match l.kind with
    | .player ps q => if ps.contains p then some (q, l.ctx) else none
    | _ => none
  fromStatics ++ fromLasting

def playerHas (e : Env) (p : PlayerId) (q : PlayerQuality) : Bool :=
  (e.playerQualities p).any (·.1 == q)

end Env

end MTG
