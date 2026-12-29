import MTG.Events

/-!
# Casting spells, activating abilities, paying costs

Rules 118, 601, 602, 605, 606, and 115 for targets.  Every procedure here may stop with `illegal`, in
which case `M.attempt` puts the game back exactly as it was (734.1).
-/

namespace MTG

open M

/-! ## Targets -/

/-- Can `src`, controlled by `who`, target this?  Checks the description and also hexproof, shroud and
protection.  `about` is the object whose characteristics count: the spell itself, or the source of the
ability. -/
@[cr "115.1" "115.2" "115.4" "115.5" "115.7" "702.11b" "702.11c" "702.11d" "702.16b" "702.18a"
     "601.2c"]
def Env.canTarget (e : Env) (src about : ObjId) (spec : TargetSpec) (t : Target) : Bool :=
  let who := e.c.you
  match t with
  | .object o =>
    match spec.filter with
    | none => false
    | some f =>
      let ob := e.g.obj o
      let c := e.chars o
      let onField := ob.zone == .battlefield
      let hexed := c.controller != who && c.keywords.any fun k =>
        k.kind == .hexproof && (e.ofObj o).sat k.quality about
      ob.live && !ob.phasedOut && (ob.zone == spec.zone || spec.orSpell && ob.zone == .stack || spec.alsoIn.contains ob.zone) && o != src &&
        e.sat f o &&
        !(onField && (hexed || c.hasKeyword .shroud || e.protectedFrom t about ||
          c.qualities.any fun (q, s) => match q with
            | .cantBeTargetedBy f => (e.ofObj s).sat f src
            | _ => false))
  | .player p =>
    match spec.players with
    | none => false
    | some w =>
      let qs := e.playerQualities p
      !(e.g.player p).lost && (e.players w).contains p &&
        !(qs.any fun (q, _) => q == .shroud || (q == .hexproof && p != who)) &&
        !e.protectedFrom t about

def Env.legalTargets (e : Env) (src about : ObjId) (spec : TargetSpec) : List Target :=
  (if spec.players.isSome then e.g.apnap.map Target.player else []) ++
  (if spec.filter.isSome then (e.visible spec.zone ++ (if spec.orSpell then e.g.stack else []) ++
      (spec.alsoIn.filter (· != spec.zone)).flatMap e.visible).map Target.object
    else [])
  |>.filter (e.canTarget src about spec)

/-- Would adding `t` to the targets already chosen break a condition on the group? -/
@[cr "601.2c" "115.3"]
def Env.compatible (e : Env) (spec : TargetSpec) (chosen : List Target) (t : Target) : Bool :=
  !chosen.contains t &&
  (!spec.differentControllers || chosen.all fun a => match a, t with
    | .object a, .object b => e.controller a != e.controller b
    | _, _ => true) &&
  (!spec.singleOwner || chosen.all fun a => match a, t with
    | .object a, .object b => (e.g.obj a).owner == (e.g.obj b).owner
    | _, _ => true) &&
  (!spec.sharingType || chosen.all fun a => match a, t with
    | .object a, .object b => (e.chars a).sharesCreatureType (e.chars b)
    | _, _ => true) &&
  (!spec.sharingCardType || chosen.all fun a => match a, t with
    | .object a, .object b => (e.chars a).types.any (e.chars b).types.contains
    | _, _ => true) &&
  (match spec.totalAtMost with
    | none => true
    | some (st, n) => (chosen ++ [t]).foldl (init := (0 : Int)) (fun k t => match t with
        | .object o => k + (e.readStat st o).getD 0
        | .player _ => k) ≤ e.amount n)

/-- Do the targets have to go together in some way? -/
def TargetSpec.grouped (spec : TargetSpec) : Bool :=
  spec.differentControllers || spec.singleOwner || spec.sharingType || spec.sharingCardType ||
    spec.totalAtMost.isSome

/-- Who makes a choice that the text gives to somebody else.  If several players could, the controller
says who does. -/
@[cr "601.7" "601.7a" "602.3" "602.3a" "700.2e" "800.4g"]
def chooserFor (src : ObjId) (c : Ctx) : Option Who → M PlayerId
  | none => return c.you
  | some w => do
    let ps := ((← get).env.withCtx c).players w
    return (← chooseOne c.you (.choose src) (ps.map fun p => (.player p, p))).getD c.you

/-- Choose targets for one instance of the word "target". `none` if there aren't enough. -/
@[cr "601.2c" "115.1" "115.3" "115.6" "603.3d"]
def chooseTargets (src about : ObjId) (slot : Nat) (spec : TargetSpec) (c : Ctx) (by_ : PlayerId := c.you) :
    M (Option (List Target)) := do
  let e := (← get).env.withCtx c
  let opts := (e.legalTargets src about spec).filter fun t =>
    !spec.distinct || !c.targets.any (·.contains t)
  let lo := e.nat spec.lo
  let hi := e.nat spec.hi
  if opts.length < lo then return none
  let ask (opts : List Target) (lo hi : Nat) :=
    choose by_ (.target src slot) (opts.map fun t => (t.choice, t)) lo hi
  if !spec.grouped then return some (← ask opts lo hi)
  -- pick one at a time, so that each choice respects the earlier ones and leaves enough for the next
  let mut chosen : List Target := []
  for i in List.range (min hi opts.length) do
    let rest := opts.filter fun t => e.compatible spec chosen t &&
      (i + 1 ≥ lo || opts.any (e.compatible spec (chosen ++ [t])))
    let more ← ask rest (if i < lo then 1 else 0) 1
    if more.isEmpty then break
    chosen := chosen ++ more
  return if chosen.length < lo then none else some chosen

/-- Divide a number among targets, at least 1 to each (601.2d). -/
@[cr "601.2d" "115.7f"]
def divideAmong (who : PlayerId) (src : ObjId) (total : Nat) : List Target → M (List Nat)
  | [] => return []
  | [_] => return [total]
  | t :: ts => do
    let n ← number who (.divide src t) 1 (total - ts.length)
    return n :: (← divideAmong who src (total - n) ts)

/-- Choose all targets of one mode: first those that the controller chooses (601.7b). -/
@[cr "601.2c" "601.2d" "601.7b" "602.3b"]
def chooseModeTargets (src about : ObjId) (i : Nat) (m : Mode) (c : Ctx) :
    M (Option ModeChoice) := do
  let mut targets : List (List Target) := m.targets.map fun _ => []
  let mut division : List (List Nat) := m.targets.map fun _ => []
  let specs := m.targets.zipIdx
  for (spec, slot) in specs.filter (·.1.chooser.isNone) ++ specs.filter (·.1.chooser.isSome) do
    let by_ ← chooserFor src { c with targets } spec.chooser
    let some ts ← chooseTargets src about slot spec { c with targets } by_ | return none
    let ds ← match spec.divide with
      | none => pure []
      | some n =>
        let total := ((← get).env.withCtx c).nat n
        if ts.length > total then return none
        divideAmong c.you src total ts
    targets := targets.set slot ts
    division := division.set slot ds
  return some { index := i, targets, division }

/-- Are there enough legal targets for this mode?  Targets described in terms of earlier targets are
assumed to exist. -/
@[cr "601.2c" "603.3d" "700.2a" "700.2b"]
def Env.modeFeasible (e : Env) (src about : ObjId) (m : Mode) : Bool :=
  e.cond m.cond && m.targets.all fun spec =>
    let lo := e.nat spec.lo
    let legal := e.legalTargets src about spec
    lo == 0 || legal.length ≥ lo && (!spec.grouped || (if lo == 1 then legal.any (e.compatible spec []) else
        legal.any fun t => legal.any (e.compatible spec [t]))) ||
      (spec.filter.map (·.asksAbout fun | .attachedTo (.target _) => true | _ => false)).getD false

/-- Choose modes (601.2b, 700.2).  `none` if not enough modes can be chosen. -/
@[cr "107.18" "700.2e" "700.2i" "601.2b" "603.3c" "700.2" "700.2a" "700.2b" "700.2d" "702.42a" "702.42b"]
def chooseModes (src about : ObjId) (key : AbilityKey) (b : Body) (c : Ctx) : M (Option (List Nat)) := do
  let e := (← get).env.withCtx c
  if !b.modal then
    return if b.modes.all (e.modeFeasible src about) then
      some (List.range b.modes.length) else none
  let used := (e.g.obj key.obj).usedModes
  let ok := (List.range b.modes.length).filter fun i =>
    (b.modes[i]?.map (e.modeFeasible src about)).getD false
      && !(b.unchosenOnly && used.contains (key, i))
      && !(b.unchosenThisTurn && e.g.modesThisTurn.contains (key, i))
  -- entwine: all of them (702.42a)
  let entwined := c.cast.tags.contains "entwined"
  let lo := if entwined then b.modes.length else e.nat b.lo
  let hi := if entwined then b.modes.length else e.nat b.hi
  if ok.isEmpty || (!b.mayRepeat && b.pawprints.isNone && ok.length < lo) then return none
  let by_ ← chooserFor src c b.chooser
  let picked ← if let some total := b.pawprints then do
      -- any number of modes, as long as there are enough pawprints (700.2i)
      let price (i : Nat) := (b.modes[i]?.map (·.pawprints)).getD 0
      let mut l : List Nat := []
      let mut left := total
      for _ in List.range total do
        let opts := ok.filter fun i => price i ≤ left && (b.mayRepeat || !l.contains i)
        let more ← choose by_ (.modes src) (opts.map fun i => (.mode i, i)) 0 1
        if more.isEmpty then break
        l := l ++ more
        left := left - (more.map price).sum
      pure l
    else if b.mayRepeat then do
      let mut l : List Nat := []
      for i in List.range hi do
        let more ← choose by_ (.modes src) (ok.map fun i => (.mode i, i)) (if i < lo then 1 else 0) 1
        if more.isEmpty then break
        l := l ++ more
      pure l
    else choose by_ (.modes src) (ok.map fun i => (.mode i, i)) lo hi
  if b.unchosenOnly then
    modify fun g => g.modifyObj key.obj fun o =>
      { o with usedModes := o.usedModes ++ picked.map fun i => (key, i) }
  if b.unchosenThisTurn then
    modify fun g => { g with modesThisTurn := g.modesThisTurn ++ picked.map fun i => (key, i) }
  return some (picked.mergeSort (· ≤ ·))

/-! ## Mana abilities -/

def Effect.touchesLibrary : Effect → Bool
  | .draw .. | .mill .. | .scry .. | .surveil .. | .dig .. | .digKeepTop .. | .revealUntil ..
  | .piles .. | .search .. | .find .. | .turnOver .. | .searchToTop .. | .shuffle .. | .shuffleGraveyardIntoLibrary ..
  | .exileTop .. | .toLibrary .. | .exileUntilCheaper .. | .clash .. => true
  | _ => false

def Effect.givesMana : Effect → Bool
  | .addMana .. | .doubleMana _ | .drainMana _ => true
  | _ => false

def Cost.touchesLibrary : Cost → Bool
  | .mill _ => true
  | .either a b | .both a b => a.touchesLibrary || b.touchesLibrary
  | _ => false

def Cost.isLoyalty : Cost → Bool
  | .loyalty _ | .loyaltyMinusX => true
  | _ => false

/-- An activated ability is a mana ability if it has no target, isn't a loyalty ability, could add
mana, and doesn't move cards to or from a library. -/
@[cr "605.1" "605.1a" "605.2"]
def Activated.isMana (a : Activated) : Bool :=
  !a.cost.any (·.isLoyalty) && !a.cost.any (·.touchesLibrary) &&
  a.body.modes.any (·.effect.has Effect.givesMana) &&
  a.body.modes.all fun m => m.targets.isEmpty && !m.effect.has Effect.touchesLibrary

/-- A triggered ability that triggers from a mana ability, has no target and could add mana. -/
@[cr "605.1b"]
def Body.couldBeMana (b : Body) : Bool :=
  b.modes.all (·.targets.isEmpty) && b.modes.any fun m =>
    m.effect.has Effect.givesMana

/-! ## Timing -/

/-- "Any time you could cast a sorcery" (307.5). -/
@[cr "307.1" "307.5" "505.6" "117.1a"]
def Game.sorceryTiming (g : Game) (p : PlayerId) : Bool :=
  g.active == p && g.step.isMain && g.stack.isEmpty

/-- Has the creature been under its controller's control since their most recent turn began, or does
it have haste? -/
@[cr "302.6" "602.5a" "702.10b" "702.10c"]
def Env.canUseTapSymbol (e : Env) (o : ObjId) : Bool :=
  let c := e.chars o
  !c.isCreature || !(e.g.obj o).sick || c.hasKeyword .haste || c.quality .readyToActivate

/-- Is a spell with split second on the stack? -/
@[cr "702.61a" "702.61b"]
def Env.splitSecond (e : Env) : Bool := e.g.stack.any fun s => (e.chars s).hasKeyword .splitSecond

/-- How many more loyalty counters `p` has to remove to activate loyalty abilities of `o`, because of
other effects. -/
@[cr "606.5"]
def Env.loyaltyExtra (e : Env) (p : PlayerId) (o : ObjId) : Int :=
  (e.g.statics e.v).foldl (init := 0) fun n (_, c, s) => match s with
    | .loyaltyCost f k => if c.you == p && (e.withCtx c).sat f o then n - k else n
    | _ => n

/-- Combine the costs that add or remove loyalty counters into one (606.5). -/
@[cr "606.5"]
def combineLoyalty (costs : List Cost) (x : Nat) (extra : Int) : List Cost :=
  if !costs.any (·.isLoyalty) then costs else
  let n := costs.foldl (init := extra) fun n c => match c with
    | .loyalty k => n + k
    | .loyaltyMinusX => n - x
    | _ => n
  .loyalty n :: costs.filter (!·.isLoyalty)

/-- The keyword that this ability belongs to, if a keyword stands for it. -/
def Env.keywordOf (e : Env) (k : AbilityKey) : Option KeywordKind :=
  match ((e.chars k.obj).allAbilities k.obj).find? (·.key == k) with
  -- "power-up" is written in front of the ability it names
  | some { ability := .activated { deed := some .powerUp, .. }, .. } => some .powerUp
  | _ =>
    if k.index < 1000 then none else
      match (e.chars k.obj).abilities[(k.index - 1000) / 20]? with
      | some { ability := .keyword k, .. } => some k.kind
      | _ => none

/-- May `p` activate loyalty abilities of this permanent whenever they could cast an instant? -/
@[cr "606.3" "101.1"]
def Env.loyaltyAtInstantSpeed (e : Env) (p : PlayerId) (o : ObjId) : Bool :=
  (e.playerQualities p).any fun (q, c) => match q with
    | .loyaltyAnyTime f => (e.withCtx c).sat f o
    | _ => false

/-- How many times `p` can activate a power-up ability of this permanent: once, and once more for each effect
that says so. -/
@[cr "702.193a"]
def Env.powerUps (e : Env) (o : ObjId) : Nat :=
  1 + (e.g.statics e.v).countP fun (_, c, s) => match s with
    | .morePowerUps f => (e.withCtx c).sat f o
    | _ => false

/-- May this player begin to activate this ability now? -/
@[cr "602.1" "602.2" "602.5" "602.5a" "602.5b" "602.5c" "602.5d" "602.5e" "606.3" "606.4" "113.6"
     "117.1b" "117.1d" "605.3a" "605.3c" "702.61a"]
def Env.canActivate (e : Env) (p : PlayerId) (i : AbilityInst) (a : Activated)
    (anyTime : Bool := false) : Bool :=
  let o := i.key.obj
  let ob := e.g.obj o
  let ea := e.ofObj o i.granter
  let c := e.chars o
  let loyalty := a.cost.any (·.isLoyalty)
  let isMana := a.isMana
  let banned := (e.g.statics e.v).any fun (_, sc, s) => match s with
    | .cantActivate f exceptMana => !(exceptMana && isMana) && (e.withCtx sc).sat f o
    | .cantActivateKeyword k => e.keywordOf i.key == some k
    | _ => false
  let zoneOk := if a.cost.contains .discardSelf then ob.zone == .hand else ob.zone == a.zone
  ob.live && !ob.phasedOut && zoneOk && e.controller o == p &&
  !banned && !c.quality .cantActivate && (isMana || !e.splitSecond) &&
  (!a.sorcerySpeed && !loyalty || e.g.sorceryTiming p ||
    loyalty && !a.sorcerySpeed && e.loyaltyAtInstantSpeed p o) &&
  (!a.yourTurnOnly || e.g.active == p) &&
  (!loyalty || getCount e.g.uses { obj := o, index := 999 } == 0) &&
  a.perTurn.all (getCount e.g.uses i.key < ·) &&
  (!a.once || e.g.spent.count i.key < if a.deed == some .powerUp then e.powerUps o else 1) &&
  ea.cond a.cond &&
  -- costs that visibly can't be paid
  (!a.cost.contains .tap || !ob.tapped && e.canUseTapSymbol o) &&
  (!a.cost.contains .untap || ob.tapped && e.canUseTapSymbol o) &&
  a.cost.all (fun
    | .loyalty n => let n := n + e.loyaltyExtra p o
        n ≥ 0 || (ob.counter .loyalty : Int) ≥ -n
    | .removeCounters k n => ob.counter k ≥ n
    | .removeCountersAmong n f only => ((e.visible .battlefield).filter fun x =>
        e.controller x == p && ea.sat f x).foldl (init := 0) (fun k x =>
          k + ((e.g.obj x).counters.filter fun (c, _) => only.all (· == c)).foldl (· + ·.2) 0) ≥ n
    | .sacrifice n f => ((e.visible .battlefield).filter fun x =>
        e.canSacrifice p x && ea.sat f x).length ≥ n
    | .sacrificeSelf => e.canSacrifice p o
    | .exileTotal z f what n => ((e.visible z).filter fun x => (e.g.obj x).owner == p && ea.sat f x && x != o).foldl
        (init := (0 : Int)) (fun k x => k + (ea.withCtx { ea.c with current := some x }).amount what) ≥ n
    | .discard n f => ((e.g.player p).hand.filter fun x => ea.sat f x && x != o).length ≥ n
    | .returnToHand n f => ((e.visible .battlefield).filter fun x =>
        e.controller x == p && ea.sat f x).length ≥ n
    | .tapOthers n f => ((e.visible .battlefield).filter fun x =>
        e.controller x == p && !(e.g.obj x).tapped && ea.sat f x).length ≥ n
    | .exileMaterials n f => ((e.visible .battlefield).filter (fun x => e.controller x == p) ++
        (e.g.player p).graveyard |>.filter fun x => ea.sat f x && x != o).length ≥ n
    | .tapGranter => i.granter.all fun g => (e.g.obj g).live && !(e.g.obj g).tapped
    | _ => true) &&
  (anyTime || isMana || a.body.modes.any (ea.modeFeasible e.g.objs.size o))

/-- Other costs that `p` may pay for this ability instead of its own. -/
@[cr "118.9" "602.2b"]
def Env.otherCosts (e : Env) (p : PlayerId) (k : AbilityKey) : List (List Cost) :=
  (e.g.statics e.v).filterMap fun (_, c, s) => match s with
    | .otherAbilityCost w kind cs =>
      if ((e.withCtx c).players w).contains p && e.keywordOf k == some kind then some cs else none
    | _ => none

/-- The activated abilities a player may begin to activate. -/
def Env.activatable (e : Env) (p : PlayerId) (manaOnly : Bool := false) :
    List (AbilityInst × Activated) :=
  let hand := (e.g.player p).hand
  let yard := (e.g.player p).graveyard
  (e.visible .battlefield ++ hand ++ yard ++ e.g.command ++ e.g.exile).flatMap fun o =>
    if e.controller o != p || (e.g.obj o).hidden.isSome then [] else
    (e.abilities o).filterMap fun i => match i.ability with
      | .activated a =>
        if (!manaOnly || a.isMana) && (e.canActivate p i a ||
            (e.otherCosts p i.key).any fun cost => e.canActivate p i { a with cost }) then some (i, a) else none
      | _ => none

/-! ## Paying mana -/

/-- What mana is being spent on, for restrictions such as "spend this mana only to cast creature
spells" (106.6). -/
inductive Purpose where
  | cast (o : ObjId)
  /-- … perhaps one that a keyword stands for -/
  | activate (source : ObjId) (keyword : Option KeywordKind := none)
  | other
  deriving DecidableEq, Repr, Inhabited

@[cr "106.6"]
def Env.mayUse (e : Env) (pu : Purpose) (u : ManaUnit) : Bool :=
  let ea : Env := match u.source with | some s => e.ofObj s | none => e
  let r := u.rider
  let restricted := r.onlyCast.isSome || r.orActivate.isSome || r.orKeyword.isSome
  match pu with
  | .cast o => (!restricted || r.onlyCast.any (ea.sat · o)) && !r.notCast.any (ea.sat · o)
  | .activate s k => !restricted || r.orActivate.any (ea.sat · s) || r.orKeyword.isSome && r.orKeyword == k
  | .other => !restricted

/-- Can this mana pay for this (non-generic) symbol? -/
@[cr "107.4a" "107.4c" "107.4h" "118.3a" "609.4b"]
def ManaUnit.pays (u : ManaUnit) (anyType : Bool) : ManaSymbol → Bool
  | .colored c => anyType || u.type == .color c
  | .colorless => anyType || u.type == .colorless
  | .snow => u.snow
  | .generic _ => true
  | _ => false

/-- The total generic part of a cost. -/
def ManaCost.genericPart (m : ManaCost) : Nat :=
  m.foldl (fun n s => match s with | .generic k => n + k | _ => n) 0

/-- Can this pool pay this cost?  The cost has no hybrid or X symbols left. -/
@[cr "118.3" "118.3a"]
def canPay (anyType : Bool) : List ManaSymbol → List ManaUnit → Nat → Bool
  | [], pool, generic => pool.length ≥ generic
  | .generic _ :: ss, pool, generic => canPay anyType ss pool generic
  | s :: ss, pool, generic =>
    -- mana of the same kind is interchangeable, so only the first of each kind is tried
    (List.range pool.length).any fun i => match pool[i]? with
      | some u => u.pays anyType s && !(pool.take i).contains u && canPay anyType ss (pool.eraseIdx i) generic
      | none => false

/-- Decide how to pay hybrid and Phyrexian symbols, and fill in X, before paying (601.2b). Returns the
plain cost and the life to be paid.  `done` is what has been settled so far. -/
@[cr "601.2b" "107.4e" "107.4f" "107.3a"]
def settleSymbols (who : PlayerId) (x : Nat) (done : ManaCost) : ManaCost → M (ManaCost × Nat)
  | [] => return ([], 0)
  | s :: ss => do
    let pick (opts : List (Choice × ManaSymbol × Nat)) : M (ManaSymbol × Nat) :=
      return (← chooseOne who (.payWith s (done ++ ss.map fun | .x => .generic x | s => s)) opts).getD (s, 0)
    let col (c : Color) : Choice × ManaSymbol × Nat := (.color c, .colored c, 0)
    let life : Choice × ManaSymbol × Nat := (.label "2 life", .generic 0, 2)
    let (s', l) ← match s with
      | .x => pure (.generic x, 0)
      | .hybrid a b => pick [col a, col b]
      | .monoHybrid n c => pick [col c, (.label "generic", .generic n, 0)]
      | .colorlessHybrid c => pick [col c, (.mana .colorless, .colorless, 0)]
      | .phyrexian c => pick [col c, life]
      | .hybridPhyrexian a b => pick [col a, col b, life]
      | s => pure (s, 0)
    let (rest, l') ← settleSymbols who x (done ++ [s']) ss
    return (s' :: rest, l + l')

/-- How a mana ability is activated, and how instructions that follow from a replacement effect are carried
out; supplied by `MTG.Resolve`, where effects can be carried out. -/
structure ManaActivator where
  run : PlayerId → AbilityKey → M Unit
  follow : M Unit := pure ()

instance : CoeFun ManaActivator fun _ => PlayerId → AbilityKey → M Unit := ⟨ManaActivator.run⟩

/-- The chance to activate mana abilities while paying (601.2g, 605.3a). -/
@[cr "601.2g" "605.3a" "118.3c"]
def gatherMana (act : ManaActivator) (who : PlayerId) (cost : ManaCost) : Nat → M Unit
  | 0 => return
  | fuel + 1 => do
    let opts := ((← get).env.activatable who true).map fun (i, _) =>
      (Choice.action (.activate i.key), i.key)
    match ← choose who (.manaAbility cost) opts 0 1 with
    | [k] => act who k; gatherMana act who cost fuel
    | _ => return

/-- The cost with every requirement on the type of mana dropped. -/
def ManaCost.anyType (m : ManaCost) : ManaCost :=
  m.map fun | .colored _ | .colorless => .generic 1 | s => s

/-- Spend mana from the pool on a plain cost.  The player chooses among different kinds of mana, but is
only offered choices that leave the rest of the cost payable. -/
@[cr "118.3" "118.3a" "601.2h" "106.4" "106.6"]
def spendMana (who : PlayerId) (cost : ManaCost) (pu : Purpose) (anyType : Bool) :
    M (List ManaUnit) := do
  let e := (← get).env
  let symbols := cost.filter fun | .generic _ => false | _ => true
  let generic := cost.genericPart
  let mut pool := (e.g.player who).mana.filter (e.mayUse pu)
  require (canPay anyType symbols pool generic) "not enough mana"
  let mut spent : List ManaUnit := []
  let mut todo := symbols ++ List.replicate generic (.generic 1)
  let mut left := generic
  for s in todo do
    todo := todo.drop 1
    if s matches .generic _ then left := left - 1
    let kinds := (pool.filter (·.pays anyType s)).eraseDups
    let ok := kinds.filter fun u => canPay anyType todo (pool.erase u) left
    let some u ← chooseOne who (.payWith s)
        (ok.map fun u => (.manaUnit u.type u.rider.onlyCast.isSome, u)) | illegal "not enough mana"
    pool := pool.erase u
    spent := spent ++ [u]
  modify fun g => g.modifyPlayer who fun p => { p with mana := spent.foldl List.erase p.mana }
  return spent

/-! ## Paying other costs -/

/-- Choose between alternatives such as "sacrifice a creature or pay {3}{B}" (601.2b). -/
@[cr "601.2b" "118.8" "702.21b" "702.24a"]
def settleCost (who : PlayerId) (c : Ctx) : Cost → M (List Cost)
  | .either a b => do
    let first ← choose who .whichCost [(.mode 0, true), (.mode 1, false)] 1 1
    if first.headD true then settleCost who c a else settleCost who c b
  | .both a b => return (← settleCost who c a) ++ (← settleCost who c b)
  -- choices are made separately each time
  | .generic n => do return [.mana [.generic (((← get).env.withCtx c).nat n)]]
  | .repeated n a => do
    let mut all : List Cost := []
    for _ in List.range (((← get).env.withCtx c).nat n) do all := all ++ (← settleCost who c a)
    return all
  | x => return [x]

/-- Pay one cost other than mana.  Returns the objects used. -/
@[cr "118.1" "118.3" "118.3b" "119.4" "107.5" "107.6" "601.2h" "602.2b" "606.4" "606.6" "701.21a"
     "118.12" "701.43a" "701.43b" "701.43c" "701.59a" "701.59b" "701.68a" "701.68b" "701.68c"
     "702.167a" "702.167b"]
def payOther (who : PlayerId) (c : Ctx) (cost : Cost) : M (List ObjId) := do
  let e := (← get).env.withCtx c
  let me := c.source
  let ob := e.g.obj me
  let pickFrom (os : List ObjId) (n : Nat) (what : String) : M (List ObjId) := do
    require (os.length ≥ n) s!"can't pay: {what}"
    choose who (.costObjects me what) (os.map fun o => (.object o, o)) n n
  let mine := (e.visible .battlefield).filter fun o => e.controller o == who
  match cost with
  | .mana _ => return []
  | .tap =>
    require (ob.live && !ob.tapped && e.canUseTapSymbol me) "can't pay {T}"
    tapObjs [me]
  | .untap =>
    require (ob.live && ob.tapped && e.canUseTapSymbol me) "can't pay {Q}"
    untapObjs [me]
  | .life n =>
    let n := e.nat n
    require ((e.g.player who).life ≥ n && (n == 0 || !e.playerHas who .cantLoseLife)) "not enough life"
    let _ ← loseLife [who] n
    return []
  | .sacrificeSelf =>
    require (e.canSacrifice who me) "can't sacrifice this"
    sacrificeObjs who [me]
  | .sacrifice n f =>
    let os ← pickFrom (mine.filter fun o => e.canSacrifice who o && e.sat f o) n "sacrifice"
    sacrificeObjs who os
  | .discardSelf =>
    require (ob.live && ob.zone == .hand) "can't discard this"
    let _ ← discardCards [me]
    return [me]
  | .discard n f =>
    let os ← pickFrom ((e.g.player who).hand.filter fun o => e.sat f o && o != me) n "discard"
    let _ ← discardCards os
    return os
  | .exileSelf =>
    require ob.live "can't exile this"
    let _ ← moveAll [{ obj := me, dest := .exile }]
    return [me]
  | .exileFrom z n f =>
    let os := (e.visible z).filter fun o => (e.g.obj o).owner == who && e.sat f o && o != me
    let os ← pickFrom os n "exile"
    let _ ← moveAll (os.map fun o => { obj := o, dest := .exile })
    return os
  | .removeCounters k n =>
    require (ob.live && ob.counter k ≥ n) "not enough counters"
    let _ ← removeCounters me k n
    return []
  | .removeCountersAmong n f only =>
    for _ in List.range n do
      let e := (← get).env.withCtx c
      let opts := ((e.visible .battlefield).filter fun o => e.controller o == who && e.sat f o).flatMap
        fun o => ((e.g.obj o).counters.filter fun (k, _) => only.all (· == k)).map fun (k, _) => (o, k)
      let some o ← chooseOne who (.costObjects me "remove a counter")
          ((opts.map (·.1)).eraseDups.map fun o => (.object o, o)) | illegal "not enough counters"
      let some k ← chooseOne who (.costObjects me "which counter")
          ((opts.filter (·.1 == o)).map fun x => (.counter x.2, x.2)) | illegal "not enough counters"
      let _ ← removeCounters o k 1
    return []
  | .putCounters k n =>
    require ob.live "this is gone"
    putCounters who [me] k n
    return []
  | .loyalty n =>
    if n ≥ 0 then putCounters who [me] .loyalty n.toNat
    else
      require ((ob.counter .loyalty : Int) ≥ -n) "not enough loyalty"
      let _ ← removeCounters me .loyalty (-n).toNat
    return []
  | .loyaltyMinusX =>
    require (ob.counter .loyalty ≥ c.cast.x) "not enough loyalty"
    let _ ← removeCounters me .loyalty c.cast.x
    return []
  | .removeXCounters k =>
    require (ob.counter k ≥ c.cast.x) "not enough counters"
    let _ ← removeCounters me k c.cast.x
    return []
  | .getCounters k n =>
    putPlayerCounters who k n
    return []
  | .selfToLibrary pos =>
    require ob.live "can't put this into the library"
    let _ ← moveAll [{ obj := me, dest := .library, atBottom := pos matches .bottom | .bottomRandom
                       shuffle := pos == .shuffled, nth := match pos with | .nth n => some n | _ => none }]
    return [me]
  | .exileTotal z f what n =>
    let opts := (e.visible z).filter fun o => (e.g.obj o).owner == who && e.sat f o && o != me
    let os ← choose who (.costObjects me "exile") (opts.map fun o => (.object o, o)) 0 opts.length
    let total := os.foldl (fun t o => t + (e.withCtx { c with current := some o }).amount what) (0 : Int)
    require (total ≥ n) "that isn't enough"
    let _ ← moveAll (os.map fun o => { obj := o, dest := .exile })
    return os
  | .tapOthers n f =>
    let os ← pickFrom (mine.filter fun o => !(e.g.obj o).tapped && e.sat f o) n "tap"
    tapObjs os
  | .tapPower n f =>
    let opts := mine.filter fun o => !(e.g.obj o).tapped && e.sat f o && o != me
    let os ← choose who (.costObjects me "tap") (opts.map fun o => (.object o, o)) 0 opts.length
    let total := os.foldl (fun t o => t + (e.readStat .power o).getD 0) (0 : Int)
    require (total ≥ n) "not enough power"
    let os ← tapObjs os
    -- only spells have teamwork; crew and saddle are abilities
    if ob.zone == .stack && ob.text.isNone then
      notice e (os.map fun o => .did .teamwork who (some o) (some me) 0 [])
    return os
  | .tapGranter =>
    match c.granter with
    | some g =>
      require ((e.g.obj g).live && !(e.g.obj g).tapped) "can't tap it"
      tapObjs [g]
    | none => illegal "nothing to tap"
  | .returnToHand n f =>
    let os ← pickFrom (mine.filter (e.sat f)) n "return to hand"
    let _ ← moveAll (os.map fun o => { obj := o, dest := .hand })
    return os
  | .mill n =>
    require ((e.g.player who).library.length ≥ n) "not enough cards"
    mill who n
  | .energy n =>
    let have_ := getCount (e.g.player who).counters .energy
    require (have_ ≥ n) "not enough energy"
    modify fun g => g.modifyPlayer who fun p =>
      { p with counters := setCount p.counters .energy (have_ - n) }
    return []
  | .revealSelf =>
    modify fun g => g.learn (List.range g.numPlayers) [me]
    return []
  | .exileMaterials n f =>
    let yard := (e.visible .graveyard).filter fun o => (e.g.obj o).owner == who
    let os ← pickFrom ((mine ++ yard).filter fun o => e.sat f o && o != me) n "exile"
    let _ ← moveAll (os.map fun o => { obj := o, dest := .exile, exiledBy := some me })
    return os
  | .collectEvidence n =>
    let yard := (e.visible .graveyard).filter fun o => (e.g.obj o).owner == who && o != me
    let os ← choose who (.costObjects me "collect evidence") (yard.map fun o => (.object o, o))
      0 yard.length
    require (os.foldl (fun t o => t + e.manaValue o) 0 ≥ n) "not enough evidence"
    let _ ← moveAll (os.map fun o => { obj := o, dest := .exile })
    return os
  | .putCountersOnOne k n f =>
    let os ← pickFrom (mine.filter (e.sat f)) 1 "put counters on"
    putCounters who os k n
    return os
  | .blight n =>
    let n := e.nat n
    let os ← pickFrom (mine.filter fun o => (e.chars o).isCreature) 1 "blight"
    let before := (← get).env
    putCounters who os .m1m1 n
    notice before [.did .blight who (some me) os.head? n []]
    return os
  | .behold f n exile =>
    let os ← pickFrom (mine ++ ((e.g.player who).hand.filter (· != me)) |>.filter (e.sat f)) n "behold"
    -- a card chosen from hand is revealed
    modify fun g => g.learn (List.range g.numPlayers) os
    if exile then
      let _ ← moveAll (os.map fun o => { obj := o, dest := .exile, exiledBy := some me })
    return os
  | .beholdKin n =>
    let kin := (mine ++ (e.g.player who).hand.filter (· != me)).filter fun o => (e.chars o).isCreature
    let of (t : CreatureType) := kin.filter fun o => (e.chars o).hasSubtype (.creature t)
    let some t ← chooseOne who .asEnters
        ((CreatureType.table.filter fun (_, t) => (of t).length ≥ n).map fun (_, t) => (.creatureType t, t))
      | illegal "can't pay: behold"
    ({ type := some t } : Chosen).store me
    let os ← pickFrom (of t) n "behold"
    modify fun g => g.learn (List.range g.numPlayers) os
    return os
  | .exertSelf =>
    require (ob.live && ob.zone == .battlefield) "can't exert this"
    modify fun g => g.modifyObj me fun ob =>
      { ob with designations := (s!"exerted by {who}" :: ob.designations).eraseDups }
    return [me]
  | .waterbend _ => return []
  | .sacrificeToReduce .. | .tapToReduce _ | .repeated .. | .generic _ => illegal "only when casting"
  | .either .. | .both .. => illegal "unsettled cost"

/-- Pay by tapping creatures (convoke), tapping artifacts (improvise) or exiling cards from the
graveyard (delve). -/
@[cr "702.132a" "702.51a" "702.51b" "702.51c" "702.66a" "702.66b" "702.126a" "702.126b"]
def payWithHelp (act : ManaActivator) (who : PlayerId) (src : ObjId) (cost : ManaCost) :
    M ManaCost := do
  let e := (← get).env
  let c := e.chars src
  let mut cost := cost
  let untapped (p : ObjId → Bool) := (e.visible .battlefield).filter fun o =>
    e.controller o == who && !(e.g.obj o).tapped && p o
  if c.hasKeyword .convoke then
    let os ← chooseObjects who (.costObjects src "convoke") (untapped fun o => (e.chars o).isCreature)
      0 cost.manaValue
    for o in os do
      let cols := (e.chars o).colors
      match cost.find? fun | .colored k => cols.contains k | _ => false with
      | some s => cost := cost.erase s
      | none =>
        require (cost.genericPart > 0) "nothing left to pay for"
        cost := .generic (cost.genericPart - 1) :: cost.filter fun | .generic _ => false | _ => true
    let _ ← tapObjs os
  let payGeneric (n : Nat) (cost : ManaCost) : ManaCost :=
    .generic (cost.genericPart - n) :: cost.filter fun | .generic _ => false | _ => true
  if c.hasKeyword .improvise then
    let os ← choose who (.costObjects src "improvise")
      ((untapped fun o => (e.chars o).hasType .artifact).map fun o => (.object o, o)) 0 cost.genericPart
    let _ ← tapObjs os
    cost := payGeneric os.length cost
  if c.hasKeyword .delve then
    let os ← choose who (.costObjects src "delve")
      ((e.g.player who).graveyard.map fun o => (.object o, o)) 0 cost.genericPart
    let _ ← moveAll (os.map fun o => { obj := o, dest := .exile })
    cost := payGeneric os.length cost
  -- another player may pay for some of the generic mana (702.132)
  if c.hasKeyword .assist && cost.genericPart > 0 then
    if let [p] ← choose who (.costObjects src "assist") ((e.g.opponents who).map fun p => (.player p, p)) 0 1 then
      let n ← number p (.valueOfX src) 0 cost.genericPart
      if n > 0 then
        gatherMana act p [.generic n] 100
        let _ ← spendMana p [.generic n] (.cast src) false
        cost := payGeneric n cost
  return cost

/-- What was paid. -/
structure Payment where
  mana : List ManaUnit := []
  /-- life paid for Phyrexian mana symbols -/
  life : Nat := 0
  objs : List ObjId := []
  deriving Inhabited

/-- Reduce the generic part of a cost; it can't go below nothing (118.7c). -/
@[cr "118.7" "118.7a" "118.7c" "601.2f"]
def ManaCost.reduce (m : ManaCost) (n : Nat) : ManaCost :=
  let g := m.genericPart
  let rest := m.filter fun | .generic _ => false | _ => true
  if g ≤ n then rest else .generic (g - n) :: rest

/-- Reduce a cost by an amount of mana given as symbols: each colored or colorless symbol removes one of
its own kind if there is one, otherwise one generic (118.7).  A Phyrexian symbol counts as its color and
a snow symbol as one generic. -/
@[cr "118.7b" "118.7d" "118.7e" "118.7f" "118.7g" "702.48c" "702.193b"]
def ManaCost.reduceBy (m : ManaCost) (by_ : ManaCost) : ManaCost :=
  by_.foldl (init := m) fun m s => match s with
    | .generic n => m.reduce n
    | .x => m
    | .snow => m.reduce 1
    | .phyrexian c => if m.contains (.colored c) then m.erase (.colored c) else m.reduce 1
    | s => if m.contains s then m.erase s else m.reduce 1

/-- As a spell or ability is proposed, its controller announces which alternatives they will pay, and how
they will pay for hybrid and Phyrexian mana symbols.  Returns the plain costs and the life to be paid. -/
@[cr "118.13" "118.13a" "601.2b"]
def proposeCosts (who : PlayerId) (c : Ctx) (costs : List Cost) : M (List Cost × Nat) := do
  let mut plain : List Cost := []
  for x in costs do plain := plain ++ (← settleCost who c x)
  let mut out : List Cost := []
  let mut life := 0
  for x in plain do
    match x with
    | .mana m =>
      let (m, l) ← settleSymbols who c.cast.x [] m
      out := out ++ [.mana m]
      life := life + l
    | x => out := out ++ [x]
  return (out, life)

/-- Pay a total cost: mana first, then everything else, with costs that move this object last.  `life₀`
is life that was announced as a payment for Phyrexian mana. -/
@[cr "118.1" "118.3" "118.5" "601.2g" "601.2h" "602.2b" "701.67a" "701.67b" "701.67c"]
def payAll (act : ManaActivator) (who : PlayerId) (c : Ctx) (costs : List Cost) (pu : Purpose)
    (more less : Nat := 0) (anyType : Bool := false) (lessBy : ManaCost := [])
    (life₀ : Nat := 0) : M Payment := do
  let mut plain : List Cost := []
  for x in costs do plain := plain ++ (← settleCost who c x)
  let mut printed : ManaCost := plain.flatMap fun | .mana m => m | _ => []
  for x in plain do
    if let .waterbend n := x then
      let e := (← get).env
      let opts := (e.visible .battlefield).filter fun o => e.controller o == who &&
        !(e.g.obj o).tapped && ((e.chars o).isCreature || (e.chars o).hasType .artifact)
      let os ← choose who (.costObjects c.source "waterbend") (opts.map fun o => (.object o, o)) 0 n
      let _ ← tapObjs os
      printed := .generic (n - os.length) :: printed
  let (m, life) ← settleSymbols who c.cast.x [] printed
  let life := life + life₀
  let m := ManaCost.reduce (if more > 0 then .generic more :: m else m) less
  let m := m.reduceBy lessBy
  let m ← match pu with | .cast o => payWithHelp act who o m | _ => pure m
  let mut paid : Payment := { life }
  if m.manaValue > 0 then
    gatherMana act who (if anyType then m.anyType else m) 100
    paid := { paid with mana := ← spendMana who m pu anyType }
  if life > 0 then let _ ← payOther who c (.life life)
  let isLast : Cost → Bool | .sacrificeSelf | .exileSelf | .discardSelf | .selfToLibrary _ => true | _ => false
  let others := plain.filter fun | .mana _ | .waterbend _ => false | _ => true
  for x in others.filter (!isLast ·) ++ others.filter isLast do
    paid := { paid with objs := paid.objs ++ (← payOther who c x) }
  if plain.any (· matches .waterbend _) then
    notice (← get).env [.did .waterbend who (some c.source) none 0 []]
  return paid

/-! ## Playing cards: permissions -/

/-- The face a card is cast or played with. -/
@[cr "601.3a" "712.11b" "709.3" "709.3a" "716.3"]
def Obj.faceFor (o : Obj) (q : Permission) : Face :=
  if q.fused then o.card.front.combine (o.card.back.getD {})
  else if q.faceDown then Obj.faceDownFace
  else if q.back then o.card.back.getD o.card.front else o.card.front

/-- Has the card two faces or halves of which either can be cast (or played)?  A half with aftermath
can be cast only from a graveyard. -/
@[cr "709.3" "712.8b" "719.3" "721.3" "702.127a"]
def _root_.MTG.Card.twoWays (c : Card) : Bool :=
  !(c.layout == .split && ((c.back.map (·.abilities)).getD []).any fun
    | .keyword k => k.kind == .aftermath
    | _ => false) &&
  (c.layout matches .split | .room | .modalDoubleFaced | .adventure | .omen | .prototype)

/-- The game as a player sees it who may look at a card that is face down in exile.  To play the card,
they would turn it face up first (406.3a). -/
@[cr "406.3" "406.3a" "406.3b" "601.3f"]
def Env.peek (e : Env) (p : PlayerId) (o : ObjId) : Env :=
  if !((e.g.obj o).hidden.any (·.contains p)) then e else
  let g := e.g.modifyObj o fun ob => { ob with hidden := none }
  { e with g, v := { map := e.v.map.insert o (g.obj o).baseChars } }

/-- The position in which `o` has only the characteristics it would be cast with (601.3e). -/
@[cr "601.3e"]
def Env.asFace (e : Env) (o : ObjId) (q : Permission) : Env :=
  if (e.g.obj o).card.twoWays then
    (e.g.modifyObj o fun ob => { ob with copyOf := some (ob.faceFor q) }).env
  else e

/-- When an effect lets `p` cast `o`, the card's own alternative costs and permissions still apply, but
only one alternative cost can be paid. -/
@[cr "118.9" "118.9a" "118.9d"]
def Env.ownWays (e : Env) (p : PlayerId) (o : ObjId) (by_ : Permission) : List Permission :=
  if by_.back || by_.faceDown || by_.fused || !by_.spells then [] else
  let e := e.withCtx (ctxFor e.g p o)
  (e.abilities o).filterMap fun a => match a.ability with
    | .static (.permission q) cond zones =>
      -- warp says "from your hand"
      let applies := zones.contains .hand && q.zone == .hand && q.filter == .self && q.tag != "warped"
        && e.cond cond && e.cond q.cond && (by_.cost matches .normal || q.cost matches .normal)
        && by_.onlyOwn.all (· == q.tag)
      if !applies then none else some { q with
        zone := by_.zone, cond := .always, lands := false
        cost := if q.cost matches .normal then by_.cost else q.cost
        tag := if q.tag == "" then by_.tag else q.tag
        additional := by_.additional ++ q.additional, anyMana := by_.anyMana || q.anyMana
        single := by_.single, counters := by_.counters
        oncePerType := by_.oncePerType, oncePerTurn := by_.oncePerTurn, topOnly := by_.topOnly, exileAfter := by_.exileAfter
        asFlash := by_.asFlash || q.asFlash, sorcerySpeed := by_.sorcerySpeed || q.sorcerySpeed }
    | _ => none

/-- The use of a permission that can be used only once each turn is counted under this key. -/
def onceKey (source : ObjId) : AbilityKey := { obj := source, index := 996 }

/-- Every permission that currently lets `p` play the card `o`, normal or unusual.  The position in
this list identifies the way the card is played. -/
@[cr "601.3" "601.3b" "604.6" "118.9" "305.1" "903.8" "116.2a" "709.3" "712.11b"
     "702.127a" "702.160a" "719.3" "702.102a" "721.3"]
def Env.permissions (e : Env) (p : PlayerId) (o : ObjId) : List Permission :=
  let e := e.peek p o
  let ob := e.g.obj o
  let owner := ob.owner == p
  let backKeyword (k : KeywordKind) := (ob.card.back.map (·.abilities)).getD [] |>.any fun
    | .keyword k' => k'.kind == k
    | _ => false
  let aftermath := ob.card.layout == .split && backKeyword .aftermath
  let twoWays := ob.card.twoWays
  let base : Permission := { zone := ob.zone, lands := true }
  let normal := if owner && (ob.zone == .hand || (ob.zone == .command && ob.isCommander)) then
      let fuse := ob.card.layout == .split && ob.zone == .hand &&
        (backKeyword .fuse || ob.card.front.abilities.any fun
          | .keyword k => k.kind == .fuse
          | _ => false)
      (if twoWays then [base, { base with back := true }] else [base]) ++
        if fuse then [{ base with fused := true, tag := "fused" }] else []
    else []
  let front := e.asFace o {}
  let back := if twoWays then e.asFace o { back := true } else e
  let ok (e : Env) (c : Ctx) (q : Permission) (needFilter : Bool) : Bool :=
    let ec := e.withCtx c
    q.zone == ob.zone && (ec.players q.who).contains p && (!needFilter || ec.sat q.filter o)
      && ec.cond q.cond && (!q.topOnly || (e.g.player ob.owner).library.head? == some o)
      && (!q.oncePerType || (e.chars o).types.any fun t =>
            t.isPermanent && !e.g.typesPlayed.contains (c.source, t))
      && (!q.oncePerTurn || getCount e.g.uses (onceKey c.source) == 0)
  -- an effect that lets a player cast a card leaves them the choice between its faces
  let bothFaces (c : Ctx) (q : Permission) (needFilter : Bool) : List Permission :=
    let other := twoWays && c.source != o && !q.back && !q.frontOnly
    (if ok front c q needFilter then [q] else []) ++
      if other && ok back c q needFilter then [{ q with back := true }] else []
  let others := (e.g.statics e.v).flatMap fun (_, c, s) => match s with
    | .permission q => (bothFaces c { q with granter := c.granter } true).map (c.source, ·)
    | _ => []
  let fromStatics := others.map (·.2)
  let fromLasting := e.g.lasting.flatMap fun l => match l.kind with
    | .permission os q => if os.contains o && !(q.laterTurns && l.turn == e.g.turn) then
        bothFaces l.ctx q false else []
    | .permissionFor f q => bothFaces l.ctx { q with filter := f } true
    | _ => []
  -- the copy of a prepare spell may be cast by whoever controls the prepared permanent (723.3c)
  let prepared := if ob.kind == .copy && ob.exiledBy.any fun x => (e.g.obj x).live &&
      !(e.g.obj x).phasedOut && (e.g.obj x).designations.contains "prepared" && e.controller x == p then
      [{ zone := .exile, tag := "prepare spell" }] else []
  let own := ((if ob.zone == .command then normal else []) ++
    (others.filter (·.1 != o)).map (·.2) ++ fromLasting ++ prepared).flatMap (e.ownWays p o)
  let fromYard := if aftermath && owner && ob.zone == .graveyard then
      [{ zone := .graveyard, back := true, exileAfter := true, tag := "aftermath" }] else []
  let all := (normal ++ fromYard ++ fromStatics ++ fromLasting ++ prepared ++ own).filter fun q =>
    q.onlyOwn.all fun t => q.tag == t
  -- "you may cast the next … spell without paying its mana cost" is another way to pay for each of these
  let gifts := e.g.lasting.filterMap fun l => match l.kind with
    | .nextSpellFree f => if l.ctx.you == p then some (l.ctx, f) else none
    | _ => none
  if gifts.isEmpty then all else all ++ all.filterMap fun q =>
    if q.spells && !q.faceDown && q.cost matches .normal &&
        gifts.any fun (c, f) => ((if q.back then back else front).withCtx c).sat f o then
      some { q with cost := .free, lands := false } else none

/-- The source of a once-per-type permission, so that its use can be recorded. -/
def Env.onceSource (e : Env) (o : ObjId) : Option ObjId :=
  (e.g.statics e.v).findSome? fun (_, c, s) => match s with
    | .permission q => if q.oncePerType && q.zone == (e.g.obj o).zone then some c.source else none
    | _ => none

/-- The source of the once-per-turn permission with which `p` can play this card. -/
def Env.oncePerTurnSource (e : Env) (p : PlayerId) (o : ObjId) : Option ObjId :=
  (e.g.statics e.v).findSome? fun (_, c, s) => match s with
    | .permission q =>
      if q.oncePerTurn && c.you == p && q.zone == (e.g.obj o).zone && (e.withCtx c).sat q.filter o &&
        getCount e.g.uses (onceKey c.source) == 0 then some c.source else none
    | _ => none

/-- A permission that is good for one card has been used for this one. -/
def usePermission (p : PlayerId) (o : ObjId) (q : Permission) : M Unit := do
  if !q.single then return
  let e := (← get).env
  let used := e.g.lasting.find? fun l => match l.kind with
    | .permission os r => r.single && os.contains o && l.ctx.you == p
    | .permissionFor f r => r.single && l.ctx.you == p && r.zone == (e.g.obj o).zone && (e.withCtx l.ctx).sat f o
    | _ => false
  if let some l := used then
    modify fun g => { g with lasting := g.lasting.filter (·.id != l.id) }

@[cr "305.2" "305.2a" "305.2b" "305.3" "116.2a"]
def Env.canPlayLand (e : Env) (p : PlayerId) (o : ObjId) (q : Permission) : Bool :=
  let e := e.peek p o
  let extra := (e.playerQualities p).foldl (fun n (q, _) => match q with
    | .extraLands k => n + k | _ => n) 0
  let banned := (e.playerQualities p).any fun (x, cx) => match x with
    | .cantPlayLand h => (e.withCtx cx).sat h o
    | _ => false
  !banned && q.lands && ((e.g.obj o).faceFor q).line.types.contains .land && e.g.sorceryTiming p
    && (e.g.player p).stats.landsPlayed < 1 + extra

/-- The text followed when a spell resolves. -/
@[cr "608.2c" "112.1" "113.3a" "702.102d" "702.47b"]
def Chars.spellBody (c : Chars) : Body :=
  let bs := c.abilities.filterMap fun a => match a.ability with | .spell b => some b | _ => none
  -- an Aura spell has a target because of its enchant ability (303.4a)
  let aura : List Mode := if !c.isAura then [] else
    let ks := c.keywords.filter (·.kind == .enchant)
    if ks.isEmpty then [] else
    let players := (ks.filterMap (·.players)).head?
    let filter := if players.isSome then none
      else some (ks.foldl (fun f k => f &&& k.quality) .any)
    [{ targets := [{ filter, players }], effect := .skip }]
  match bs with
  -- the texts of a fused spell or of cards spliced onto it are followed one after another
  | b :: _ => if bs.any (·.modal) then b else { b with modes := bs.flatMap (·.modes) }
  | [] => { modes := if aura.isEmpty then [{ effect := .skip }] else aura }

/-- May `p` begin to cast `o` this way now? -/
@[cr "601.3" "601.3a" "601.3c" "601.3d" "601.3e" "117.1a" "307.1" "304.1" "702.8a" "118.6" "118.6a" "101.2" "601.5" "205.4e" "709.3a" "716.3a" "721.3a" "712.8b" "712.8c"]
def Env.canCast (e : Env) (p : PlayerId) (o : ObjId) (q : Permission) (anyTime : Bool := false) :
    Bool :=
  let e := e.peek p o
  let ob := e.g.obj o
  let f := ob.faceFor q
  let qs := e.playerQualities p
  let plain := !q.back && !q.faceDown && !(ob.card.layout matches .split | .room)
  let c := if plain then e.chars o else { e.chars o with
    types := f.line.types, abilities := ({ ob with copyOf := some f, faceDown := false }.baseChars).abilities }
  let fast := f.line.types.contains .instant || c.hasKeyword .flash || q.asFlash ||
    qs.any fun (x, cx) => match x with
      | .flashFor h => (e.withCtx cx).sat h o
      | _ => false
  let banned := qs.any fun (x, cx) => match x with
    | .cantCast h => (e.withCtx cx).sat h o
    | _ => false
  let ctx := ctxFor e.g p o
  -- text that the spell will have because it's cast this way, such as "enchant creature" for bestow
  let c := (c.allAbilities o).foldl (init := c) fun c a => match a.ability with
    | .static (.modifySelf ms) (.paid t) _ => if t != q.tag then c else
      ms.foldl (init := c) fun c m => match m with
        | .addAbility b => { c with abilities := c.abilities ++ [{ ability := b, key := { obj := o } }] }
        | .addSubtypes ts => { c with subtypes := c.subtypes ++ ts }
        | _ => c
    | _ => c
  -- a legendary instant or sorcery needs a legendary creature or planeswalker (205.4e)
  let grand := f.line.supertypes.contains .legendary &&
    (f.line.types.contains .instant || f.line.types.contains .sorcery)
  let patron := !grand || (e.visible .battlefield).any fun x => e.controller x == p &&
    (e.chars x).isLegendary && ((e.chars x).isCreature || (e.chars x).hasType .planeswalker)
  -- "cast this spell only …"
  let timely := c.abilities.all fun a => match a.ability with
    | .static .castOnly cond _ => (e.withCtx ctx).cond cond
    | _ => true
  ob.hidden.isNone && q.spells && patron && timely && !f.line.types.contains .land && !f.line.types.isEmpty && !banned && !e.splitSecond
    && (if q.sorcerySpeed then e.g.sorceryTiming p else anyTime || fast || e.g.sorceryTiming p)
    && (f.manaCost.isSome || !(q.cost matches .normal) || q.faceDown)
    && (let b := c.spellBody
        -- the text that it has when it's cast this way: overload, cleave, awaken
        let ctx := { ctx with cast := { ctx.cast with tags := q.tag :: ctx.cast.tags } }
        -- … or with its optional costs paid
        let paid := (e.abilities o).filterMap fun a => match a.ability with
          | .static (.optionalCost tag ..) .. => some tag
          | _ => none
        let rich := { ctx with cast := { ctx.cast with tags := ctx.cast.tags ++ paid } }
        let ok (m : Mode) := (e.withCtx ctx).modeFeasible e.g.objs.size o m ||
          !paid.isEmpty && (e.withCtx rich).modeFeasible e.g.objs.size o m
        b.modes.isEmpty || if b.modal then b.modes.any ok else b.modes.all ok)

/-- The faces of `o` that a player who is told they may cast it this way can choose from.  If only spells of a
certain kind may be cast, what counts is the spell, not the card (601.3e). -/
@[cr "709.3" "712.8b" "601.3e"]
def Env.waysToCast (e : Env) (p : PlayerId) (o : ObjId) (q : Permission) : List Permission :=
  (if q.back || !(e.g.obj o).card.twoWays then [q] else [q, { q with back := true }]).filter fun q =>
    e.canCast p o q true && (q.filter == .self || ({ e.asFace o q with c := e.c } : Env).sat q.filter o)

def chooseWay (p : PlayerId) (o : ObjId) (ways : List Permission) : M (Option Permission) := do
  let ob := (← get).obj o
  chooseOne p (.choose o) (ways.map fun q => (.label (ob.faceFor q).name, q))

/-! ## Casting -/

/-- Cards drawn while a spell was being cast or an ability activated can be looked at now (121.8). -/
@[cr "121.8"]
def doneCasting : M Unit := modify fun g => if !g.casting then g else
  { g with casting := false, objs := g.objs.map fun ob =>
      if ob.zone == .hand && ob.hidden.isSome then { ob with hidden := none } else ob }

/-- Effects that change a spell as it's cast: those that waited for the next one, and those of static
abilities.  They last as long as the spell, or the permanent it becomes, exists. -/
@[cr "611.2f" "610.5"]
def changeAsCast (who : PlayerId) (s : ObjId) : M Unit := do
  let e := (← get).env
  let next := e.g.lasting.filter fun l => l.ctx.you == who && match l.kind with
    | .nextSpell f _ | .nextSpellFree f => (e.withCtx l.ctx).sat f s
    | _ => false
  let waiting := next.filterMap fun l => match l.kind with
    | .nextSpell _ ms => some (l.ctx, ms)
    | _ => none
  let fixed := (e.g.statics e.v).filterMap fun (_, c, st) => match st with
    | .asCast w f ms =>
      let ec := e.withCtx c
      if (ec.players w).contains who && ec.sat f s then some (c, ms) else none
    | _ => none
  modify fun g => { g with lasting := g.lasting.filter fun l => !next.any (·.id == l.id) }
  for (ctx, ms) in waiting ++ fixed do modify fun g => { g with
    clock := g.clock + 1
    lasting := g.lasting ++ [{ id := g.clock, kind := .modify [s] ms, ctx, timestamp := g.clock
                               duration := .forever, turn := g.turn }] }

/-- Additional costs, optional costs and cost changes that apply to a spell. -/
@[cr "601.2f" "118.7" "118.8" "118.8a" "118.8b" "118.9" "903.8" "604.5"]
def Env.costChanges (e : Env) (p : PlayerId) (s : ObjId) : Nat × Nat × ManaCost :=
  let own := (e.abilities s).filterMap fun a => match a.ability with
    | .static (.selfCost ch) cond _ => some (e.ofObj s, ch, cond)
    | _ => none
  let own := own.filter fun (ea, _, cond) => ea.cond cond
  let others := (e.g.statics e.v).filterMap fun (_, c, st) => match st with
    | .spellCost w f ch =>
      let ec := e.withCtx c
      if (ec.players w).contains p && ec.sat f s then some (ec, ch, Cond.always) else none
    | _ => none
  (own ++ others).foldl (init := (0, 0, [])) fun (more, less, by_) (ec, ch, _) => match ch with
    | .more n => (more + ec.nat n, less, by_)
    | .less n => (more, less + ec.nat n, by_)
    | .lessMana m => (more, less, by_ ++ m)

/-- How effects change what it costs to activate an ability: more, less, and less by some mana symbols.  `s` is
the ability on the stack, if it is there already. -/
@[cr "118.7" "601.2f" "602.2b"]
def Env.abilityCostChanges (e : Env) (p : PlayerId) (i : AbilityInst) (a : Activated) (s : Option ObjId := none) :
    Nat × Nat × ManaCost :=
  let o := i.key.obj
  let new : ManaCost := if a.cheaperIfNew && (e.g.obj o).arrivedTurn == e.g.turn then
      ((e.chars o).manaCost).getD [] else []
  (e.g.statics e.v).foldl (init := (0, 0, new)) fun (more, less, by_) (_, c, st) => match st with
    | .abilityCost w f kind ch about =>
      -- the ability on the stack counts as the event, so that the amount can depend on its targets
      let ec := e.withCtx { c with event := { c.event with object := s } }
      if !((ec.players w).contains p && ec.sat f o && (kind.isNone || e.keywordOf i.key == kind) &&
          (about == .any || s.any (ec.sat about))) then
        (more, less, by_)
      else match ch with
        | .more n => (more + ec.nat n, less, by_)
        | .less n => (more, less + ec.nat n, by_)
        | .lessMana m => (more, less, by_ ++ m)
    | _ => (more, less, by_)

/-- May `who` spend mana as though it were mana of any type for this? -/
@[cr "609.4" "609.4b"]
def Env.anyManaFor (e : Env) (who : PlayerId) (q : Permission) (o : ObjId) : Bool :=
  q.anyMana || (e.playerQualities who).any fun (x, cx) => match x with
    | .anyManaFor h => (e.withCtx cx).sat h o
    | _ => false

/-- What happens when a spell or ability gets its targets.  Targeting an opponent, something they
control, or a card in their graveyard is a crime (700.13). -/
@[cr "700.13"]
def targetFacts (e : Env) (who : PlayerId) (s : ObjId) (ts : List Target) : List Fact :=
  let hostile : Target → Bool
    | .player p => p != who
    | .object o => if (e.g.obj o).zone == .graveyard then (e.g.obj o).owner != who
        else e.controller o != who
  ts.map (Fact.targeted · s) ++ if ts.any hostile then [.crime who] else []

/-- Choosing modes is facing a dilemma (700.17). -/
@[cr "700.17"]
def Body.dilemma (b : Body) (who : PlayerId) (s : ObjId) (modes : List Nat) : List Fact :=
  if b.modal && !b.altText && !modes.isEmpty then [.did .faceDilemma who (some s) none modes.length []]
  else []

/-- Cast a card (601.2).  The steps follow the rule: put it on the stack (a); choose modes, costs and X
(b); targets (c); divisions (d); determine the total cost (f); activate mana abilities (g); pay (h).
Then it has been cast (i). -/
@[cr "601.2" "601.2a" "601.2b" "601.2c" "601.2d" "601.2e" "601.2f" "601.2g" "601.2h" "601.2i"
     "702.119a" "702.119c" "701.4b" "702.174a" "702.185c" "702.48a" "702.48b" "702.120a" "601.4" "107.3a" "107.3b" "107.3c" "112.1" "112.2" "405.2" "702.33b" "702.33d" "903.8" "708.4" "702.47a" "702.47c" "702.47d" "702.47e" "702.102c" "612.10" "723.3c"]
def castSpell (act : ManaActivator) (who : PlayerId) (card : ObjId) (q : Permission) : M ObjId := do
  let e₀ := (← get).env
  let fromZone := (e₀.g.obj card).zone
  let tax := if fromZone == .command then
      2 * getCount (e₀.g.player who).commanderCasts (e₀.g.obj card).card.name else 0
  if q.oncePerType then
    let c := e₀.chars card
    if let some src := e₀.onceSource card then
      let some t ← chooseOne who (.optionalCost "which type") <|
          (c.types.filter fun t => t.isPermanent && !e₀.g.typesPlayed.contains (src, t)).map fun t =>
            (.label (reprStr t), t) | illegal "no type left"
      modify fun g => { g with typesPlayed := g.typesPlayed ++ [(src, t)] }
  if q.oncePerTurn then
    if let some src := e₀.oncePerTurnSource who card then
      modify fun g => { g with uses := addCount g.uses (onceKey src) 1 }
  usePermission who card q
  -- (a) the card moves to the stack
  let (g', s) := (← get).move e₀.v { obj := card, dest := .stack, under := some who, back := q.back
                                     faceDown := q.faceDown, cause := .cast }
  let info : CastInfo := {
    wasCast := true, caster := some who, zone := some fromZone, exileAfter := q.exileAfter, counters := q.counters
    sorceryTime := e₀.g.sorceryTiming who, first := !(e₀.g.player who).hasCast
    earlier := (e₀.g.player who).stats.instantsAndSorceriesCast
    earlierByAnyone := e₀.g.players.foldl (fun n p => n + p.stats.spellsCast) 0
    tags := if q.tag == "" then [] else [q.tag] }
  let copyOf := if q.fused then some ((e₀.g.obj card).faceFor q) else (g'.obj s).copyOf
  set { g'.modifyObj s (fun o => { o with cast := info, controller := who, copyOf }) with casting := true }
  notice e₀ [.moved card s fromZone .stack]
  changeAsCast who s
  -- (b) optional costs, modes, X
  let mut e := (← get).env
  let mut info := info
  let mut costs : List Cost := q.additional
  -- cards spliced onto this add their text and their cost (702.47)
  let mut spliced : List Ability := []
  for o in (e.g.player who).hand do
    for k in (e.chars o).keywords do
      if k.kind == .splice && (e.ofObj o).sat k.quality s then
        if ← yesNo who (.optionalCost "splice") then
          modify fun g => g.learn (List.range g.numPlayers) [o]
          costs := costs ++ k.cost
          spliced := spliced ++ (e.chars o).abilities.filterMap fun a => match a.ability with
            | .spell b => some (.spell b)
            | _ => none
  if !spliced.isEmpty then
    let text := ((← get).obj s).copiable
    modify fun g => g.modifyObj s fun o =>
      { o with copyOf := some { text with abilities := text.abilities ++ spliced } }
    e := (← get).env
  let printed := (e.chars s).manaCost
  match q.cost with
  | .normal =>
    let some m := printed | illegal "no mana cost"
    costs := .mana m :: costs
  | .free => pure ()
  | .alternative cs => costs := cs ++ costs
  for a in e.abilities s do
    match a.ability with
    | .static (.additionalCost cs) cond _ => if (e.ofObj s).cond cond then costs := costs ++ cs
    | .static (.optionalCost tag cs many) cond _ =>
      if (e.ofObj s).cond cond then
        let times ← if many then number who (.optionalCost tag) 0 20
          else if ← yesNo who (.optionalCost tag) then pure 1 else pure 0
        for _ in List.range times do
          costs := costs ++ cs
          info := { info with tags := info.tags ++ [tag] }
    | _ => pure ()
  -- promising a gift is choosing an opponent (702.174a)
  if info.tags.contains "gift" then
    let p ← chooseOne who (.choose s) ((e.g.opponents who).map fun p => (.player p, p))
    info := { info with promised := p }
  let body := (e.chars s).spellBody
  let setInfo (i : CastInfo) : M Unit := modify fun g => g.modifyObj s fun o => { o with cast := i }
  setInfo info
  let ctx (i : CastInfo) : Ctx := { you := who, source := s, granter := q.granter, cast := i }
  let some modes ← chooseModes s s { obj := s } body (ctx info) | illegal "no legal mode"
  costs := costs ++ modes.flatMap fun i => (body.modes[i]?.map (·.cost)).getD []
  for a in e.abilities s do
    if let .static (.perExtraMode cs) .. := a.ability then
      for _ in List.range (modes.length - 1) do costs := costs ++ cs
  let hasX := costs.any fun | .mana m => m.hasX | .life .x | .blight .x => true | _ => false
  let most := (e.abilities s).foldl (init := 99) fun m a => match a.ability with
    | .static (.xAtMost n) cond _ => if (e.ofObj s).cond cond then min m ((e.ofObj s).nat n) else m
    | _ => m
  if hasX then info := { info with x := ← number who (.valueOfX s) 0 most }
  setInfo info
  let (plain, life) ← proposeCosts who (ctx info) costs
  costs := plain
  info := { info with beheld := costs.any (· matches .behold .. | .beholdKin _) }
  setInfo info
  -- (c), (d) targets and divisions
  let mut chosen : List ModeChoice := []
  for i in modes do
    if let some m := body.modes[i]? then
      let some mc ← chooseModeTargets s s i m (ctx info) | illegal "no legal target"
      chosen := chosen ++ [mc]
  info := { info with modes := chosen }
  setInfo info
  -- (e) is it still legal to cast this?
  e := (← get).env
  let banned := (e.playerQualities who).any fun (x, cx) => match x with
    | .cantCast h => (e.withCtx cx).sat h s
    | _ => false
  require (!banned) "can't cast this"
  -- (f)–(h) costs
  let (more, less, lessMana) := e.costChanges who s
  -- a creature sacrificed for emerge or offering is chosen now, and sacrificed as costs are paid
  let mut less := less
  let mut lessBy : ManaCost := lessMana
  let mut victims : List ObjId := []
  let mut helpers : List ObjId := []
  for x in costs do
    if let .tapToReduce f := x then
      let ec := e.withCtx (ctx info)
      let opts := (e.visible .battlefield).filter fun o =>
        e.controller o == who && !(e.g.obj o).tapped && ec.sat f o
      for o in ← choose who (.costObjects s "tap") (opts.map fun o => (.object o, o)) 0 1 do
        helpers := helpers ++ [o]
        less := less + ((e.readStat .power o).getD 0).toNat
    if let .sacrificeToReduce f byCost := x then
      let ec := e.withCtx (ctx info)
      let opts := (e.visible .battlefield).filter fun o =>
        e.controller o == who && ec.sat f o && !victims.contains o
      let some o ← chooseOne who (.costObjects s "sacrifice") (opts.map fun o => (.object o, o))
        | illegal "nothing to sacrifice"
      victims := victims ++ [o]
      if byCost then lessBy := lessBy ++ ((e.chars o).manaCost).getD [] else less := less + e.manaValue o
  costs := costs.filter fun x => !(x matches .sacrificeToReduce .. | .tapToReduce _)
  let paid ← payAll act who (ctx info) costs (.cast s) (more + tax) less (e.anyManaFor who q s) lessBy
    life
  let now ← get
  require (helpers.all fun o => !(now.obj o).tapped) "it's already tapped"
  let _ ← tapObjs helpers
  let gone ← sacrificeObjs who victims
  require (gone.length == victims.length) "it's no longer there"
  info := { (← get).paidWith info (paid.objs ++ gone) with
    manaSpent := paid.mana.map (·.type), manaFrom := (paid.mana.filterMap (·.source)).eraseDups
    tags := info.tags ++ List.replicate (paid.life / 2) "paid life" }
  setInfo info
  -- (i) the spell has been cast
  let e₁ := (← get).env
  let quick := (e₁.chars s).hasType .instant || (e₁.chars s).hasType .sorcery
  modify fun g => { g with lasting := g.lasting.filter fun l =>
    -- an effect that lasts until its source is cast from exile ends now
    !(l.duration == .untilCast && (l.ctx.source == card || (g.obj l.ctx.source).movedTo == some card)) }
  modify fun g => g.modifyPlayer who fun p => { p with
    hasCast := true
    stats := { p.stats with
      spellsCast := p.stats.spellsCast + 1
      instantsAndSorceriesCast := p.stats.instantsAndSorceriesCast + if quick then 1 else 0
      manaOnSpells := p.stats.manaOnSpells + paid.mana.length }
    commanderCasts := if fromZone == .command then
        addCount p.commanderCasts (e₀.g.obj card).card.name 1 else p.commanderCasts }
  -- riders on the mana that was spent (106.6)
  for u in paid.mana do
    let eu := match u.source with | some o => e₁.ofObj o | none => e₁
    if u.rider.givesHaste.any fun f => eu.sat f s then
      modify fun g => { g with
        clock := g.clock + 1
        lasting := g.lasting ++ [{
          id := g.clock, kind := .modify [s] [.addAbility (.keyword { kind := .haste })]
          ctx := { you := who, source := s }, timestamp := g.clock, duration := .endOfTurn
          turn := g.turn }] }
    if u.rider.copies.any fun f => eu.sat f s then
      let src := u.source.getD s
      modify fun g => { g with pending := g.pending ++ [{
        body := Body.of (.copySpell .event 1), key := { obj := src, index := 998 }
        ctx := { you := who, source := src, event := { object := some s, player := some who } } }] }
  -- casting the copy of a prepare spell makes the permanent unprepared (723.3c)
  let old := e₀.g.obj card
  if let (.copy, some o) := (old.kind, old.exiledBy) then
    modify fun g => g.modifyObj o fun ob =>
      { ob with designations := ob.designations.filter (· != "prepared") }
  let targeted := (chosen.flatMap fun m => m.targets.flatten).eraseDups
  let spent := (e₁.g.player who).stats.manaOnSpells
  let named := body.dilemma who s modes ++
    if q.tag == "warped" then [.did .warp who (some s) none 0 []] else []
  notice e₁ (.cast who s :: .spentOnSpells who spent (spent + paid.mana.length) ::
    targetFacts e₁ who s targeted ++ named)
  doneCasting
  return s

/-- Play a land: a special action that doesn't use the stack (116.2a). -/
@[cr "305.1" "305.2" "305.4" "116.2a" "505.6b" "712.12"]
def playLand (who : PlayerId) (card : ObjId) (q : Permission) : M Unit := do
  let e := (← get).env
  if q.oncePerType then
    if let some src := e.onceSource card then
      require (!e.g.typesPlayed.contains (src, .land)) "already played a land this way"
      modify fun g => { g with typesPlayed := g.typesPlayed ++ [(src, .land)] }
  usePermission who card q
  let r ← moveAll [{ obj := card, dest := .battlefield, under := some who, back := q.back
                     cause := .play, by_ := some who }]
  modify fun g => g.modifyPlayer who fun p =>
    { p with stats.landsPlayed := p.stats.landsPlayed + 1 }
  if let [some o] := r then notice e [.playedLand who o]

/-! ## Putting abilities on the stack -/

/-- Activate an ability that isn't a mana ability (602.2). -/
@[cr "702.122b" "702.122c" "702.142b" "702.171c" "702.177b" "700.10" "602.2" "602.2a" "602.2b" "606.3" "606.4" "113.7a" "107.3k" "702.29a" "702.29c"]
def activateAbility (act : ManaActivator) (who : PlayerId) (i : AbilityInst) (a : Activated) :
    M ObjId := do
  let o := i.key.obj
  let g ← get
  let base : Ctx := { ctxFor g who o i.granter with cast := {} }
  let (g, s) := g.newObj fun id =>
    { id, kind := .ability, owner := who, controller := who, zone := .stack
      card := { front := {} }, timestamp := g.clock
      text := some { body := a.body, ctx := base, key := i.key } }
  -- a card in a hidden zone whose ability is activated is revealed (602.2a)
  set { g.learn (List.range g.numPlayers) [o] with casting := true }
  -- an exhaust ability counts as soon as someone begins to activate it (702.177b)
  if a.deed == some .exhaust then
    modify fun g => { g with deeds := g.deeds ++ [{ deed := .exhaust, who, what := some o }] }
  let some modes ← chooseModes s o i.key a.body base | illegal "no legal mode"
  let mut a := a
  for cost in g.env.otherCosts who i.key do
    if ← yesNo who (.optionalCost "another cost") then
      a := { a with cost }
      break
  let costs := a.cost ++ modes.flatMap fun k => (a.body.modes[k]?.map (·.cost)).getD []
  let hasX := costs.any fun | .mana m => m.hasX | .loyaltyMinusX | .removeXCounters _ => true | .life .x => true | _ => false
  let extra := g.env.loyaltyExtra who o
  let maxX := if costs.contains .loyaltyMinusX then ((g.obj o).counter .loyalty + extra).toNat else
    costs.foldl (init := 99) fun n c => match c with
      | .removeXCounters k => min n ((g.obj o).counter k)
      | _ => n
  let x ← if hasX then number who (.valueOfX o) 0 maxX else pure 0
  let mut info : CastInfo := { x }
  let (costs, life) ← proposeCosts who { base with cast := info } (combineLoyalty costs x extra)
  let mut chosen : List ModeChoice := []
  for k in modes do
    if let some m := a.body.modes[k]? then
      let some mc ← chooseModeTargets s o k m { base with cast := info } | illegal "no legal target"
      chosen := chosen ++ [mc]
  info := { info with modes := chosen }
  modify fun g => g.modifyObj s fun ob => { ob with cast := info }
  let (more, less, lessBy) := (← get).env.abilityCostChanges who i a (some s)
  let paid ← payAll act who { base with cast := info } costs (.activate o (g.env.keywordOf i.key)) more less (lessBy := lessBy)
    (life₀ := life)
  info := { (← get).paidWith info paid.objs with manaSpent := paid.mana.map (·.type) }
  modify fun g =>
    let g := g.modifyObj s fun ob => { ob with
      cast := info, text := ob.text.map fun t => { t with ctx := { t.ctx with cast := info } } }
    let loyalty : List AbilityKey := if a.cost.any (·.isLoyalty) then [{ obj := o, index := 999 }] else []
    { g with
      uses := (i.key :: loyalty).foldl (fun u k => addCount u k 1) g.uses
      spent := if a.once then g.spent ++ [i.key] else g.spent }
  let e := (← get).env
  let keyword := e.keywordOf i.key
  let cycling := keyword == some .cycling
  let helped (d : Deed) : List Fact := paid.objs.map fun x => .did d who (some x) (some o) 0 []
  -- how many loyalty counters were removed to pay for a loyalty ability
  let removed := costs.foldl (fun n c => match c with | .loyalty k => n + (-k).toNat | _ => n) 0
  let named : List Fact := a.body.dilemma who s modes ++ [.did .activate who (some o) none 0 []] ++
    (if a.cost.any (·.isLoyalty) then [.did .useLoyalty who (some o) none removed []] else []) ++
    (a.deed.map fun d => .did d who (some o) none 0 []).toList ++
    match keyword with
    | some .crew => helped .crew
    | some .saddle => helped .saddle
    | some .equip => [.did .equip who (some o) none 0 []]
    | _ => []
  let targeted := (chosen.flatMap fun m => m.targets.flatten).eraseDups
  -- the card is somewhere else by now, and its own abilities trigger from there (702.29c)
  let now ← get
  let card := ((now.obj o).movedTo).getD o
  notice e ((if cycling then [Fact.cycled who card] else []) ++ targetFacts e who s targeted ++ named)
  doneCasting
  return s

/-- Which abilities backup grants is settled as it is put on the stack: those printed below it that the
permanent still has at that time (702.165d). -/
@[cr "702.165d"]
def Effect.settleBackup (has : Ability → Bool) : Effect → Effect
  | .seq a b => .seq (a.settleBackup has) (b.settleBackup has)
  | .ite c a b => .ite c (a.settleBackup has) (b.settleBackup has)
  | .backup below => .backup (below.filter has)
  | e => e

/-- Put a triggered ability that has triggered on the stack (603.3).  If it needs targets or modes and
there are none, it's removed from the game instead (603.3c, 603.3d). -/
@[cr "603.3" "603.3a" "603.3c" "603.3d" "113.2c" "113.8"]
def putTriggered (t : Pending) : M Unit := do
  let g₀ ← get
  let who := t.ctx.you
  if (g₀.player who).lost then return
  let now := ((g₀.env.chars t.ctx.source).abilities.map (·.ability))
  let body := { t.body with modes := t.body.modes.map fun m => { m with effect := m.effect.settleBackup now.contains } }
  let t := { t with body }
  let (g, s) := g₀.newObj fun id =>
    { id, kind := .ability, owner := who, controller := who, zone := .stack
      card := { front := {} }, timestamp := g₀.clock
      text := some { body := t.body, ctx := t.ctx, condition := t.condition, key := t.key
                     triggered := true } }
  set g
  let src := t.ctx.source
  let some modes ← chooseModes s src t.key t.body t.ctx | set g₀; return
  let mut chosen : List ModeChoice := []
  for k in modes do
    if let some m := t.body.modes[k]? then
      let some mc ← chooseModeTargets s src k m t.ctx | set g₀; return
      chosen := chosen ++ [mc]
  modify fun g => g.modifyObj s fun ob => { ob with cast := { t.ctx.cast with modes := chosen } }
  let targeted := (chosen.flatMap fun m => m.targets.flatten).eraseDups
  let e := (← get).env
  notice e (targetFacts e who s targeted ++ t.body.dilemma who s modes)

/-! ## Changing and copying -/

/-- Let a player choose new targets for a spell or ability on the stack.  "Change the targets" changes all
of them or none, "change a target" only one. -/
@[cr "115.7" "115.7a" "115.7b" "115.7c" "115.7d" "707.10c" "707.12"]
def rechooseTargets (who : PlayerId) (s : ObjId) (how : TargetChange := .new) : M Unit := do
  let g ← get
  let ob := g.obj s
  let e := g.env
  let (body, c) := match ob.text with
    | some t => (t.body, t.ctx)
    | none => ((e.chars s).spellBody, ({ you := ob.controller, source := s, cast := ob.cast } : Ctx))
  let mut modes : List ModeChoice := []
  let mut moved := false
  let mut stuck := false
  for mc in ob.cast.modes do
    let specs := (body.modes[mc.index]?.map (·.targets)).getD []
    let mut targets : List (List Target) := []
    for (old, slot) in mc.targets.zipIdx do
      let spec := specs[slot]?.getD {}
      let mut new : List Target := []
      for t in old do
        let ec := e.withCtx { c with targets }
        let others := (ec.legalTargets s c.source spec).filter fun x =>
          x != t && !old.contains x && !new.contains x
        let opts := match how with
          | .all => others
          | .one => if moved then [t] else t :: others
          | .any | .new => t :: others
        let pick := (← chooseOne who (.target s slot) (opts.map fun x => (x.choice, x))).getD t
        if pick == t then stuck := true else moved := true
        new := new ++ [pick]
      targets := targets ++ [new]
    modes := modes ++ [{ mc with targets }]
  -- if one of the targets can't be changed, none of them are (115.7a)
  if how == .all && stuck then return
  modify fun g => g.modifyObj s fun o => { o with cast := { o.cast with modes } }
  let changed := (modes.flatMap (·.targets.flatten)).filter fun t =>
    !(ob.cast.modes.flatMap (·.targets.flatten)).contains t
  notice e (changed.map fun t => .targeted t s)

/-- Copy a spell or ability on the stack (707.10).  The copy isn't cast. -/
@[cr "707.10" "707.10a" "707.10b" "707.10c" "707.2" "707.10g"]
def copyOnStack (who : PlayerId) (s : ObjId) (n : Nat) : M (List ObjId) := do
  let ob := (← get).obj s
  if ((← get).env.chars s).quality .cantBeCopied then return []
  let mut made : List ObjId := []
  for _ in List.range n do
    let (g, id) := (← get).newObj fun id =>
      { id, kind := if ob.kind == .ability then .ability else .copy
        owner := who, controller := who, zone := .stack, card := ob.card, back := ob.back
        copyOf := ob.copyOf, faceDown := ob.faceDown, chosenType := ob.chosenType
        cast := ob.castOfCopy
        text := ob.text.map fun t => { t with ctx := { t.ctx with you := who } } }
    set g
    made := made ++ [id]
    rechooseTargets who id
  return made

/-- Could this be the target of every instance of "target" in a spell or ability, if `who` controlled it?
(707.10d) -/
@[cr "707.10d" "707.10e"]
def Env.couldTarget (e : Env) (who : PlayerId) (s : ObjId) (t : Target) : Bool :=
  let ob := e.g.obj s
  let (body, c) := match ob.text with
    | some t => (t.body, t.ctx)
    | none => ((e.chars s).spellBody, ({ you := who, source := s, cast := ob.cast } : Ctx))
  let specs := ob.cast.modes.flatMap fun mc => (body.modes[mc.index]?.map (·.targets)).getD []
  !specs.isEmpty && specs.all fun spec => (e.withCtx { c with you := who }).canTarget s c.source spec t

/-- Copy a spell or ability once for each of these, with that as its only target (707.10d, 707.10e). -/
@[cr "707.10d" "707.10e"]
def copyAimedAt (who : PlayerId) (s : ObjId) (ts : List Target) : M (List ObjId) := do
  let e := (← get).env
  let ob := e.g.obj s
  if (e.chars s).quality .cantBeCopied then return []
  let ts ← order who .orderCards ((ts.filter (e.couldTarget who s)).map fun t => (t.choice, t))
  let mut made : List ObjId := []
  for t in ts do
    let modes := ob.cast.modes.map fun mc => { mc with targets := mc.targets.map (·.map fun _ => t) }
    let cast : CastInfo := { ob.castOfCopy with modes }
    let (g, id) := (← get).newObj fun id =>
      { id, kind := if ob.kind == .ability then .ability else .copy
        owner := who, controller := who, zone := .stack, card := ob.card, back := ob.back
        copyOf := ob.copyOf, faceDown := ob.faceDown, cast
        text := ob.text.map fun x => { x with ctx := { x.ctx with you := who } } }
    set g
    made := made ++ [id]
    notice (← get).env [.targeted t id]
  return made

end MTG
