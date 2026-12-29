import MTG.Resolve

/-!
# Combat (506–511)
-/

namespace MTG

open M

/-! ## Declaring attackers -/

/-- Can this creature attack at all?  Checks restrictions that concern the creature alone. -/
@[cr "508.1a" "508.1c" "302.6" "702.3b" "702.10b" "506.2"]
def Env.canAttack (e : Env) (p : PlayerId) (o : ObjId) : Bool :=
  let c := e.chars o
  let ob := e.g.obj o
  c.isCreature && !c.hasType .battle && c.controller == p && !ob.phasedOut && !ob.tapped &&
  (!ob.sick || c.hasKeyword .haste) && (!c.hasKeyword .defender || c.quality .attacksDespiteDefender) &&
  !c.quality .cantAttack && !e.playerHas p .cantAttack

/-- Players who goaded this creature. -/
def Env.goaders (e : Env) (o : ObjId) : List PlayerId :=
  (e.chars o).qualities.filterMap fun | (.goadedBy p, _) => some p | _ => none

/-- Players this creature has to attack if able. -/
def Env.mustAttackPlayers (e : Env) (o : ObjId) : List PlayerId :=
  (e.chars o).qualities.filterMap fun | (.mustAttackPlayer p, _) => some p | _ => none

/-- Is anything requiring this creature to attack? -/
@[cr "506.7"]
def Env.hasToAttack (e : Env) (o : ObjId) : Bool :=
  (e.chars o).quality .mustAttack || !(e.goaders o).isEmpty || !(e.mustAttackPlayers o).isEmpty

/-- May this creature attack `d`, as far as rules about whom it can attack go? -/
@[cr "508.1c" "101.2"]
def Env.mayAttack (e : Env) (o : ObjId) (d : Defender) : Bool :=
  !(e.g.statics e.v).any fun (_, c, s) => match s with
    | .cantAttackYou f => d == .player c.you && (e.withCtx c).sat f o
    | _ => false

/-- How many creatures can attack this each combat, if there is a limit. -/
def Env.attackLimit (e : Env) : Defender → Option Nat
  | .player _ => none
  | .object o => (e.chars o).qualities.foldl (init := none) fun m (q, _) => match q with
    | .attackedByAtMost n => some (match m with | some k => min k n | none => n)
    | _ => m

/-- Do the rules about more than one attacker allow this declaration?  A creature that can't attack alone needs
company, and some planeswalkers can't be attacked by too many. -/
@[cr "508.1c" "506.5"]
def Env.attackTogether (e : Env) (as : List (ObjId × Defender)) : Bool :=
  (as.length != 1 || as.all fun (o, _) => !(e.chars o).quality .cantAttackAlone) &&
  as.all fun (_, d) => (e.attackLimit d).all ((as.filter (·.2 == d)).length ≤ ·)

/-- Costs that effects demand for attacking or for blocking: who has to pay for which creatures. -/
@[cr "508.1h" "509.1d"]
def Env.taxes (e : Env) (blocking : Bool) : List (Ctx × Filter × Bool × List Cost) :=
  (e.g.statics e.v).filterMap fun (_, c, s) => match s with
    | .attackCost f onlyYou cs => if blocking then none else some (c, f, onlyYou, cs)
    | .blockCost f cs => if blocking then some (c, f, false, cs) else none
    | _ => none

/-- What has to be paid for this creature to attack `d`, or to block (`d := none`). -/
def Env.taxOn (e : Env) (ts : List (Ctx × Filter × Bool × List Cost)) (o : ObjId)
    (d : Option Defender) : List (Ctx × List Cost) :=
  ts.filterMap fun (c, f, onlyYou, cs) =>
    if (!onlyYou || d == some (.player c.you)) && (e.withCtx c).sat f o then some (c, cs) else none

/-- Is this a legal declaration?  Each creature attacks one thing, and every requirement that can be
met is met.  The few restrictions that concern more than one creature are lifted by leaving some at home, so
requirements can be checked one creature at a time (508.1d): a creature has to attack only if it could be
added to the declaration, or go where there is still room.  Nobody has to pay a cost to attack in order to
meet a requirement. -/
@[cr "508.1c" "508.1d" "701.15" "701.15a" "701.15b"]
def Env.attackLegal (e : Env) (p : PlayerId) (as : List (ObjId × Defender)) : Bool :=
  let all := e.defenders p
  let taxes := e.taxes false
  let able := (e.visible .battlefield).filter (e.canAttack p)
  (as.map (·.1)).Nodup && as.all (fun (o, d) => able.contains o && all.contains d && e.mayAttack o d) &&
  e.attackTogether as &&
  able.all fun o =>
    let others := as.filter (·.1 != o)
    let ds := all.filter fun d => (taxes.isEmpty || (e.taxOn taxes o (some d)).isEmpty) && e.mayAttack o d &&
      e.attackTogether (others ++ [(o, d)])
    let goaders := e.goaders o
    let who := e.mustAttackPlayers o
    let must := e.hasToAttack o
    match as.find? (·.1 == o) with
    | none => !must || ds.isEmpty
    | some (_, d) =>
      -- a goaded creature attacks someone other than the goading player if able
      let bad : Defender → Bool | .player q => goaders.contains q | .object _ => false
      let wanted := ds.filter fun | .player q => who.contains q | .object _ => false
      (!bad d || ds.all bad) && (wanted.isEmpty || wanted.contains d)

/-- A declaration that is always legal: only the creatures that must attack do so. -/
def Env.forcedAttack (e : Env) (p : PlayerId) : List (ObjId × Defender) :=
  let able := (e.visible .battlefield).filter (e.canAttack p)
  -- creatures that can't attack alone come last, when there may be others
  let (shy, bold) := (able.filter e.hasToAttack).partition fun o => (e.chars o).quality .cantAttackAlone
  let add (company : Bool) (as : List (ObjId × Defender)) (o : ObjId) : List (ObjId × Defender) :=
    let goaders := e.goaders o
    let who := e.mustAttackPlayers o
    let ds := (e.defenders p).filter fun d => (e.taxOn (e.taxes false) o (some d)).isEmpty && e.mayAttack o d &&
      (company || e.attackTogether (as ++ [(o, d)]))
    let wanted := ds.filter fun | .player q => who.contains q | .object _ => false
    let good := ds.filter fun | .player q => !goaders.contains q | .object _ => true
    match (wanted ++ good ++ ds).head? with
    | some d => as ++ [(o, d)]
    | none => as
  let as := (bold ++ shy).foldl (add false) []
  -- two that can't attack alone can attack together
  let pair := (shy.take 2).foldl (add true) []
  if as.isEmpty && e.attackTogether pair then pair else as

/-- Ask until the declaration is legal; an illegal declaration is simply made again (734.1). -/
@[cr "508.1" "734.1"]
def askAttack (p : PlayerId) : Nat → M (List (ObjId × Defender))
  | 0 => return (← get).env.forcedAttack p
  | fuel + 1 => do
    let e := (← get).env
    let opts := ((e.visible .battlefield).filter (e.canAttack p)).flatMap fun o =>
      ((e.defenders p).filter (e.mayAttack o)).map fun d => (Choice.attack o d, (o, d))
    let as ← choose p .attackers opts 0 opts.length
    if e.attackLegal p as then return as else askAttack p fuel

/-! ### Banding (702.22) -/

/-- Does it have banding itself, not only "bands with other"? -/
@[cr "702.22a" "702.22b" "702.22m"]
def Env.hasBanding (e : Env) (o : ObjId) : Bool :=
  (e.chars o).keywords.any fun k => k.kind == .banding && k.quality == .any

/-- The qualities in its "bands with other" abilities. -/
def Env.bandsWith (e : Env) (o : ObjId) : List Filter :=
  (e.chars o).keywords.filterMap fun k =>
    if k.kind == .banding && k.quality != .any then some k.quality else none

/-- May these attackers form a band?  At most one creature without banding, or creatures that all have the
quality one of them bands with. -/
@[cr "702.22c"]
def Env.bandLegal (e : Env) (os : List ObjId) : Bool :=
  os.length ≥ 2 && ((os.filter (!e.hasBanding ·)).length ≤ 1 ||
    os.any fun o => (e.bandsWith o).any fun q => os.all ((e.ofObj o).sat q))

/-- Does banding let the other side divide damage among these creatures? (702.22j, 702.22k) -/
@[cr "702.22j" "702.22k"]
def Env.bandedTogether (e : Env) (os : List ObjId) : Bool :=
  os.any e.hasBanding || os.any fun o => (e.bandsWith o).any fun q =>
    (e.ofObj o).sat q o && os.any fun x => x != o && (e.ofObj o).sat q x

/-- The active player announces bands: each is a group of attackers that attack the same thing. -/
@[cr "508.1e" "702.22c" "702.22d" "702.22e" "702.22f" "702.22g" "802.3b"]
def declareBands (p : PlayerId) (as : List (ObjId × Defender)) : M (List (List ObjId)) := do
  let e := (← get).env
  let mut bands : List (List ObjId) := []
  for _ in as do
    let free := as.filter fun (o, _) => !bands.any (·.contains o)
    let opts := free.filter fun (o, d) => free.any fun (x, d') =>
      x != o && d == d' && (e.bandLegal [o, x] || !(e.bandsWith o).isEmpty)
    if opts.isEmpty then break
    let os ← choose p .band (opts.map fun (o, _) => (.object o, o)) 0 opts.length
    if os.isEmpty then break
    -- an impossible band isn't formed; the player may try again
    let prey := ((as.filter fun x => os.contains x.1).map (·.2)).eraseDups
    if e.bandLegal os && prey.length == 1 then bands := bands ++ [os]
  return bands

/-- The active player declares attackers (508.1). -/
@[cr "508.1g" "508.1h" "508.1i" "508.1j" "701.43d" "702.154b" "702.154c" "702.154d" "508.1" "508.1a" "508.1f" "508.1k" "508.1m" "702.20b" "703.4i" "508.6"]
def declareAttackers : M Unit := do
  let p := (← get).active
  let e := (← get).env
  let mut as : List (ObjId × Defender) := []
  let mut toTap : List ObjId := []
  -- if the costs aren't paid, the whole declaration is illegal and is made again (508.1, 734.1)
  for i in List.range 6 do
    let new ← if i < 5 then askAttack p 10 else pure (e.forcedAttack p)
    let tapping := (new.map (·.1)).filter fun o => !(e.chars o).hasKeyword .vigilance
    let paid ← attempt do
      for o in tapping do modify fun g => g.modifyObj o fun ob => { ob with tapped := true }
      let taxes := e.taxes false
      for (o, d) in new do
        for (c, cs) in e.taxOn taxes o (some d) do let _ ← payAll manaAct p c cs .other
    if let .ok _ := paid then
      as := new
      toTap := tapping
      break
  let bands ← declareBands p as
  modify fun g => { g with combat := {
    attackers := as.map fun (o, d) => { obj := o, defender := d, forced := e.hasToAttack o
                                        band := bands.findIdx? (·.contains o) } } }
  modify fun g => { g with attacks := g.attacks ++ as.map fun (o, _) =>
    { who := p, obj := o, subtypes := (e.chars o).subtypes, everyCreatureType := (e.chars o).everyCreatureType } }
  modify fun g => g.modifyPlayer p fun q =>
    { q with stats.attackers := q.stats.attackers + as.length }
  for (o, _) in as do modify fun g => g.modifyObj o fun ob =>
    { ob with designations := if ob.designations.contains "attacked this turn" then ob.designations
                              else ob.designations ++ ["attacked this turn"] }
  -- optional costs to attack: exert, enlist (508.1g)
  for (o, _) in as do
    for i in e.abilities o do
      if let .static (.mayAsAttacks tag cost b) .. := i.ability then
        if ← yesNo p (.optionalCost tag) then
          let c := ctxFor e.g p o
          match ← attempt (payAll manaAct p c cost .other) with
          | .ok paid => modify fun g => { g with pending := g.pending ++
              [{ body := b, key := i.key, ctx := { c with cast := g.paidWith c.cast paid.objs } : Pending }] }
          | .error _ => pure ()
  if !as.isEmpty then notice e (.attacked p as :: toTap.map .tapped)
  let power := (as.foldl (fun n x => n + (e.chars x.1).power.getD 0) (0 : Int)).toNat
  modify fun g => g.modifyPlayer p fun q => { q with stats.attackPower := max q.stats.attackPower power }

/-! ## Declaring blockers -/

@[cr "509.1a" "702.147a"]
def Env.canBlockAtAll (e : Env) (p : PlayerId) (o : ObjId) : Bool :=
  let c := e.chars o
  let ob := e.g.obj o
  c.isCreature && !c.hasType .battle && c.controller == p && !ob.phasedOut && !ob.tapped
    && !c.quality .cantBlock

/-- Can `b` block `a`?  This is where evasion abilities are formalized. -/
@[cr "509.1b" "702.9b" "702.17b" "702.13b" "702.14c" "702.16f" "702.28b" "702.31b" "702.36b"
     "702.118b" "702.147a"]
def Env.canBlock (e : Env) (b a : ObjId) : Bool :=
  let ca := e.chars a
  let cb := e.chars b
  let has (k : KeywordKind) := ca.hasKeyword k
  let shares := ca.colors.any cb.colors.contains
  let p := e.controller b
  let lands := (e.visible .battlefield).filter fun o => (e.chars o).isLand && e.controller o == p
  (!has .flying || cb.hasKeyword .flying || cb.hasKeyword .reach) &&
  (has .shadow == cb.hasKeyword .shadow) &&
  (!has .horsemanship || cb.hasKeyword .horsemanship) &&
  (!has .fear || cb.hasType .artifact || cb.colors.contains .black) &&
  (!has .intimidate || cb.hasType .artifact || shares) &&
  (!has .skulk || (cb.power.getD 0) ≤ (ca.power.getD 0)) &&
  !(ca.keywords.any fun k => k.kind == .landwalk && lands.any ((e.ofObj a).sat k.quality)) &&
  !e.protectedFrom (.object a) b &&
  ca.qualities.all fun (q, s) => match q with
    | .cantBeBlocked => false
    | .cantBeBlockedBy f => !(e.ofObj s).sat f b
    | _ => true

/-- How many creatures must block this attacker if any do. -/
@[cr "702.111b" "509.1b"]
def Env.minBlockers (e : Env) (a : ObjId) : Nat := if (e.chars a).hasKeyword .menace then 2 else 1

/-- How many creatures may block this attacker. -/
@[cr "509.1b"]
def Env.maxBlockers (e : Env) (a : ObjId) : Nat :=
  (e.chars a).qualities.foldl (fun n (q, _) => match q with | .cantBeBlockedByMoreThan k => min n k | _ => n) 1000

/-- How many attackers this creature may block. -/
@[cr "509.1a" "509.1b"]
def Env.blockCapacity (e : Env) (b : ObjId) : Nat :=
  (e.chars b).qualities.foldl (fun n (q, _) => match q with | .blocksAdditional k => n + k | _ => n) 1

/-- The most "must be blocked if able" requirements that can be met at once: try giving each such
attacker its minimum number of blockers from those still free. -/
@[cr "509.1c"]
def Env.mostRequirements (e : Env) : List ObjId → List ObjId → Nat
  | [], _ => 0
  | a :: rest, free =>
    let skip := e.mostRequirements rest free
    let able := free.filter (e.canBlock · a)
    if e.minBlockers a == 1 then
      able.foldl (fun n b => max n (1 + e.mostRequirements rest (free.filter (· != b)))) skip
    else
      able.foldl (init := skip) fun n b => (able.filter (b < ·)).foldl (init := n) fun n c =>
        max n (1 + e.mostRequirements rest (free.filter fun x => x != b && x != c))

/-- The attackers this creature has to block and could block. -/
@[cr "509.1c" "702.39a"]
def Env.mustBlockWhich (e : Env) (p : PlayerId) (b : ObjId) : List ObjId :=
  (e.chars b).qualities.filterMap fun
    | (.mustBlock a, _) =>
      let able := (e.visible .battlefield).filter fun x => e.canBlockAtAll p x && e.canBlock x a
      if e.g.combat.attackers.any (fun x => x.obj == a && e.defendingPlayer x.defender == p)
        && able.contains b && able.length ≥ e.minBlockers a then some a else none
    | _ => none

/-- Is this a legal declaration of blockers by `p`? -/
@[cr "509.1a" "509.1b" "509.1c" "702.111b"]
def Env.blocksLegal (e : Env) (p : PlayerId) (bs : List (ObjId × ObjId)) : Bool :=
  let mine := e.g.combat.attackers.filter fun a => e.defendingPlayer a.defender == p
  let blockersOf (a : ObjId) := (bs.filter (·.2 == a)).map (·.1)
  let used := (bs.map (·.1)).eraseDups
  let able := (e.visible .battlefield).filter (e.canBlockAtAll p)
  -- nobody has to pay a cost to block in order to meet a requirement
  let taxes := e.taxes true
  let free := if taxes.isEmpty then able else able.filter fun b => (e.taxOn taxes b none).isEmpty
  let required := (mine.map (·.obj)).filter fun a => (e.chars a).quality .mustBeBlocked
  bs.Nodup &&
  bs.all (fun (b, a) => able.contains b && mine.any (·.obj == a) && e.canBlock b a) &&
  used.all (fun b => (bs.filter (·.1 == b)).length ≤ e.blockCapacity b) &&
  -- creatures that must block a certain attacker do so, unless they block another such attacker
  free.all (fun b =>
    let must := e.mustBlockWhich p b
    must.isEmpty || bs.any fun (b', a) => b' == b && must.contains a) &&
  mine.all (fun a => let n := (blockersOf a.obj).length
    n == 0 || n ≥ e.minBlockers a.obj && n ≤ e.maxBlockers a.obj) &&
  (required.isEmpty ||
    (required.filter fun a => !(blockersOf a).isEmpty).length ≥ e.mostRequirements required free)

/-- Block as many required attackers as possible, one after another. -/
def Env.forcedBlocks (e : Env) (p : PlayerId) : List (ObjId × ObjId) :=
  let taxes := e.taxes true
  let all := (e.visible .battlefield).filter fun b => e.canBlockAtAll p b && (e.taxOn taxes b none).isEmpty
  -- first the creatures that must block a certain attacker, with helpers if it has menace
  let provoked := all.filterMap fun b => (e.mustBlockWhich p b).head?.map (b, ·)
  let helpers := provoked.flatMap fun (_, a) =>
    let n := e.minBlockers a - (provoked.filter (·.2 == a)).length
    ((all.filter fun x => !provoked.any (·.1 == x) && e.canBlock x a).take n).map (·, a)
  let start := (provoked ++ helpers).eraseDups
  let free := all.filter fun b => !start.any (·.1 == b)
  let required := ((e.g.combat.attackers.filter fun a => e.defendingPlayer a.defender == p).map
    (·.obj)).filter fun a => (e.chars a).quality .mustBeBlocked
  (required.foldl (init := (start, free)) fun (bs, free) a =>
    if bs.any (·.2 == a) then (bs, free) else
    let pick := (free.filter (e.canBlock · a)).take (e.minBlockers a)
    if pick.length < e.minBlockers a then (bs, free)
    else (bs ++ pick.map (·, a), free.filter (!pick.contains ·))).1

@[cr "509.1" "734.1"]
def askBlocks (p : PlayerId) : Nat → M (List (ObjId × ObjId))
  | 0 => return (← get).env.forcedBlocks p
  | fuel + 1 => do
    let e := (← get).env
    let mine := e.g.combat.attackers.filter fun a => e.defendingPlayer a.defender == p
    let opts := ((e.visible .battlefield).filter (e.canBlockAtAll p)).flatMap fun b =>
      (mine.filter fun a => e.canBlock b a.obj).map fun a => (Choice.block b a.obj, (b, a.obj))
    let bs ← choose p .blockers opts 0 opts.length
    if e.blocksLegal p bs then return bs else askBlocks p fuel

/-- Each defending player declares blockers (509.1, 802.4). -/
@[cr "509.1" "509.1d" "509.1e" "509.1f" "509.1g" "509.1h" "509.1i" "509.2a" "703.4j" "802.4" "802.4a"]
def declareBlockers : M Unit := do
  let g ← get
  let mut all : List (ObjId × ObjId) := []
  for p in g.apnap do
    if p != g.active && g.combat.attackers.any fun a => g.env.defendingPlayer a.defender == p then
      let e := (← get).env
      for i in List.range 6 do
        let new ← if i < 5 then askBlocks p 10 else pure (e.forcedBlocks p)
        let paid ← attempt do
          let taxes := e.taxes true
          for o in (new.map (·.1)).eraseDups do
            for (c, cs) in e.taxOn taxes o none do let _ ← payAll manaAct p c cs .other
        if let .ok _ := paid then
          all := all ++ new
          break
  let blocks := all
  let e := (← get).env
  modify fun g => { g with combat.attackers := g.combat.attackers.map fun a =>
    -- what blocks one creature in a band blocks all of them (702.22h)
    let mates := (g.combat.attackers.filter fun x => x.band.isSome && x.band == a.band).map (·.obj)
    let bs := ((blocks.filter fun b => b.2 == a.obj || mates.contains b.2).map (·.1)).eraseDups
    { a with blockers := bs, blocked := !bs.isEmpty } }
  let facts := ((← get).combat.attackers).map fun a =>
    if a.blocked then Fact.blocked a.obj a.blockers else .unblocked a.obj a.defender
  let each := (blocks.map (·.1)).eraseDups.map fun b =>
    Fact.blocks b ((blocks.filter (·.1 == b)).map (·.2))
  notice e (facts ++ each)

/-! ## Combat damage -/

/-- Divide damage among creatures as the player likes; the last one gets what is left. -/
@[cr "510.1c" "510.1d"]
def splitDamage (who : PlayerId) (src : ObjId) (n : Nat) : List ObjId → M (List Damage)
  | [] => return []
  | [o] => return [{ src, to := .object o, n, combat := true }]
  | o :: os => do
    let k ← number who (.damageAssignment src (some (.object o))) 0 n
    return { src, to := .object o, n := k, combat := true } :: (← splitDamage who src (n - k) os)

/-- What an attacking creature is attacking right now, if it's still there (506.4c). -/
@[cr "506.4c" "510.1b"]
def Env.defenderTarget (e : Env) (d : Defender) : Option Target :=
  match d with
  | .player p => if (e.g.player p).lost then none else some (.player p)
  | .object o =>
    let c := e.chars o
    if (e.g.obj o).live && !(e.g.obj o).phasedOut && (c.hasType .planeswalker || c.hasType .battle) then
      some (.object o) else none

/-- How much combat damage a creature assigns: as much as its power, unless an effect says otherwise. -/
@[cr "510.1a"]
def Env.strength (e : Env) (o : ObjId) : Nat :=
  let others := (e.chars o).qualities.filterMap fun | (.assignsWith s, _) => some s | _ => none
  -- "as though its power were positive" matters only as long as nothing says to use another number
  let other := (others.find? (· != .absPower)).orElse fun _ => others.head?
  ((e.readStat (other.getD .power) o).getD 0).toNat

/-- "Trample over planeswalkers" is trample with `n := 1`. -/
def Env.tramplesOver (e : Env) (o : ObjId) : Bool :=
  (e.chars o).keywords.any fun k => k.kind == .trample && k.n == 1

/-- How one attacking creature assigns its combat damage (510.1b, 510.1c, 702.19).  `sofar` is what
other creatures have been assigned to deal in the same step. -/
@[cr "510.1a" "510.1b" "510.1c" "702.19b" "702.19c" "702.19d" "702.19e" "702.19f" "702.22j" "702.2c"]
def assignAttacker (e : Env) (a : Attacker) (sofar : List Damage) : M (List Damage) := do
  let c := e.chars a.obj
  let who := e.controller a.obj
  let pow := e.strength a.obj
  if pow == 0 then return []
  let target := if a.gone then none else e.defenderTarget a.defender
  let past := e.tramplesOver a.obj
  let walker : Option ObjId := match a.defender with
    | .object o => if (e.g.obj o).zone == .battlefield && !(e.chars o).hasType .battle ||
        (e.chars o).hasType .planeswalker then some o else none
    | .player _ => none
  -- once the planeswalker it attacks has been removed from combat, its damage may go to the player (702.19e)
  let target := if target.isNone && past && walker.isSome then
      some (Target.player (e.defendingPlayer a.defender)) else target
  let one (t : Target) (n : Nat) : List Damage :=
    if n == 0 then [] else [{ src := a.obj, to := t, n, combat := true }]
  let hit (n : Nat) : M (List Damage) := do
    match target with
    | some (.object w) =>
      -- damage beyond the planeswalker's loyalty may be assigned to its controller (702.19c)
      let already := ((sofar.filter (·.to == .object w)).map (·.n)).sum
      let need := (e.g.obj w).counter .loyalty - already
      if past && n > need && (e.chars w).hasType .planeswalker then
        let p := Target.player (e.controller w)
        let more ← number who (.damageAssignment a.obj (some p)) 0 (n - need)
        return one (.object w) (n - more) ++ one p more
      return one (.object w) n
    | some t => return one t n
    | none => return []
  if !a.blocked then return ← hit pow
  let trample := c.hasKeyword .trample
  match a.blockers with
  | [] => if trample then hit pow else return []
  | bs =>
    -- with banding among the blockers, the defending player divides the damage (702.22j)
    if e.bandedTogether bs then
      return ← splitDamage (e.defendingPlayer a.defender) a.obj pow bs
    let lethal := bs.map fun b => (b, e.lethal b (c.hasKeyword .deathtouch))
    let needed := lethal.foldl (fun n x => n + x.2) 0
    let over ← if trample && target.isSome && pow > needed then
        number who (.damageAssignment a.obj target) 0 (pow - needed) else pure 0
    if over == 0 then splitDamage who a.obj pow bs
    else
      -- damage can reach the defender only once every blocker has been assigned lethal damage
      let extra ← splitDamage who a.obj (pow - needed - over) bs
      return (← hit over) ++ (lethal.zip extra).map fun ((b, l), d) =>
        { src := a.obj, to := .object b, n := l + d.n, combat := true }

@[cr "510.1a" "510.1d" "702.22k"]
def assignBlocker (e : Env) (b : ObjId) : M (List Damage) := do
  let pow := e.strength b
  if pow == 0 then return []
  let as := (e.g.combat.attackers.filter (·.blockers.contains b)).map (·.obj)
  -- with banding among the attackers, the active player divides the damage (702.22k)
  splitDamage (if e.bandedTogether as then e.g.active else e.controller b) b pow as

/-- The combat damage step (510).  If any creature in combat has first strike or double strike and no
damage has been dealt yet, this becomes the first of two steps (510.4). -/
@[cr "510.1" "510.1e" "510.2" "510.4" "702.4b" "702.4c" "702.4d" "702.7b" "702.7c" "703.4k" "703.4m"]
def combatDamage : M Unit := do
  let g ← get
  let e := g.env
  let blockers := (g.combat.attackers.flatMap (·.blockers)).eraseDups
  let inCombat := g.combat.attackers.map (·.obj) ++ blockers
  let quick (o : ObjId) := (e.chars o).hasKeyword .firstStrike || (e.chars o).hasKeyword .doubleStrike
  let first := g.step == .firstStrikeDamage
  let strikes (o : ObjId) : Bool :=
    if first then quick o
    else !g.combat.struckFirst.contains o || (e.chars o).hasKeyword .doubleStrike
  let mut ds : List Damage := []
  -- creatures that trample over planeswalkers count what the others do
  let (last, others) := g.combat.attackers.partition (e.tramplesOver ·.obj)
  for a in others ++ last do
    if strikes a.obj then ds := ds ++ (← assignAttacker e a ds)
  for b in blockers do
    if strikes b then ds := ds ++ (← assignBlocker e b)
  if first then modify fun g => { g with combat.struckFirst := inCombat.filter quick }
  let _ ← dealDamage ds

/-- Must the coming combat damage step be split in two? -/
@[cr "510.4" "702.4b" "702.7b"]
def Env.needsFirstStrikeStep (e : Env) : Bool :=
  let blockers := e.g.combat.attackers.flatMap (·.blockers)
  (e.g.combat.attackers.map (·.obj) ++ blockers).any fun o =>
    (e.chars o).hasKeyword .firstStrike || (e.chars o).hasKeyword .doubleStrike

end MTG
