import MTG.Layers

/-!
# Events

Everything that happens in the game goes through this file.  An event is first modified by
replacement and prevention effects (614–616), then performed, and finally shown to every triggered
ability (603).  Things that happen simultaneously are performed as one batch.
-/

namespace MTG

open M

/-! ## Triggered abilities -/

/-- The number of the last chapter of a Saga. -/
@[cr "715.2c" "715.2d"]
def Chars.finalChapter (c : Chars) : Nat :=
  c.abilities.foldl (init := 0) fun n a => match a.ability with
    | .triggered { event := .chapter ns, .. } => ns.foldl max n
    | _ => n

/-- The simple events that a trigger condition is made of. -/
def Trigger.parts : Trigger → List Trigger
  | .either a b => a.parts ++ b.parts
  | t => [t]

/-- Triggers that look back in time: they use the abilities and characteristics that existed just
before the event. -/
@[cr "603.10" "603.10a"]
def Trigger.looksBack : Trigger → Bool
  | .leaves _ | .dies _ | .sacrifices _ _ | .putIntoGraveyard _ (some .battlefield)
  | .losesGame _ | .lastCounterRemoved _ _ => true
  | .does _ d .. => d.looksBack
  | .oneOrMore t => t.looksBack
  | _ => false

/-- How many times a trigger condition matches what just happened, and what each match remembers.
`before` and `after` are the two positions seen by the ability's source. -/
@[cr "106.12a" "122.7" "732.1a" "508.3e" "509.3e" "506.6" "702.122e" "702.134c" "702.142b" "702.149c" "603.2" "603.2c" "603.2e" "603.2g" "603.6" "603.6a" "603.6b" "603.6c" "603.6d" "508.3a"
     "508.3b" "508.3c" "508.3d" "509.3a" "509.3b" "509.3c" "509.3d" "120.3" "119.9" "121.2"
     "700.4" "700.13" "700.14" "709.5h" "709.5i" "702.140d" "715.2b" "603.7a"]
def Trigger.matches (before after : Env) (t : Trigger) (fact : Fact) : List EventInfo :=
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
    | .object o => if obj.any (after.sat · o) then [{ object := some o, source := some s, amount := n }] else []
    | .player p => if pl.any fun w => (after.players w).contains p then
        [{ player := some p, source := some s, amount := n }] else []
  | .attacksUnblocked f, .unblocked a _ => if after.sat f a then [{ object := some a }] else []
  | .dealsDamage src obj pl combat, .damaged s to n c =>
    if !(after.sat src s) || (combat.isSome && combat != some c) then [] else
    match to with
    | .object o => match obj with
      | some f => if after.sat f o then
          [{ object := some o, source := some s, amount := n
             player := some (after.controller o) }] else []
      | none => []
    | .player p => match pl with
      | some w => if (after.players w).contains p then
          [{ player := some p, source := some s, amount := n }] else []
      | none => []
  | .casts w f, .cast p o =>
    if (after.players w).contains p && after.sat f o then
      [{ object := some o, player := some p
         amount := (after.g.obj o).cast.manaSpent.length }] else []
  | .becomesTarget f w, .targeted (.object o) s =>
    if after.sat f o && (after.players w).contains (after.controller s) then
      [{ object := some o, source := some s, player := some (after.controller s) }] else []
  | .gainsLife w, .gainedLife p n | .losesLife w, .lostLife p n =>
    if (after.players w).contains p then [{ player := some p, amount := n }] else []
  | .draws w, .drew p o =>
    if (after.players w).contains p then [{ player := some p, object := some o }] else []
  | .discards w f, .discarded p old new =>
    if (after.players w).contains p && after.sat f old then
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
    let fits (f : Filter) (o : Option ObjId) : Bool := match o with
      | some o => e.sat f o
      | none => f == .any
    if d == d' && (e.players w).contains p && fits f what && fits h to then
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
    hit.eraseDups.map fun q => { player := some q, amount := hit.count q }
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
  | _, _ => []

/-- The facts as this trigger condition counts them.  "Deals damage", without saying to what, happens
once for each source, however many recipients share the damage. -/
@[cr "603.2c"]
def Trigger.group (t : Trigger) (facts : List Fact) : List Fact :=
  match t with
  | .dealsDamage _ (some .any) (some .each) _ => facts.foldl (init := []) fun done f => match f with
    | .damaged s _ n c =>
      if done.any fun | .damaged s' _ _ c' => s == s' && c == c' | _ => false then
        done.map fun
          | .damaged s' to n' c' => .damaged s' to (if s == s' && c == c' then n' + n else n') c'
          | f => f
      else done ++ [f]
    | _ => done ++ [f]
  | _ => facts

/-- What a trigger condition finds among facts that happened at the same time, each time with the facts that
count for it. -/
@[cr "603.2c"]
def Trigger.finds (before after : Env) (facts : List Fact) (t : Trigger) : List (EventInfo × List Fact) :=
  let each (t : Trigger) := (t.group facts).flatMap fun f => (t.matches before after f).map (·, [f])
  match t with
  | .oneOrMore t =>
    let all := t.parts.flatMap each
    match all with
    | [] => []
    | (first, _) :: _ =>
      [({ first with amount := all.length, others := all.filterMap fun (ev, _) => ev.newObject.or ev.object },
        all.flatMap (·.2))]
  | t => each t

/-- Every triggered ability that is functioning (113.6). -/
@[cr "113.6" "603.1" "603.2f"]
def Env.triggers (e : Env) : List (AbilityInst × Ctx × Triggered) :=
  e.g.viewScope.flatMap fun o =>
    let ob := e.g.obj o
    if ob.phasedOut then [] else
    ((e.chars o).allAbilities o).filterMap fun a => match a.ability with
      | .triggered t =>
        if t.zones.contains ob.zone then
          some (a, ctxFor e.g (e.controller o) o a.granter, t) else none
      | _ => none

/-- Find the abilities that trigger on a batch of simultaneous facts.  They will be put on the stack
the next time a player would receive priority. -/
@[cr "702.179c" "702.179d" "603.2" "603.2a" "603.2c" "603.2d" "603.2h" "603.3" "603.4" "603.7" "603.7b" "603.10"]
def notice (before : Env) (facts : List Fact) : M Unit := do
  if facts.isEmpty then return
  for f in facts do
    if let .crime p := f then
      modify fun g => g.modifyPlayer p fun q => { q with stats.crimes := q.stats.crimes + 1 }
    -- activating an exhaust ability counts from when it is begun; see `activateAbility`
    if let .did d p what to _ _ := f then
      if !d.looksBack && d != .exhaust && d != .shuffle then
        modify fun g => { g with deeds := g.deeds ++ [{ deed := d, who := p, what, to }] }
  if facts.any fun | .moved _ _ _ .battlefield | .countersPut .. => true | _ => false then
    let now := (← get).env
    let arrived := facts.filterMap fun
      | .moved _ o _ .battlefield => if (now.chars o).isCreature then some (o, now.controller o) else none
      | _ => none
    let marked := facts.filterMap fun
      | .countersPut p o .. => if (now.chars o).isCreature then some p else none
      | _ => none
    modify fun g => { g with arrivals := g.arrivals ++ arrived }
    for p in marked.eraseDups do modify fun g => g.modifyPlayer p fun q =>
      { q with stats.countersOnCreatures := q.stats.countersOnCreatures + marked.count p }
  let g ← get
  let after : Env := { g, v := g.view, c := before.c }
  let try1 (a : AbilityInst) (c : Ctx) (t : Triggered) (part : Trigger) : M Unit := do
      for (ev, because) in part.finds (before.withCtx c) (after.withCtx c) facts do
        let c' := { c with event := ev }
        let e := after.withCtx c'
        let g ← get
        let used := getCount g.uses a.key
        -- "do this only once each turn": it doesn't trigger if that has been done (603.2h)
        let done := g.acted.contains a.key &&
          t.body.modes.any (·.effect.has (· matches .onceEachTurn _))
        if e.cond t.whenever && e.cond t.cond && t.perTurn.all (used < ·) && !done then
          -- effects that make it trigger additional times (603.2d)
          let extra := (after.g.statics after.v).filter fun (_, c₂, s) => match s with
            | .extraTrigger cause h => c₂.you == c.you && (after.withCtx c₂).sat h c.source &&
                cause.all fun t => t.parts.any fun p =>
                  !(p.finds (before.withCtx c₂) (after.withCtx c₂) because).isEmpty
            | _ => false
          let one : Pending := { body := t.body, ctx := c', condition := t.cond, key := a.key }
          set { g with
            uses := if t.perTurn.isSome then setCount g.uses a.key (used + 1) else g.uses
            pending := g.pending ++ one :: extra.map fun _ => one }
  for (a, c, t) in after.triggers do
    for part in t.event.parts do
      if !part.looksBack then try1 a c t part
  for (a, c, t) in before.triggers do
    for part in t.event.parts do
      if part.looksBack then try1 a c t part
  -- delayed triggered abilities
  for l in g.lasting do
    if let .trigger t body once := l.kind then
      let hits := t.parts.flatMap fun part =>
        (part.finds (before.withCtx l.ctx) (after.withCtx l.ctx) facts).map (·.1)
      let hits := if once then hits.take 1 else hits
      for ev in hits do
        -- the event only replaces what the ability already remembers if it has something to say
        let ctx := if t matches .begins .. then l.ctx else { l.ctx with event := ev }
        let ctx := { ctx with put := some l.timestamp }
        modify fun g => { g with
          pending := g.pending ++
            [{ body, ctx, key := { obj := l.ctx.source, index := 100000 + l.id } : Pending }] }
      if once && !hits.isEmpty then
        modify fun g => { g with lasting := g.lasting.filter (·.id != l.id) }
  -- a player with speed gets faster when an opponent loses life during that player's turn
  let p := g.active
  let speed := getCount (g.player p).counters (.named "speed")
  let key : AbilityKey := { obj := g.objs.size + 1000000, index := p }
  if speed ≥ 1 && speed < 4 && getCount g.uses { obj := 0, index := 900 + p } == 0 &&
      facts.any (fun | .lostLife q _ => q != p | _ => false) then
    modify fun g => { g with
      uses := setCount g.uses { obj := 0, index := 900 + p } 1
      pending := g.pending ++ [{ body := Body.of (.playerCounters .you (.named "speed") 1), key
                                 ctx := { you := p, source := g.objs.size + 1000000 } : Pending }] }

/-! ## Replacement effects -/

/-- A replacement or prevention effect that is currently waiting for its event. -/
structure Waiting where
  id : Nat × Nat × Nat
  c : Ctx
  /-- for shields: the objects it was given to -/
  objs : Option (List ObjId) := none
  r : Replacement
  /-- what else happens immediately afterward (615.5) -/
  after : Option Effect := none
  deriving Inhabited

/-- Separate a replacement effect from what follows it. -/
def Replacement.split : Replacement → Replacement × Option Effect
  | .andThen r e => let (r', e') := r.split
    (r', some (match e' with | some e' => .seq e' e | none => e))
  | r => (r, none)

/-- What is left of a prevention shield after it has prevented `n` damage (615.7, 615.8). -/
@[cr "615.7" "615.8"]
def Replacement.wear (n : Nat) : Replacement → Option Replacement
  | .damage s o p c (.preventNext k) =>
    if k ≤ n then none else some (.damage s o p c (.preventNext (k - n)))
  | .damage s o p c (.redirectNext k o' p') =>
    if k ≤ n then none else some (.damage s o p c (.redirectNext (k - n) o' p'))
  | .damage _ _ _ _ .preventNextTime => none
  | .andThen r e => (r.wear n).map (.andThen · e)
  | r => some r

@[cr "614.1" "614.2" "614.4" "615.1" "615.3"]
def Env.waiting (e : Env) : List Waiting :=
  let fromStatics := (e.g.statics e.v).filterMap fun (a, c, s) => match s with
    | .replacement r => some { id := (a.key.obj + 1, a.key.granter, a.key.index), c
                               r := r.split.1, after := r.split.2 }
    | _ => none
  let fromLasting := e.g.lasting.filterMap fun l => match l.kind with
    | .replacement objs r => some { id := (0, 0, l.id), c := l.ctx, objs
                                    r := r.split.1, after := r.split.2 }
    | _ => none
  fromStatics ++ fromLasting

/-- The rest of a replacement effect that has just been applied follows immediately.  Its source is the
object with the ability, and its controller is that object's controller now (603.7f, 615.5). -/
@[cr "603.7f" "615.5"]
def Waiting.follow (w : Waiting) (event : EventInfo) : M Unit := do
  if let some e := w.after then
    modify fun g => { g with followUps := g.followUps ++ [({ w.c with event, began := g.clock }, e)] }

/-- Does the effect's description of an affected object fit `o`?  For a shield given to certain
objects, "self" in the description means each of them. -/
def Waiting.covers (w : Waiting) (e : Env) (f : Filter) (o : ObjId) : Bool :=
  match w.objs with
  | none => (e.withCtx w.c).sat f o
  | some os => os.contains o && (e.withCtx { w.c with source := o }).sat f o

@[cr "701.10g" "614.1a"]
def Change.apply (n : Nat) : Change → Nat
  | .times k => n * k
  | .plus k => if n == 0 then 0 else n + k

/-- Let the affected player choose the order of several changes to one number, if it matters. -/
@[cr "616.1" "616.1f"]
def applyChanges (who : PlayerId) (n : Nat) (cs : List (ObjId × Change)) : M Nat := do
  let mixed := cs.any (fun c => c.2 matches .times _) && cs.any (fun c => c.2 matches .plus _)
  let cs ← if mixed then order who .orderReplacements (cs.map fun c => (.object c.1, c)) else pure cs
  return cs.foldl (fun n c => c.2.apply n) n

/-! ## Moving objects between zones -/

inductive Cause where
  | effect | destroy | sacrifice | discard | draw | rule | cast | play | mill
  /-- a spell that has resolved is put into its owner's graveyard (608.2n) -/
  | resolve
  deriving DecidableEq, Repr, Inhabited

/-- A zone change that is about to happen. -/
@[cr "400.6" "614.12"]
structure Move where
  obj : ObjId
  dest : ZoneKind
  atBottom : Bool := false
  /-- shuffle the owner's library afterwards -/
  shuffle : Bool := false
  /-- … because of a replacement effect of its own, so that this is a separate shuffle (701.24f) -/
  ownShuffle : Bool := false
  /-- how far from the top of the library it goes, counting from 1 (401.7) -/
  nth : Option Nat := none
  /-- who controls it on the battlefield, if not its owner or the spell's controller -/
  under : Option PlayerId := none
  tapped : Bool := false
  counters : List (CounterKind × Nat) := []
  copyOf : Option Face := none
  back : Bool := false
  faceDown : Bool := false
  /-- exiled face down, though these players may look at it (406.3) -/
  hidden : Option (List PlayerId) := none
  /-- its place among the cards that go to the library with it is random -/
  blind : Bool := false
  exiledVia : Option ObjId := none
  /-- if part of a merged or melded permanent is a commander, that card goes to the command zone (903.9c) -/
  commandPart : Bool := false
  attachTo : Option Target := none
  attacking : Option Defender := none
  mods : List Mod := []
  chosenColor : Option Color := none
  chosenType : Option CreatureType := none
  chosenName : Option String := none
  chosenPlayer : Option PlayerId := none
  chosenWord : Option String := none
  noted : Option Int := none
  notedFace : Option Face := none
  /-- what comes along with a copy effect (707.9e), and the source of that effect -/
  extra : List CopyExtra := []
  extraCtx : Ctx := { you := 0, source := 0 }
  /-- triggered abilities linked to a copy effect (707.9g) -/
  after : List Body := []
  exiledBy : Option ObjId := none
  /-- designations it has from the start -/
  marks : List String := []
  /-- permanents sacrificed as this enters (702.82) -/
  devours : List ObjId := []
  /-- cards that are exiled as this enters -/
  exiles : List ObjId := []
  /-- everything else that changes zones at the same time (614.13a) -/
  along : List ObjId := []
  /-- which player or permanent it attacks was left to its controller -/
  attackFree : Bool := false
  cause : Cause := .effect
  /-- the player whose spell or ability is responsible -/
  by_ : Option PlayerId := none
  deriving Inhabited

/-- Hand the cards that a spell exiled over to the permanent it became. -/
def Game.relink (g : Game) (os : List ObjId) (spell permanent : ObjId) : Game :=
  os.foldl (init := g) fun g o => g.modifyObj o fun x =>
    if x.exiledBy == some spell then { x with exiledBy := some permanent } else x

/-- The first part of a zone change: the object leaves its zone and a new object with no memory of it appears
in the destination (400.7), except for what rules 400.7a–d let it keep. -/
@[cr "400.3" "400.7" "400.7a" "400.7d" "110.2" "110.2a" "110.5b" "111.7" "302.6" "506.4" "707.10f"
     "903.3" "709.5d" "712.10" "712.11" "708.9"]
def Game.newPlace (g : Game) (v : View) (m : Move) : Game × ObjId :=
  let old := g.obj m.obj
  let chars := (v.map[m.obj]?).getD old.baseChars
  let resolving := old.zone == .stack && m.dest == .battlefield
  let g := g.removeFromZone m.obj old.owner old.zone
  let controller := m.under.getD (if resolving then old.controller else old.owner)
  -- a face-down permanent or spell is revealed as it goes elsewhere (708.9); apart from that, whoever could
  -- see the old object knows what the new one is, and so does the controller of something face down
  let seenBy := if old.faceDown && (old.zone matches .battlefield | .stack) && m.dest != .battlefield then
      List.range g.numPlayers
    else g.watchers old ++ if m.faceDown || (resolving && old.faceDown) then [controller] else []
  let mk (id : ObjId) : Obj :=
    { id, owner := old.owner, controller, zone := m.dest, card := old.card
      kind := if resolving && old.kind == .copy then .token else old.kind
      back := m.back || (resolving && old.back && !(old.card.layout matches .adventure | .room))
      copyOf := m.copyOf.orElse fun _ =>
        if resolving || old.kind == .token || old.kind == .copy then old.copyOf else none
      faceDown := m.faceDown || (resolving && old.faceDown)
      tapped := m.tapped, timestamp := g.clock, counters := m.counters, attachedTo := m.attachTo
      arrivedTurn := g.turn, cameFrom := some old.zone, heldBy := controller
      chosenColor := if old.chosenEarly then old.chosenColor else m.chosenColor, chosenType := m.chosenType, chosenName := m.chosenName
      chosenPlayer := m.chosenPlayer, chosenWord := m.chosenWord, devoured := m.devours
      cast := if resolving then old.cast else {}
      -- the permanent that a spell becomes is linked to what was exiled to cast it (607.2q)
      linked := if resolving then old.linked else []
      exiledBy := m.exiledBy, exiledVia := m.exiledVia, isCommander := old.isCommander, noted := m.noted
      chosenEarly := old.chosenEarly, notedFace := m.notedFace, origin := old.origin
      hidden := if m.dest == .exile then m.hidden else none, seenBy := seenBy.eraseDups
      -- the half of a Room that was cast is unlocked (709.5d)
      designations := m.marks ++ if resolving && old.card.layout == .room then
        [if old.back then "right unlocked" else "left unlocked"] else [] }
  let (g, id) := g.newObj mk m.atBottom
  let g := g.modifyObj m.obj fun o => { o with movedTo := some id, lki := some chars, seenBy := g.watchers (mk id) }
  let g := if resolving then
      { g with lasting := g.lasting.map fun l => match l.kind with
        | .modify objs mods =>
          { l with kind := .modify (objs.map fun o => if o == m.obj then id else o) mods }
        | _ => l }
    else g
  let g := match m.exiledBy with
    | some s => g.modifyObj s fun o => { o with linked := o.linked ++ [id] }
    | none => g
  let g := if m.mods.isEmpty then g else
    { g with
      clock := g.clock + 1
      lasting := g.lasting ++ [{
        id := g.clock, kind := .modify [id] m.mods, ctx := { you := controller, source := id }
        timestamp := g.clock, duration := .forever, turn := g.turn }] }
  -- an object that leaves the battlefield is removed from combat
  let g := if old.zone == .battlefield then
      { g with
        combat := { g.combat with
          departed := g.combat.departed ++ g.combat.attackers.filter (·.obj == m.obj)
          attackers := (g.combat.attackers.filter (·.obj != m.obj)).map fun a =>
            { a with blockers := a.blockers.filter (· != m.obj) } }
        permanentsDied := if m.dest == .graveyard then g.permanentsDied + 1 else g.permanentsDied
        creaturesDied := if m.dest == .graveyard && chars.isCreature then g.creaturesDied + 1
          else g.creaturesDied }
    else g
  let g := if m.dest == .graveyard && chars.isPermanentCard && old.kind == .card then
      g.modifyPlayer old.owner fun p => { p with stats.descended := p.stats.descended + 1 }
    else g
  let g : Game := match m.attacking with
    | some d => { g with
        combat.attackers := g.combat.attackers ++ [{ obj := id, defender := d }] }
    | none => g
  (g, id)

/-- Carry out a zone change.  What was exiled by a spell counts as exiled by the permanent it became. -/
@[cr "607.2q"]
def Game.move (g : Game) (v : View) (m : Move) : Game × ObjId :=
  let old := g.obj m.obj
  let r := g.newPlace v m
  (r.1.relink (if old.zone == .stack && m.dest == .battlefield then old.linked else []) m.obj r.2, r.2)

/-- What an Aura, Equipment or Fortification may be attached to (303.4, 301.5, 301.6), including
protection (702.16c, 702.16d). -/
@[cr "303.4" "303.4a" "303.4c" "301.5" "301.5c" "301.6" "702.5a" "702.5c" "702.5d" "702.16c"
     "702.16d" "702.16n" "702.16p" "701.3b"]
def Env.canAttach (e : Env) (a : ObjId) (t : Target) (staying : Bool := false) : Bool :=
  let c := e.chars a
  let ea := e.ofObj a
  if c.isCreature && !(c.keywords.any (·.kind == .reconfigure)) then false else
  match t with
  | .object o =>
    let ct := e.chars o
    -- "This effect doesn't remove Auras" (1), "… this Aura" (2), "… what's already attached" (3)
    let spared (i : AbilityInst) : Nat → Bool
      | 1 => c.isAura
      | 2 => i.granter == some a
      | 3 => i.granter.any fun x => (e.g.obj a).timestamp ≤ (e.g.obj x).timestamp
      | _ => false
    let protected_ := ct.abilities.any fun i => match i.ability with
      | .keyword k => k.kind == .protection && (e.ofObj o).sat k.quality a && !(staying && spared i k.n)
      | _ => false
    let enchants := c.keywords.filter (·.kind == .enchant)
    o != a && (e.g.obj o).live && (e.g.obj o).zone == .battlefield && !protected_ &&
    if c.isAura then
      !enchants.isEmpty && enchants.all fun k => k.players.isNone && ea.sat k.quality o
    else if c.isEquipment then ct.isCreature
    else if c.hasSubtype (.artifact .fortification) then ct.isLand
    else false
  | .player p =>
    let enchants := c.keywords.filter (·.kind == .enchant)
    c.isAura && !enchants.isEmpty && !(e.g.player p).lost
      && (enchants.all fun k => match k.players with
        | some w => (ea.players w).contains p
        | none => false)
      && !((e.playerQualities p).any fun (q, c) => match q with
        | .protection f => (e.withCtx c).sat f a
        | _ => false)

def Env.attachable (e : Env) (a : ObjId) : List Target :=
  ((e.visible .battlefield).map Target.object ++ e.g.livingPlayers.map Target.player).filter
    (e.canAttach a)

def Target.choice : Target → Choice
  | .object o => .object o
  | .player p => .player p

/-- Counters a permanent enters with because of its own type: loyalty, defense and lore. -/
@[cr "306.5b" "310.4b" "715.3a"]
def intrinsicCounters (c : Chars) : List (CounterKind × Nat) :=
  (if c.hasSubtype (.enchantment .saga) && !c.hasKeyword .readAhead then [(.lore, 1)] else []) ++
  (match c.loyalty with | some n => if c.hasType .planeswalker then [(.loyalty, n)] else [] | none => [])
  ++ (match c.defense with | some n => if c.hasType .battle then [(.defense, n)] else [] | none => [])

def addCount {α} [BEq α] (l : List (α × Nat)) (k : α) (n : Nat) : List (α × Nat) :=
  setCount l k (getCount l k + n)

/-- Counters about to be put on an object, after effects such as Doubling Season. -/
@[cr "614.1a" "616.1"]
def countersAfterChanges (e : Env) (o : ObjId) (k : CounterKind) (n : Nat) : M Nat := do
  let cs := e.waiting.filterMap fun w => match w.r with
    | .putCounters f k' c =>
      if (k'.isNone || k' == some k) && w.covers e f o then some (w.c.source, c) else none
    | _ => none
  applyChanges (e.controller o) n cs

/-- Lose life without announcing it to triggers; the caller reports the facts. -/
def loseLifeQuietly (p : PlayerId) (n : Nat) : M Unit :=
  modify fun g => g.modifyPlayer p fun q => { q with
    life := q.life - n, stats.lifeLost := q.stats.lifeLost + n }

@[cr "119.2" "119.3" "119.8"]
def loseLife (ps : List PlayerId) (n : Nat) : M Nat := do
  let e₀ := (← get).env
  if n == 0 then return 0
  let ps := ps.filter fun p => !(e₀.g.player p).lost && !e₀.playerHas p .cantLoseLife
  for p in ps do loseLifeQuietly p n
  notice e₀ (ps.map fun p => .lostLife p n)
  return n * ps.length

/-- What was chosen as something enters, transforms or is turned face up. -/
structure Chosen where
  color : Option Color := none
  type : Option CreatureType := none
  name : Option String := none
  player : Option PlayerId := none
  word : Option String := none
  number : Option Int := none
  face : Option Face := none

/-- Make one of the choices of an "as …" ability. -/
@[cr "614.1c" "614.1e" "614.12a" "614.12c" "607.2f" "607.2g" "607.2m"]
def chooseAs (who : PlayerId) (c : AsEnters) : M Chosen := do
  let g ← get
  match c with
  | .color => return { color := ← chooseOne who .asEnters (Color.all.map fun c => (.color c, c)) }
  | .creatureType =>
    let t ← chooseOne who .asEnters (CreatureType.table.map fun (_, t) => (.creatureType t, t))
    return { type := t }
  | .opponent =>
    let p ← chooseOne who .asEnters ((g.opponents who).map fun p => (.player p, p))
    return { player := p }
  | .host => return {}
  | .anyAmountOfLife =>
    let n ← number who .asEnters 0 (g.player who).life.toNat
    let n := if g.env.playerHas who .cantLoseLife then 0 else n
    let _ ← loseLife [who] n
    return { number := some n }
  | .creatureTypeAmong ts =>
    let t ← chooseOne who .asEnters (ts.map fun t => (.creatureType t, t))
    return { type := t }
  | .word ws =>
    let w ← chooseOne who .asEnters (ws.map fun w => (.label w, w))
    return { word := w }
  | .cardName | .cardNameAfterLooking =>
    if c matches .cardNameAfterLooking then
      if let some p ← chooseOne who .asEnters ((g.opponents who).map fun p => (.player p, p)) then
        modify fun g => g.learn [who] (g.player p).hand
    let s ← chooseOne who .nameCard ((g.cardNames g.env .any).map fun s => (.cardName s, s))
    return { name := s }
  | .nameOf f =>
    let s ← chooseOne who .nameCard ((g.cardNames { g.env with c := { you := who, source := g.objs.size } } f).map
      fun s => (.cardName s, s))
    return { name := s }
  | .permanentToCopy f =>
    let e : Env := { g.env with c := { you := who, source := g.objs.size } }
    let o ← chooseOne who .asEnters (((e.visible .battlefield).filter (e.sat f)).map fun o => (.object o, o))
    return { face := o.map fun o => (g.current o).toCopy }

/-- An object remembers what was chosen; a choice that wasn't made changes nothing. -/
def Chosen.store (r : Chosen) (o : ObjId) : M Unit := modify fun g => g.modifyObj o fun ob => { ob with
  chosenColor := r.color.or ob.chosenColor, chosenType := r.type.or ob.chosenType
  chosenName := r.name.or ob.chosenName, chosenPlayer := r.player.or ob.chosenPlayer
  chosenWord := r.word.or ob.chosenWord }

/-- Can this card show its other face as it transforms? -/
@[cr "701.27c" "701.27d"]
def _root_.MTG.Game.canTurnOver (g : Game) (o : ObjId) : Bool :=
  let card := (g.obj o).card
  card.layout == .transforming && card.back.any fun f => f.line.types.all (·.isPermanent)

/-- A zone change while the effects that modify it are being applied. -/
structure Moving where
  move : Move
  /-- the replacement effects that have been applied; each applies at most once (614.5) -/
  done : List (Nat × Nat × Nat) := []
  /-- where it goes is settled; what's left is how it enters the battlefield -/
  entering : Bool := false
  /-- an opponent has been chosen for tribute and has to decide (702.104a) -/
  tribute : Option (PlayerId × Nat) := none
  /-- it doesn't happen at all -/
  off : Bool := false
  deriving Inhabited

/-- Apply the next of the effects that modify how a permanent enters the battlefield.  To find out which effects
apply, the permanent is looked at as it would exist on the battlefield (614.12). -/
@[cr "508.4e" "614.13a" "707.9e" "707.9f" "707.9g" "616.1d" "702.155a" "702.155b" "702.150a" "702.82a" "702.82c" "702.38a" "702.104a" "614.12b" "614.1c" "614.1d" "614.12" "614.12a" "614.13" "616.1" "616.1b" "616.1c" "616.1e" "616.2"
     "707.5" "122.6" "122.6a" "113.6i" "208.2b" "702.82b"]
def replaceEntering (x : Moving) : M (Moving × Bool) := do
    let (m, done) := (x.move, x.done)
    if let some (p, n) := x.tribute then
      let m ← if ← yesNo p .asEnters then
          pure { m with counters := addCount m.counters .p1p1 n, marks := "tribute paid" :: m.marks }
        else pure m
      return ({ x with move := m, tribute := none }, false)
    let g ← get
    let (g', id) := g.move g.view m
    let e' : Env := { g := g', v := g'.view, c := { you := 0, source := id } }
    let who := e'.controller id
    let ws := e'.waiting.filter fun w => !done.contains w.id &&
      match w.r with
      | .entersTapped f => w.covers e' f id
      | .entersAttacking f _ => w.covers e' f id && g.step.isCombat && who == g.active
      | .entersBackUp f => w.covers e' f id && !m.back && g.canTurnOver m.obj
      | .entersWithCounters f _ _ => w.covers e' f id
      | .mayEnterWithCounters .. | .entersTappedUnless _ | .asEnters _ | .asEntersBecomes _ | .entersAsCopy .. | .devour .. | .amplify _
      | .tribute _ | .entersDesignated _ | .entersExiling _ | .entersExilingTop _ => w.c.source == id
      | _ => false
    -- copy effects come before the rest (616.1c)
    let copies := ws.filter fun w => w.r matches .entersAsCopy ..
    let choices := ws.filter fun w => w.r matches .asEnters _
    -- then come those that make its back face enter (616.1d)
    let backs := ws.filter fun w => w.r matches .entersBackUp _
    if copies.isEmpty && !m.extra.isEmpty then
      let e := { g.env with c := m.extraCtx }
      let mut counters := m.counters
      for x in m.extra do
        for (k, n) in x.counters do counters := addCount counters k (e.nat n)
      return ({ x with move := { m with extra := [], counters, after := m.extra.filterMap (·.trigger) } }, false)
    else
    match copies.head?.orElse fun _ => backs.head?.orElse fun _ => choices.head?.orElse fun _ => ws.head? with
    | none =>
      -- all counters are known now; see how many are really put on it
      let c := e'.chars id
      -- "counters can't be put on this" already works now (113.6i)
      if c.quality .cantHaveCounters then return ({ x with move := { m with counters := [] } }, true)
      -- a compleated planeswalker loses two loyalty for each symbol paid for with life
      let less := if c.hasKeyword .compleated then 2 * (g.obj m.obj).cast.tags.count "paid life" else 0
      let ahead ← if c.hasSubtype (.enchantment .saga) && c.hasKeyword .readAhead && c.finalChapter > 0 then
          pure [(CounterKind.lore, ← number who .asEnters 1 c.finalChapter)] else pure []
      let own := (intrinsicCounters c ++ ahead).map fun (k, n) => (k, if k == .loyalty then n - less else n)
      let cs ← (own.foldl (fun l (k, n) => addCount l k n) m.counters).mapM
        fun (k, n) => return (k, ← countersAfterChanges e' id k n)
      return ({ x with move := { m with counters := cs.filter (·.2 != 0) } }, true)
    | some w =>
      -- amounts are computed before the permanent is on the battlefield
      let outside : Env := { e' with
        g := { g' with battlefield := g'.battlefield.filter (· != id) }, c := w.c }
      let mut tribute := none
      if let .tribute n := w.r then
        tribute := (← chooseOne who .asEnters ((g.opponents who).map fun p => (.player p, p))).map (·, n)
      let m ← match w.r with
        | .entersTapped _ => pure { m with tapped := true }
        | .entersTappedUnless n => do
          let able := (g.player who).life ≥ n && !g.env.playerHas who .cantLoseLife
          if ← andThen able (yesNo who .asEnters) then
            let _ ← loseLife [who] n
            pure m
          else pure { m with tapped := true }
        | .entersBackUp _ => pure { m with back := true }
        | .entersWithCounters _ k n => pure { m with counters := addCount m.counters k (outside.nat n) }
        | .mayEnterWithCounters k n otherwise => do
          if ← yesNo who .asEnters then
            pure { m with counters := addCount m.counters k (outside.nat n) }
          else pure { m with mods := m.mods ++ otherwise }
        | .entersAsCopy f mods extra => do
          let opts := (outside.visible .battlefield).filter fun o => outside.sat f o
          match (← chooseObjects who .asEnters opts 0 1).head? with
          | some o =>
            let original := (g'.obj id).copiable
            let face := (g.current o).toCopy.except mods original
            -- some exceptions depend on what the copy would be without them (707.9f)
            let (g₁, new) := g.move g.view { m with copyOf := some face }
            let e₁ : Env := { g := g₁, v := g₁.view, c := { you := who, source := new } }
            let extra := extra.filter fun x => e₁.sat x.onlyIf new
            pure { m with copyOf := some (face.except (extra.flatMap (·.mods)) original), extra, extraCtx := w.c }
          | none => pure m
        | .entersDesignated tag => pure { m with marks := tag :: m.marks }
        | .devour f n => do
          let opts := (outside.visible .battlefield).filter fun o =>
            outside.controller o == who && outside.sat f o && !m.devours.contains o && !m.along.contains o
          let os ← choose who .asEnters (opts.map fun o => (.object o, o)) 0 opts.length
          pure { m with devours := m.devours ++ os
                        counters := addCount m.counters .p1p1 (n * os.length) }
        | .amplify n => do
          let opts := (g.player who).hand.filter fun o =>
            o != m.obj && !m.along.contains o && e'.sat (.sharesTypeWith .self) o
          let os ← choose who .asEnters (opts.map fun o => (.object o, o)) 0 opts.length
          modify fun g => g.learn (List.range g.numPlayers) os
          pure { m with counters := addCount m.counters .p1p1 (n * os.length) }
        | .entersExiling f => do
          let opts := (g.player who).graveyard.filter fun o =>
            o != m.obj && !m.along.contains o && !m.exiles.contains o && outside.sat f o
          let os ← choose who .asEnters (opts.map fun o => (.object o, o)) 0 opts.length
          pure { m with exiles := m.exiles ++ os }
        | .entersExilingTop n => do
          -- cards that are entering the battlefield from that library are passed over (614.13b)
          let lib := (g.player who).library.filter fun o =>
            o != m.obj && !m.along.contains o && !m.exiles.contains o
          pure { m with exiles := m.exiles ++ lib.take (outside.nat n) }
        | .entersAttacking _ whom => do
          -- what one effect says about whom it attacks goes for all of them (508.4e)
          match whom.bind outside.player? with
          | some p =>
            pure { m with attackFree := false
                          attacking := if m.attacking.isSome && !m.attackFree then m.attacking else some (.player p) }
          | none =>
            if m.attacking.isSome then pure m else
            let d ← chooseOne who .asEnters ((g.opponents who).map fun p => (.player p, Defender.player p))
            pure { m with attacking := d, attackFree := true }
        | .asEnters c => do
          let r ← chooseAs who c
          pure { m with chosenColor := r.color.orElse fun _ => m.chosenColor
                        chosenType := r.type.orElse fun _ => m.chosenType
                        chosenName := r.name.orElse fun _ => m.chosenName
                        chosenPlayer := r.player.orElse fun _ => m.chosenPlayer
                        chosenWord := r.word.orElse fun _ => m.chosenWord
                        noted := r.number.orElse fun _ => m.noted
                        notedFace := r.face.orElse fun _ => m.notedFace }
        | .asEntersBecomes options => do
          let some ms ← chooseOne who .asEnters (options.zipIdx.map fun (ms, i) => (.mode i, ms)) | pure m
          pure { m with copyOf := some ((g'.obj id).copiable.except ms) }
        | _ => pure m
      -- an ability that it has only as a copy is a different one, even if it is in the same place
      let done := if m.copyOf.isSome && w.r matches .entersAsCopy .. then done.filter (·.1 != w.id.1)
        else w.id :: done
      return ({ x with move := m, done := done, tribute := tribute }, false)

/-- Apply the next effect that sends an object to a different zone.  When there are none left, it's time for
those that modify how it enters the battlefield. -/
@[cr "607.2b" "614.14" "903.9c" "614.6" "614.5" "616.1" "122.1h" "903.9b" "400.6"]
def replaceMove (e : Env) (x : Moving) : M (Moving × Bool) := do
    let (m, done) := (x.move, x.done)
    let ob := e.g.obj m.obj
    let owner := ob.owner
    -- an object's own replacement effect works even from a hidden zone
    let own : List Waiting := if ob.zone != .library then [] else
      ((e.chars m.obj).allAbilities m.obj).filterMap fun a => match a.ability with
        | .static (.replacement r) _ zones =>
          if zones.contains .library then
            some { id := (m.obj + 1, a.key.granter, a.key.index), c := ctxFor e.g owner m.obj, r }
          else none
        | _ => none
    let ws := (e.waiting ++ own).filterMap fun w =>
      if done.contains w.id then none else
      match w.r with
      | .goesElsewhere f src dest insteadTo pos =>
        if dest == m.dest && (src.isNone || src == some ob.zone) && ob.kind != .ability
            && w.covers e f m.obj then
          some (w.id, w, insteadTo, pos) else none
      | .exiledAsItResolves _ =>
        if m.cause == .resolve && m.dest == .graveyard && w.covers e .any m.obj then
          some (w.id, w, .exile, .top) else none
      | _ => none
    let finality := ob.zone == .battlefield && m.dest == .graveyard && ob.counter .finality > 0
      && !done.contains (0, 1, 0)
    let ws := if finality then ws ++ [((0, 1, 0), { id := (0, 1, 0), r := .regenerate
                                                    c := { you := owner, source := m.obj } }, .exile, .top)]
      else ws
    match ← chooseOne owner .orderReplacements (ws.map fun w => (.object w.2.1.c.source, w)) with
    | some (id, w, insteadTo, pos) =>
      w.follow { object := some m.obj, player := some owner }
      let m := { m with
        dest := insteadTo, atBottom := pos == .bottom, shuffle := pos == .shuffled
        ownShuffle := pos == .shuffled, under := none
        -- cards that a replacement effect exiles are exiled with its source (607.2b)
        exiledBy := if insteadTo == .exile && id != (0, 1, 0) then some w.c.source else m.exiledBy
        exiledVia := if insteadTo == .exile && id != (0, 1, 0) then w.c.granter else m.exiledVia
        counters := match w.r with | .exiledAsItResolves k => addCount m.counters k 1 | _ => m.counters
        nth := match pos with | .nth n => some n | _ => none }
      return ({ x with move := m, done := id :: done }, false)
    | none =>
      if (e.g.commanderIn m.obj).isSome && (m.dest == .hand || m.dest == .library) then
        if ← yesNo owner .commandZone then
          let m := if ob.components.isEmpty then { m with dest := .command } else { m with commandPart := true }
          return ({ x with move := m }, true)
      if m.dest == .battlefield then return ({ x with entering := true, done := [] }, false) else return (x, true)

/-- A card in a library becomes a new object where it is (401.6, 701.20d). -/
@[cr "401.6" "701.20d"]
def Game.renew (g : Game) (o : ObjId) : Game :=
  let ob := g.obj o
  let id := g.objs.size
  let g := g.modifyObj o fun ob => { ob with movedTo := some id, lki := some ob.baseChars }
  let g := { g with objs := g.objs.push { ob with id }, clock := g.clock + 1 }
  g.modifyPlayer ob.owner fun p => { p with library := p.library.map fun x => if x == o then id else x }

/-- Whoever may see the top card of a library sees the card that is there now, except while a spell is being
cast, an ability activated or a special action taken (401.5). -/
@[cr "401.5"]
def Game.showTops (g : Game) : Game :=
  if g.casting || g.acting then g else
  g.tops.foldl (init := g) fun g (p, ps) => match (g.player p).library.head? with
    | some o => g.learn ps [o]
    | none => g

/-- Find out whose top cards may be seen now, and by whom.  A card that was being revealed and no longer is
becomes a new object (401.6). -/
@[cr "401.5" "401.6"]
def checkTops : M Unit := do
  let g ← get
  if g.casting || g.acting then return
  let e := g.env
  let everyone := List.range g.numPlayers
  let tops := g.livingPlayers.filterMap fun p =>
    let qs := (e.playerQualities p).map (·.1)
    if qs.contains .topRevealed then some (p, everyone)
    else if qs.contains .lookAtTop then some (p, [p]) else none
  if tops.isEmpty && g.tops.isEmpty then return
  for p in g.livingPlayers do
    let q := (← get).player p
    let now := if tops.lookup p == some everyone then q.library.head? else none
    if q.shown != now then
      if let some o := q.shown then if q.library.contains o then modify (·.renew o)
      modify fun g => g.modifyPlayer p fun q => { q with shown := now }
  modify fun g => { g with tops }.showTops

/-- Shuffle a player's library (701.24), after which nobody knows where any card is.  If several effects
shuffle it at the same time, abilities trigger that many times.  Cards that are `found` aren't part of the
shuffle and stay on top (701.24b); `fresh` ones have only just been put into the library. -/
@[cr "701.24" "701.24a" "701.24b" "701.24c" "701.24e" "701.24f" "701.20d"]
def shuffleLibrary (p : PlayerId) (times : Nat := 1) (found fresh : List ObjId := []) : M Unit := do
  let e := (← get).env
  let all := (e.g.player p).library.filter (!found.contains ·)
  let open_ := all.filter fun o => !fresh.contains o && e.g.livingPlayers.all (e.g.obj o).visibleTo
  let g := open_.foldl (·.renew ·) e.g
  let lib := (g.player p).library
  set (g.forget [] (lib.filter (!found.contains ·)))
  let mixed ← randomOrder (lib.filter (!found.contains ·))
  modify fun g => (g.modifyPlayer p fun q => { q with library := lib.filter found.contains ++ mixed }).showTops
  notice e (List.replicate times (.did .shuffle p none none 0 []))

/-- Put a card that is in a library `i` places from the top; on the bottom if the library is too small. -/
@[cr "401.7"]
def Game.placeInLibrary (g : Game) (o : ObjId) (i : Nat) : Game :=
  g.modifyPlayer (g.obj o).owner fun p =>
    let rest := p.library.filter (· != o)
    { p with library := rest.take i ++ [o] ++ rest.drop i }

/-- Permanents phase out together with everything attached to them (702.26g).  Something that would phase
out both ways just goes along with what it's attached to (702.26h). -/
@[cr "702.26c" "702.26g" "702.26h"]
def Game.phaseOut (g : Game) (os : List ObjId) : Game :=
  let hosted (all : List ObjId) (o : ObjId) : Bool := match (g.obj o).attachedTo with
    | some (.object h) => all.contains h
    | _ => false
  let grow (all : List ObjId) : List ObjId := all ++ g.battlefield.filter fun o =>
    !all.contains o && !(g.obj o).phasedOut && hosted all o
  let all := (List.range g.battlefield.length).foldl (fun all _ => grow all)
    (os.filter fun o => (g.obj o).live && !(g.obj o).phasedOut)
  all.foldl (init := g) fun g o => g.modifyObj o fun ob =>
    { ob with phasedOut := true, phasedOutIndirectly := hosted all o }

/-- Permanents phase in, and what phased out along with them does too, still attached. -/
@[cr "702.26c" "702.26g" "702.26i"]
def Game.phaseIn (g : Game) (os : List ObjId) : Game :=
  let grow (all : List ObjId) : List ObjId := all ++ g.battlefield.filter fun o =>
    !all.contains o && (g.obj o).phasedOutIndirectly && match (g.obj o).attachedTo with
      | some (.object h) => all.contains h
      | _ => false
  let all := (List.range g.battlefield.length).foldl (fun all _ => grow all) os
  all.foldl (init := g) fun g o => g.modifyObj o fun ob =>
    { ob with phasedOut := false, phasedOutIndirectly := false, phasedUntil := none }

/-- An Aura that enters without being cast needs something to enchant; if there is nothing, or it can't
enchant what an effect wants to attach it to, it stays where it is. -/
@[cr "303.4f" "303.4g" "303.4i"]
def chooseHost (m : Move) : M (Option Move) := do
  let g ← get
  if m.dest != .battlefield || m.attachTo.isSome && (g.obj m.obj).zone == .stack then return some m
  let (g', id) := g.move g.view m
  let e' : Env := { g := g', v := g'.view, c := { you := 0, source := id } }
  if let some t := m.attachTo then
    return if (e'.chars id).isAura && !e'.canAttach id t (staying := true) then none else some m
  if !(e'.chars id).isAura || (g.obj m.obj).zone == .stack then return some m
  match ← chooseOne (e'.controller id) .asEnters
      ((e'.attachable id).map fun t => (t.choice, t)) with
  | some t => return some { m with attachTo := some t }
  | none => return none

/-- The other cards of a merged or melded permanent that has just moved go to the same zone, as separate
objects. -/
@[cr "713.8" "713.8a" "713.8b" "713.8d" "731.3" "731.3a" "731.3b" "731.3d"]
def Game.separate (g : Game) (parts : List ObjId) (m : Move) : Game × List ObjId :=
  parts.foldl (init := (g, [])) fun (g, new) o =>
    let c := g.obj o
    let dest := if m.commandPart && c.isCommander then .command else m.dest
    let (g, id) := g.newObj (fun id => { id, owner := c.owner, controller := c.owner, zone := dest
                                         card := c.card, kind := c.kind, isCommander := c.isCommander
                                         timestamp := g.clock, arrivedTurn := g.turn
                                         exiledBy := m.exiledBy, seenBy := List.range g.numPlayers }) m.atBottom
    (g, new ++ [id])

/-- Does something say that this object can't enter the battlefield from where it is?  It's looked at as it
would exist there (614.17d). -/
@[cr "614.17d" "701.40f" "701.58f"]
def Env.barred (e : Env) (m : Move) : Bool :=
  let rules := (e.g.statics e.v).filterMap fun (_, c, s) => match s with
    | .cantEnter f froms => if froms.contains (e.g.obj m.obj).zone then some (c, f) else none
    | _ => none
  !rules.isEmpty && (
    let (g', id) := e.g.move e.v m
    let e' : Env := { g := g', v := g'.view, c := e.c }
    rules.any fun (c, f) => (e'.withCtx c).sat f id)

/-- Objects that enter the battlefield at the same time get their timestamps in turn order, and each player
chooses the order of their own.  They're asked only if at least two of the objects have static abilities. -/
@[cr "613.7m" "613.7n"]
def chooseTimestamps (os : List ObjId) : M Unit := do
  if os.length < 2 then return
  let g ← get
  let e := g.env
  let matters (o : ObjId) := (e.abilities o).any fun a => match a.ability with
    | .static s .. => (s matches .modify .. | .modifyIn .. | .modifySelf _ | .modifyAttached _ | .defines _)
    | _ => false
  let mut all : List ObjId := []
  for p in g.apnap do
    let mine := os.filter fun o => (g.obj o).controller == p
    let (some_, others) := mine.partition matters
    all := all ++ others ++ (← order p .timestamps (some_.map fun o => (.object o, o)))
  let times := (os.map fun o => (g.obj o).timestamp).mergeSort (· ≤ ·)
  -- an effect that changes the object as it enters comes after the object's own static abilities (613.7n)
  let since := times.headD 0
  for (o, t) in all.zip times do modify fun g => { g.modifyObj o (fun ob => { ob with timestamp := t }) with
    lasting := g.lasting.map fun l =>
      if l.ctx.source == o && l.timestamp ≥ since then { l with timestamp := t } else l }

/-- Perform several zone changes at the same time.  Returns the new objects, followed by the other
parts of merged and melded permanents (713.8c).  `depth` is how many
times objects may come back because the exile effect that removed them has ended (610.3). -/
@[cr "304.4" "307.4" "404.3" "506.3f" "701.24g" "603.10c" "603.10d" "400.4" "400.4a" "111.8" "400.6" "401.4" "603.3" "603.6" "610.3" "610.3a" "610.3b" "610.3c" "610.4" "610.4a" "610.4d" "400.11b" "704.3" "713.8c" "731.3c"]
def moveAllAux : Nat → List Move → M (List (Option ObjId))
  | depth, ms => do
    let g₀ ← get
    let e₀ : Env := { g₀.env with c := { you := g₀.active, source := g₀.objs.size } }
    let movers := ms.map (·.obj)
    let step (others : List Moving) (x : Moving) : M (List (Moving × Bool)) := do
      let taken := others.flatMap fun y => y.move.devours ++ y.move.exiles
      let x := { x with move.along := movers.filter (· != x.move.obj) ++ taken }
      return [← if x.entering then replaceEntering x else replaceMove e₀ x]
    let begin (m : Move) : Moving × Bool :=
      let ob := g₀.obj m.obj
      -- a token that has left the battlefield can't move again (111.8)
      let brought := (g₀.player ob.owner).outside.contains m.obj
      let gone := !(ob.live || brought || (ob.kind == .token && ob.movedTo.isNone))
        || (ob.kind == .token && ob.zone != .battlefield && ob.zone != .outside)
      ({ move := m, off := gone }, gone)
    let settled ← M.together (fun x => .object x.move.obj) step (100 * ms.length + 100) (ms.map begin)
    let ms ← settled.mapM fun (x : Moving) => do
      let m := x.move
      let ob := g₀.obj m.obj
      if x.off then return none
      if m.dest == ob.zone && m.dest != .library && m.dest != .exile then return none
      if m.dest == .battlefield && e₀.barred m then return none
      -- instants and sorceries can't enter the battlefield (304.4, 307.4)
      if m.dest == .battlefield && !m.faceDown && m.copyOf.isNone && ob.copyOf.isNone then
        let f := if m.back || ob.back && ob.zone == .stack then ob.card.back.getD ob.card.front
          else ob.card.front
        if f.line.types.contains .instant || f.line.types.contains .sorcery then return none
      chooseHost m
    -- permanents that something devours are sacrificed as it enters
    let devoured := (ms.filterMap id).flatMap (·.devours)
    if let depth + 1 := depth then
      if !devoured.isEmpty then
        let _ ← moveAllAux depth (devoured.map fun o => { obj := o, dest := .graveyard, cause := .sacrifice })
    let mut facts : List Fact := []
    let mut result : List (Option ObjId) := []
    let mut owners : List PlayerId := []
    let mut parts : List (Option ObjId) := []
    let mut placed : List (ObjId × Nat) := []
    let mut yard : List ObjId := []
    for m? in ms do
      if let some m := m? then
        let g ← get
        let ob := g.obj m.obj
        let m := if m.cause == .discard then { m with marks := "discarded" :: m.marks } else m
        -- which card goes from a hand to another hidden place is seen only by its owner, and by whoever chose
        -- it; what the others knew about that hand is no longer certain
        if ob.zone == .hand && ((m.dest matches .hand | .library) || m.hidden.isSome) then
          modify fun g => g.forget (ob.owner :: m.by_.toList) (g.player ob.owner).hand
        let g ← get
        let (g', id) := g.move e₀.v (if m.commandPart && ob.isCommander then { m with dest := .command } else m)
        set g'
        if ob.zone == .battlefield && !ob.components.isEmpty then
          let (g', new) := g'.separate ob.components m
          set g'
          parts := parts ++ new.map some
        facts := facts ++ [.moved m.obj id ob.zone m.dest]
        -- a battle never becomes an attacking creature (506.3f)
        if m.attacking.isSome && ((← get).env.chars id).hasType .battle then
          modify fun g => { g with combat.attackers := g.combat.attackers.filter (·.obj != id) }
        if m.dest == .graveyard && ob.kind != .token then yard := id :: yard
        if m.dest == .library && !m.shuffle then
          let i := if m.atBottom then 1000000 else (m.nth.getD 1) - 1
          placed := placed ++ [(id, i)]
          if i > 0 && !m.atBottom then modify (·.placeInLibrary id i)
        -- leaving the battlefield means losing control of it, and coming off what it was attached to
        if ob.zone == .battlefield then
          let who := e₀.controller m.obj
          facts := facts ++ [.did .loseControl who (some m.obj) none 0 []]
          let host : Option ObjId := match ob.attachedTo with | some (.object h) => some h | _ => none
          if ob.attachedTo.isSome then facts := facts ++ [.did .unattach who (some m.obj) host 0 []]
          for a in e₀.g.battlefield do
            if (e₀.g.obj a).attachedTo == some (.object m.obj) && !facts.any fun
                | .did .unattach _ (some x) .. => x == a
                | _ => false then
              facts := facts ++ [.did .unattach (e₀.controller a) (some a) (some m.obj) 0 []]
        result := result ++ [some id]
        for body in m.after do modify fun g => { g with pending := g.pending ++ [{
          body, key := { obj := id, index := 995 }
          ctx := { you := (g'.obj id).controller, source := id, event := { object := some id, newObject := some id } } }] }
        if let depth + 1 := depth then
          if !m.exiles.isEmpty then
            let _ ← moveAllAux depth (m.exiles.map fun o => { obj := o, dest := .exile, exiledBy := some id })
        -- entering with counters counts as its controller putting them on it (122.6, 122.6a)
        if m.dest == .battlefield then
          facts := facts ++ m.counters.map fun (k, n) => .countersPut (g'.obj id).controller id k 0 n
        if m.dest == .battlefield && ob.zone == .stack && ob.card.layout == .room then
          facts := facts ++ [.unlocked (g'.obj id).controller id ob.back false]
        -- an instruction shuffles a library once; replacement effects of the objects do so separately
        if m.ownShuffle || m.shuffle && !owners.contains ob.owner then owners := owners ++ [ob.owner]
        if m.cause == .sacrifice then
          facts := facts ++ [.sacrificed (e₀.controller m.obj) m.obj id]
        if m.cause == .discard then facts := facts ++ [.discarded ob.owner m.obj id]
        if ob.kind == .token && ob.zone == .outside then
          facts := facts ++ [.createdToken ob.owner id]
      else result := result ++ [none]
    result := result ++ parts
    -- the owner arranges cards put into a graveyard at the same time (404.3)
    let now ← get
    for p in now.apnap do
      let mine := yard.filter fun o => (now.obj o).owner == p
      if mine.length ≥ 2 then
        let os ← order p .orderCards (mine.map fun o => (.object o, o))
        modify fun g => g.modifyPlayer p fun q =>
          { q with graveyard := os ++ q.graveyard.filter (!os.contains ·) }
    chooseTimestamps ((result.filterMap id).filter fun o =>
      (now.obj o).zone == .battlefield && (now.obj o).movedTo.isNone)
    -- of several cards that go to a library at the same time, only the owner knows the order (401.4)
    let now ← get
    for p in now.livingPlayers do
      let mine := (placed.map (·.1)).filter fun o => (now.obj o).owner == p
      if mine.length ≥ 2 then
        modify fun g => g.forget (if ms.any fun m => m.any (·.blind) then [] else [p]) mine
    for p in owners.eraseDups do
      shuffleLibrary p (owners.count p) (placed.map (·.1)) (result.filterMap id)
    -- something put into a certain position at the same time is there after the shuffle (701.24g)
    for (o, i) in placed do
      if owners.contains ((← get).obj o).owner then modify (·.placeInLibrary o i)
    -- the top card of a library that is played revealed may be another one now
    let now ← get
    if !now.tops.isEmpty then checkTops
    notice e₀ facts
    match depth with
    | 0 => return result
    | depth + 1 =>
      -- "until this leaves the battlefield" ends at once, without using the stack
      let left := facts.filterMap fun | .moved old _ .battlefield _ => some old | _ => none
      let g ← get
      let ended := g.lasting.filter fun l => match l.kind with
        | .returnWhenLeaves _ | .phaseInWhenLeaves _ => left.contains l.ctx.source
        | _ => false
      if ended.isEmpty then return result
      modify fun g => { g with lasting := g.lasting.filter fun l => !ended.any (·.id == l.id) }
      let back := ended.flatMap fun l => match l.kind with
        | .returnWhenLeaves os => os.filter fun o => (g.obj o).live && (g.obj o).zone == .exile
        | _ => []
      let _ ← moveAllAux depth (back.map fun o => { obj := o, dest := .battlefield })
      -- the same for permanents that phased out until then, unless they came back some other way (610.4a)
      let inside := ended.flatMap fun l => match l.kind with
        | .phaseInWhenLeaves os => os.filter fun o => (g.obj o).phasedOut && (g.obj o).phasedUntil == some l.id
        | _ => []
      modify (·.phaseIn inside)
      return result

def moveAll (ms : List Move) : M (List (Option ObjId)) :=
  if ms.isEmpty then return [] else moveAllAux 4 ms

/-- An object that isn't represented by a card stops existing when it leaves the stack. -/
@[cr "704.5e" "608.2n" "405.4"]
def cease (o : ObjId) : M Unit := do
  let g ← get
  let ob := g.obj o
  let c := g.env.chars o
  set <| (g.removeFromZone o ob.owner ob.zone).modifyObj o fun ob =>
    { ob with zone := .outside, lki := some c }

/-! ## Life -/

@[cr "119.3" "119.7" "119.9" "119.10" "614.1a"]
def gainLife (p : PlayerId) (n : Nat) : M Nat := do
  let e₀ := (← get).env
  if n == 0 || (e₀.g.player p).lost || e₀.playerHas p .cantGainLife then return 0
  let cs := e₀.waiting.filterMap fun w => match w.r with
    | .gainLife who c =>
      if ((e₀.withCtx w.c).players who).contains p then some (w.c.source, c) else none
    | _ => none
  let n ← applyChanges p n cs
  modify fun g => g.modifyPlayer p fun q => { q with
    life := q.life + n
    stats := { q.stats with lifeGained := q.stats.lifeGained + n
                            lifeGainEvents := q.stats.lifeGainEvents + 1 } }
  notice e₀ [.gainedLife p n]
  return n

@[cr "119.5"]
def setLife (p : PlayerId) (n : Int) : M Unit := do
  let life := ((← get).player p).life
  if n > life then let _ ← gainLife p (n - life).toNat
  else if n < life then let _ ← loseLife [p] (life - n).toNat

/-! ## Counters -/

/-- `p` puts `n` counters on each of these objects. -/
@[cr "122.1" "122.6" "122.6a" "122.8"]
def putCounters (p : PlayerId) (os : List ObjId) (k : CounterKind) (n : Nat) : M Unit := do
  let e₀ := (← get).env
  if n == 0 then return
  let mut facts : List Fact := []
  for o in os do
    if (e₀.g.obj o).live && !(e₀.chars o).quality .cantHaveCounters then
      let n ← countersAfterChanges e₀ o k n
      let before := ((← get).obj o).counter k
      modify fun g => { g.modifyObj o (fun ob => { ob with
        counters := addCount ob.counters k n
        counterTimes := (k, g.clock) :: ob.counterTimes.filter (·.1 != k) }) with clock := g.clock + 1 }
      facts := facts ++ [.countersPut p o k before n]
  notice e₀ facts

@[cr "122.1" "122.5"]
def removeCounters (o : ObjId) (k : CounterKind) (n : Nat) : M Nat := do
  let e₀ := (← get).env
  let have_ := (e₀.g.obj o).counter k
  let n := min n have_
  if n == 0 then return 0
  modify fun g => g.modifyObj o fun ob => { ob with counters := setCount ob.counters k (have_ - n) }
  notice e₀ [.countersRemoved o k n (have_ - n)]
  return n

@[cr "122.1f" "122.1g" "122.1i"]
def putPlayerCounters (p : PlayerId) (k : CounterKind) (n : Nat) : M Unit :=
  modify fun g => g.modifyPlayer p fun q => { q with counters := addCount q.counters k n }

/-! ## Damage -/

/-- Damage about to be dealt by a source to an object or player (120.1). -/
@[cr "120.1" "120.4"]
structure Damage where
  src : ObjId
  to : Target
  n : Nat
  combat : Bool := false
  deriving Repr, Inhabited, BEq, DecidableEq

/-- Damage can be dealt to a player in the game, or to a creature, planeswalker or battle. -/
@[cr "120.1"]
def Env.damageable (e : Env) : Target → Bool
  | .player p => !(e.g.player p).lost
  | .object o => (e.g.obj o).live && (e.g.obj o).zone == .battlefield && !(e.g.obj o).phasedOut &&
      ((e.chars o).isCreature || (e.chars o).hasType .planeswalker || (e.chars o).hasType .battle)

/-- Where a redirection effect sends damage, if that's possible (614.9). -/
@[cr "614.9"]
def Waiting.redirected (w : Waiting) (e : Env) (obj : Option Ref) (player : Option Who) : Option Target :=
  let e := e.withCtx w.c
  ((((obj.map e.refs).getD []).map Target.object) ++ (((player.map e.players).getD []).map Target.player)).find?
    e.damageable

/-- The effect that would change this damage, if this waiting effect applies to it. -/
@[cr "614.9" "615.1" "615.6" "615.9"]
def Waiting.damageChange (w : Waiting) (e : Env) (d : Damage) : Option DamageChange :=
  match w.r with
  | .damage src obj pl combat c =>
    let srcOk := (e.withCtx w.c).sat src d.src
    let toOk := match d.to with
      | .object o => match obj with | some f => w.covers e f o | none => false
      | .player p => match pl with
        | some who => ((e.withCtx w.c).players who).contains p
        | none => false
    -- redirection does nothing if there's nothing left to deal the damage to (614.9)
    let possible := match c with
      | .redirect obj player | .redirectNext _ obj player => (w.redirected e obj player).isSome
      | _ => true
    if srcOk && toOk && possible && (combat.isNone || combat == some d.combat) then some c else none
  | _ => none

/-- Protection prevents damage from sources with the stated quality. -/
@[cr "702.16e" "702.16a" "702.16j"]
def Env.protectedFrom (e : Env) (t : Target) (src : ObjId) : Bool :=
  match t with
  | .object o => (e.chars o).keywords.any fun k =>
      k.kind == .protection && (e.ofObj o).sat k.quality src
  | .player p => (e.playerQualities p).any fun (q, c) => match q with
      | .protection f => (e.withCtx c).sat f src
      | _ => false

/-- Damage while the effects that change it are being applied. -/
structure Dealing where
  damage : Damage
  /-- it can't be prevented -/
  sure : Bool
  /-- the effects that have been applied; each applies at most once (614.5) -/
  done : List (Nat × Nat × Nat) := []
  deriving Inhabited

/-- Apply the next prevention or replacement effect to one packet of damage.  A redirection effect may split
it in two. -/
@[cr "614.9" "702.16e" "615.12" "615.12a" "120.4b" "614.5" "615.13" "615.7" "615.10" "616.1"]
def replaceDamage (e : Env) (x : Dealing) : M (List (Dealing × Bool)) := do
    let (d, sure, done) := (x.damage, x.sure, x.done)
    if d.n == 0 then return [(x, true)]
    if !sure && e.protectedFrom d.to d.src then return [({ x with damage := { d with n := 0 } }, true)]
    let g ← get
    let ws := (e.waiting.filter fun w => !done.contains w.id
        && (w.id.1 != 0 || g.lasting.any (·.id == w.id.2.2))).filterMap fun w =>
      (w.damageChange e d).map (w, ·)
    let who := match d.to with | .player p => p | .object o => e.controller o
    -- if every effect does the same thing, the order doesn't matter
    let same := match ws with
      | [] => true
      | (_, c) :: rest => rest.all (·.2 == c)
    let pick ← if same then pure ws.head?
      else chooseOne who .orderReplacements (ws.map fun w => (.object w.1.c.source, w))
    match pick with
    | none => return [(x, true)]
    | some (w, c) =>
      -- damage that can't be prevented uses up nothing (615.12)
      let c := if sure && !(c matches .change _ | .redirect .. | .redirectNext ..) then .reduce 0 else c
      let amount := d.n
      let done := w.id :: done
      let worn (used : Nat) (l : Lasting) : Option Lasting :=
        if w.id.1 != 0 || l.id != w.id.2.2 then some l else
        match l.kind with
        | .replacement os r => (r.wear used).map fun r => { l with kind := .replacement os r }
        | _ => some l
      let wear (used : Nat) : M Unit := modify fun g => { g with lasting := g.lasting.filterMap (worn used) }
      let moved : Option (Target × Nat) := match c with
        | .redirect o p => (w.redirected e o p).map (·, d.n)
        | .redirectNext k o p => (w.redirected e o p).map (·, min k d.n)
        | _ => none
      if let some (to, n) := moved then
        wear n
        w.follow { object := match d.to with | .object o => some o | .player _ => none
                   source := some d.src, player := some who, amount := n }
        let rest := if n < d.n then [({ x with done := done, damage := { d with n := d.n - n } }, false)] else []
        return ({ x with done := done, damage := { d with to, n } }, false) :: rest
      let d' ← match c with
        | .prevent => pure { d with n := 0 }
        | .reduce k => pure { d with n := d.n - k }
        | .change c => pure { d with n := c.apply d.n }
        | .redirect .. | .redirectNext .. => pure d
        | .preventNext _ | .preventNextTime => do
          let used := match c with | .preventNext k => min k d.n | _ => d.n
          wear used
          pure { d with n := d.n - used }
      if !(c matches .change _) && d'.n < amount then notice e [.prevented d.src d.to (amount - d'.n)]
      -- anything else the effect does happens even if the damage couldn't be prevented (615.12)
      w.follow { object := match d.to with | .object o => some o | .player _ => none
                 source := some d.src, player := some who
                 amount := match c with | .change _ => d'.n | _ => d.n - d'.n }
      return [({ x with done := done, damage := d' }, false)]

/-- Damage that would be enough to destroy a creature, or remove all loyalty or defense. -/
@[cr "120.6" "120.10" "702.2c" "510.1c"]
def Env.lethal (e : Env) (o : ObjId) (deathtouch : Bool) : Nat :=
  let c := e.chars o
  let ob := e.g.obj o
  if c.isCreature then
    let left := ((c.toughness.getD 0) - ob.damage).toNat
    if deathtouch then min left 1 else left
  else if c.hasType .planeswalker then ob.counter .loyalty
  else if c.hasType .battle then ob.counter .defense
  else 0

/-- Deal damage simultaneously.  Returns the total amount dealt and the total excess damage. -/
@[cr "120.2" "120.3" "120.3a" "120.3b" "120.3c" "120.3d" "120.3e" "120.3f" "120.3g" "120.3h"
     "120.4a" "120.4c" "120.5" "120.6" "120.8" "120.10" "702.2b" "702.2e" "702.15b" "702.15e"
     "702.80a" "702.90b" "702.90c" "702.164c" "903.10a" "122.1c" "726.2" "727.2"]
def dealDamage (ds : List Damage) : M (Nat × Nat) := do
  let e := (← get).env
  let g := e.g
  -- damage can be dealt only to players, creatures, planeswalkers and battles still there
  let ds := ds.filter fun d => d.n > 0 && e.damageable d.to
  let sure (d : Damage) : Bool := (g.statics e.v).any fun (_, c, s) => match s with
    | .cantPrevent f => (e.withCtx c).sat f d.src
    | _ => false
  let ds ← M.together (fun x => x.damage.to.choice) (fun _ x => replaceDamage e x) (100 * ds.length + 100)
    (ds.map fun d => ({ damage := d, sure := sure d }, false))
  -- what the same source deals to the same recipient at the same time is one damage event, even if some of
  -- it has been redirected there
  let ds := ds.foldl (init := []) fun (l : List Damage) x =>
    let d := x.damage
    if l.any fun d' => { d' with n := d.n } == d then
      l.map fun d' => if { d' with n := d.n } == d then { d' with n := d'.n + d.n } else d'
    else l ++ [d]
  let mut shielded : List ObjId := []
  for d in ds do
    if let .object o := d.to then
      if d.n > 0 && ((← get).obj o).counter .shield > 0 then
        if !shielded.contains o then shielded := shielded ++ [o]
  for o in shielded do let _ ← removeCounters o .shield 1
  let ds := ds.filter fun d => d.n > 0 && !shielded.any fun o => d.to == .object o
  let mut facts : List Fact := []
  let mut excess := 0
  let mut minus : List (PlayerId × ObjId × Nat) := []
  for d in ds do
    let c := e.chars d.src
    let has (k : KeywordKind) := c.hasKeyword k
    facts := facts ++ [.damaged d.src d.to d.n d.combat]
    match d.to with
    | .player p =>
      if has .infect then putPlayerCounters p .poison d.n
      else
        loseLifeQuietly p d.n
        facts := facts ++ [.lostLife p d.n]
      if d.combat then
        let toxic := (c.keywords.filter (·.kind == .toxic)).foldl (· + ·.n) 0
        if toxic > 0 then putPlayerCounters p .poison toxic
      modify fun g => g.modifyPlayer p fun q => { q with
        stats.damageTaken := q.stats.damageTaken + d.n
        commanderDamage := match d.combat, g.commanderIn d.src with
          | true, some x => addCount q.commanderDamage ((g.obj x).owner, (g.obj x).card.name) d.n
          | _, _ => q.commanderDamage }
    | .object o =>
      let t := e.chars o
      let already := (ds.takeWhile (· != d)).foldl (fun n d' => if d'.to == d.to then n + d'.n else n) 0
      excess := excess + (d.n - (e.lethal o (has .deathtouch) - already))
      if t.isCreature then
        if has .infect || has .wither then minus := minus ++ [(e.controller d.src, o, d.n)]
        else modify fun g => g.modifyObj o fun ob => { ob with
          damage := ob.damage + d.n, deathtouched := ob.deathtouched || has .deathtouch }
      if t.hasType .planeswalker then let _ ← removeCounters o .loyalty d.n
      if t.hasType .battle then let _ ← removeCounters o .defense d.n
  modify fun g => { g with
    damageLog := g.damageLog ++ ds.map fun d =>
      let c := e.chars d.src
      { src := d.src, to := d.to, n := d.n, combat := d.combat, controller := c.controller
        subtypes := c.subtypes, everyCreatureType := c.everyCreatureType
        commander := (g.commanderIn d.src).isSome } }
  -- the source's controller puts them there (120.3d)
  for (p, o, n) in minus do putCounters p [o] .m1m1 n
  notice e facts
  for d in ds do
    if (e.chars d.src).hasKeyword .lifelink then
      let _ ← gainLife (e.controller d.src) d.n
    -- whoever controls a creature that deals combat damage to the monarch becomes the monarch
    if d.combat && (e.chars d.src).isCreature && g.monarch.any (d.to == .player ·) then
      modify fun g => { g with pending := g.pending ++ [{
        body := Body.of (.becomeMonarch .you), key := { obj := g.objs.size }
        ctx := { you := e.controller d.src, source := g.objs.size } }] }
    if let .player p := d.to then
      if d.combat && (e.chars d.src).isCreature && (g.player p).designations.contains "initiative" then
        modify fun g => { g with pending := g.pending ++ [{
          body := Body.of (.takeInitiative .you), key := { obj := g.objs.size }
          ctx := { you := e.controller d.src, source := g.objs.size } }] }
  return (ds.foldl (fun n d => n + d.n) 0, excess)

/-! ## Tapping, attaching, transforming -/

@[cr "701.26" "701.26a" "107.5"]
def tapObjs (os : List ObjId) : M (List ObjId) := do
  let e₀ := (← get).env
  let os := os.filter fun o => (e₀.g.obj o).live && !(e₀.g.obj o).tapped
  for o in os do modify fun g => g.modifyObj o fun ob => { ob with tapped := true }
  notice e₀ (os.map .tapped)
  return os

/-- Untap permanents.  A stun counter is removed instead of untapping (122.1d). -/
@[cr "701.26b" "122.1d" "107.6"]
def untapObjs (os : List ObjId) : M (List ObjId) := do
  let e₀ := (← get).env
  let os := os.filter fun o => (e₀.g.obj o).live && (e₀.g.obj o).tapped
    && !(e₀.chars o).quality .cantUntap
  let (stunned, free) := os.partition fun o => (e₀.g.obj o).counter .stun > 0
  for o in stunned do let _ ← removeCounters o .stun 1
  for o in free do modify fun g => g.modifyObj o fun ob => { ob with tapped := false }
  notice e₀ (free.map .untapped)
  return free

/-- Attach something to an object or player.  Nothing happens if it isn't allowed (701.3b), and it
gets a new timestamp if it moves (613.7e). -/
@[cr "701.3" "701.3a" "701.3b" "701.3c" "613.7e" "301.5b"]
def attach (a : ObjId) (t : Target) (anyway : Bool := false) : M Unit := do
  let g ← get
  if !(g.obj a).live || (g.obj a).zone != .battlefield then return
  let e := g.env
  if (anyway || e.canAttach a t) && (g.obj a).attachedTo != some t then
    set { g.modifyObj a (fun o => { o with attachedTo := some t, timestamp := g.clock }) with
      clock := g.clock + 1 }
    if let some old := (g.obj a).attachedTo then
      let host := match old with | .object h => some h | .player _ => none
      notice e [.did .unattach (e.controller a) (some a) host 0 []]

/-- Attachments come off but stay on the battlefield. -/
@[cr "603.10c"]
def unattachObjs (os : List ObjId) : M Unit := do
  let e := (← get).env
  let os := os.filter fun o => (e.g.obj o).live && (e.g.obj o).attachedTo.isSome
  for o in os do modify fun g => g.modifyObj o fun ob => { ob with attachedTo := none }
  -- if what it was attached to has left, it came off then
  notice e (os.filterMap fun o => match (e.g.obj o).attachedTo with
    | some (.object h) => if (e.g.obj h).live then
        some (.did .unattach (e.controller o) (some o) (some h) 0 []) else none
    | _ => some (.did .unattach (e.controller o) (some o) none 0 []))

/-- Carry out the "as this transforms" or "as this is turned face up" abilities that an object has once
that has happened. -/
@[cr "614.1e" "701.27i" "708.11" "303.4k"]
def turnedOver (o : ObjId) (pick : Replacement → Option AsEnters) : M Unit := do
  let e := (← get).env
  for a in e.abilities o do
    if let .static (.replacement r) .. := a.ability then
      if pick r == some .host then
        -- it's looked at as it is face up (303.4k)
        let now := (← get).env
        if (now.chars o).isAura then
          let opts := (now.attachable o).map fun t => (t.choice, t)
          if let [t] := ← choose (e.controller o) .asEnters opts 0 1 then
            modify fun g => g.modifyObj o fun ob => { ob with attachedTo := some t }
      else if let some c := pick r then
        (← chooseAs (e.controller o) c).store o

/-- The characteristics of a merged permanent: those of its topmost component, together with the abilities of
all the others (702.140e).  Each component may have been transformed or flipped since it merged. -/
@[cr "731.2a" "731.2d" "731.2e" "731.2h" "731.2i"]
def _root_.MTG.Game.remerge (g : Game) (o : ObjId) : Game :=
  let ob := g.obj o
  let part (x : ObjId) : Obj :=
    if x == o then { ob with copyOf := ob.ownCopy, faceDown := false } else { g.obj x with faceDown := false }
  match ob.pile with
  | [] => g
  | top :: rest =>
    let face := (part top).copiable
    let more := rest.flatMap fun x => (part x).copiable.abilities
    let kind := (part top).kind
    g.modifyObj o fun ob => { ob with
      copyOf := some { face with abilities := face.abilities ++ more }, topKind := some kind }

/-- Turn a face-down permanent face up.  An instant or sorcery card, or a merged permanent with one, stays
face down (701.40g, 731.2g). -/
@[cr "701.40g" "701.58g" "708.7" "708.8" "708.11" "731.2f" "731.2g"]
def turnUp (o : ObjId) : M Unit := do
  let g ← get
  let ob := g.obj o
  let quick (c : Card) := c.front.line.types.contains .instant || c.front.line.types.contains .sorcery
  if !ob.faceDown || quick ob.card || ob.components.any fun x => quick (g.obj x).card then return
  modify fun g => { g.modifyObj o (fun ob => { ob with
    faceDown := false, back := false, timestamp := g.clock, under := []
    designations := ob.designations.filter fun d => d != "manifested" && d != "cloaked" }) with
      clock := g.clock + 1 }
  modify (·.remerge o)
  turnedOver o fun | .asTurnedFaceUp c => some c | _ => none

/-- Turn permanents face down.  Nothing happens to one that is face down already, or that is or contains a
double-faced or meld card. -/
@[cr "708.2b" "712.13" "713.7" "731.2f" "731.2j"]
def turnDown (os : List ObjId) : M (List ObjId) := do
  let g ← get
  let twoFaced (o : ObjId) := (g.obj o).card.back.isSome &&
    (g.obj o).card.layout matches .transforming | .modalDoubleFaced | .meld
  let os := os.filter fun o => let ob := g.obj o
    ob.live && ob.zone == .battlefield && !ob.faceDown && !twoFaced o && !ob.components.any twoFaced
  for o in os do modify fun g =>
    { g.modifyObj o (fun ob => { ob with faceDown := true, under := [], timestamp := g.clock }) with clock := g.clock + 1 }
  return os

@[cr "712.12a" "701.27" "701.27a" "701.27c" "701.27d" "701.28a" "712.9" "613.7g"]
def transformObjs (os : List ObjId) : M (List ObjId) := do
  let e₀ := (← get).env
  let os := os.filter fun o =>
    let ob := e₀.g.obj o
    ob.live && ob.zone == .battlefield && !ob.faceDown && (o :: ob.components).any fun x =>
      e₀.g.canTurnOver x
  for o in os do modify fun g =>
    let g := ((o :: (g.obj o).components).filter g.canTurnOver).foldl (init := g) fun g x =>
      g.modifyObj x fun ob => { ob with back := !ob.back }
    { (g.modifyObj o (fun ob => { ob with timestamp := g.clock, transformedAt := some g.clock })).remerge o with
      clock := g.clock + 1 }
  for o in os do turnedOver o fun | .asTransforms c => some c | _ => none
  notice e₀ (os.map .transformed)
  return os

@[cr "506.4" "506.4a" "701.19a"]
def removeFromCombat (o : ObjId) : M Unit :=
  modify fun g => { g with combat.attackers :=
    (g.combat.attackers.filter (·.obj != o)).map fun a =>
      { a with blockers := a.blockers.filter (· != o) } }

/-- Permanents phase out: they leave combat, and abilities that trigger on it look back in time. -/
@[cr "506.4" "603.10b" "702.26c"]
def phaseOutObjs (os : List ObjId) : M Unit := do
  let e := (← get).env
  modify (·.phaseOut os)
  let now ← get
  let gone := e.g.battlefield.filter fun o => (now.obj o).phasedOut && !(e.g.obj o).phasedOut
  for o in gone do removeFromCombat o
  notice e (gone.map fun o => .did .phaseOut (e.controller o) (some o) none 0 [])

/-! ## Leaving the battlefield in various ways -/

/-- Of permanents that would be destroyed, those that nothing saves.  Shield counters only help
against effects, not against lethal damage (122.1c). -/
@[cr "701.8a" "701.8b" "701.8c" "701.19" "701.19a" "701.19b" "701.19c" "702.12b" "122.1c" "702.89a"
     "614.8"]
def doomed (os : List ObjId) (noRegen : Bool := false) (byEffect : Bool := true) :
    M (List ObjId) := do
  let e := (← get).env
  let os := os.filter fun o => (e.g.obj o).live && (e.g.obj o).zone == .battlefield
    && !(e.chars o).hasKeyword .indestructible
  let mut out : List ObjId := []
  for o in os do
    let ob := (← get).obj o
    let umbra := (e.visible .battlefield).find? fun a =>
      (e.g.obj a).attachedTo == some (.object o) && (e.g.obj a).live &&
        (e.abilities a).any fun i => i.ability matches .static (.replacement .umbra) ..
    -- a static ability regenerates it every time (701.19b)
    let always := (e.abilities o).any fun i => i.ability matches .static (.replacement .regenerate) ..
    if byEffect && ob.counter .shield > 0 then let _ ← removeCounters o .shield 1
    else if (ob.regenerationShields > 0 || always) && !noRegen && !(e.chars o).quality .cantBeRegenerated then
      modify fun g => g.modifyObj o fun ob => { ob with
        regenerationShields := ob.regenerationShields - 1, damage := 0, deathtouched := false }
      let _ ← tapObjs [o]
      removeFromCombat o
    else if let some a := umbra then
      modify fun g => g.modifyObj o fun ob => { ob with damage := 0, deathtouched := false }
      out := out ++ [a]
    else out := out ++ [o]
  return out.eraseDups

/-- Destroy permanents (701.8).  Returns those really destroyed, as they last existed. -/
@[cr "701.8" "701.8a"]
def destroyObjs (os : List ObjId) (noRegen : Bool := false) : M (List ObjId) := do
  let os ← doomed os noRegen
  let _ ← moveAll (os.map fun o => { obj := o, dest := .graveyard, cause := .destroy })
  return os

@[cr "701.21" "701.21a"]
def sacrificeObjs (p : PlayerId) (os : List ObjId) : M (List ObjId) := do
  let e := (← get).env
  let os := os.filter fun o => (e.g.obj o).live && (e.g.obj o).zone == .battlefield
    && e.controller o == p
  let _ ← moveAll (os.map fun o => { obj := o, dest := .graveyard, cause := .sacrifice })
  return os

/-- Discard cards from hand (701.9). `by_` is the player whose spell or ability caused it. -/
@[cr "701.9" "701.9a" "702.35a" "702.35b" "702.35c"]
def discardCards (os : List ObjId) (by_ : Option PlayerId := none) : M (List (Option ObjId)) := do
  let e := (← get).env
  let os := os.filter fun o => (e.g.obj o).live && (e.g.obj o).zone == .hand
  let mad (o : ObjId) := (e.chars o).keywords.find? (·.kind == .madness)
  let r ← moveAll <| os.map fun o =>
    let ob := e.g.obj o
    -- "If a spell or ability an opponent controls causes you to discard this card …"
    let trap := (match by_ with | some p => p != ob.owner | none => false) &&
      (e.abilities o).any fun a =>
        a.ability matches .static (.replacement .discardedByOpponent) ..
    { obj := o, dest := if trap then .battlefield else if (mad o).isSome then .exile else .graveyard
      cause := .discard, by_ }
  -- a card discarded this way may be cast for its madness cost
  for (o, new) in os.zip r do
    if let (some k, some n) := (mad o, new) then
      if ((← get).obj n).zone == .exile then
        modify fun g => { g with pending := g.pending ++ [{
          body := Body.of (.castFree (.ref .event) 1 { cost := .alternative k.cost, tag := "madness" } >>
            .ite (.cmp .thatMuch .eq 0) .giveUpMadness .skip)
          key := { obj := n, index := 996 }
          ctx := { you := (e.g.obj o).owner, source := n
                   event := { object := some n, newObject := some n } } }] }
  return r

/-! ## Drawing and milling -/

@[cr "701.17" "701.17a" "701.17b"]
def mill (p : PlayerId) (n : Nat) : M (List ObjId) := do
  let os := ((← get).player p).library.take n
  let _ ← moveAll (os.map fun o => { obj := o, dest := .graveyard, cause := .mill })
  return os

/-- Draw one card (121.1), or do something else instead. -/
@[cr "603.11" "607.2h" "702.94a" "702.94b" "121.1" "121.2" "121.4" "121.6" "121.6b" "121.9" "702.52a" "704.5b" "614.11"]
def drawOne (p : PlayerId) : M (List ObjId) := do
  let e₀ := (← get).env
  let g := e₀.g
  if (g.player p).lost || e₀.playerHas p .cantDraw then return []
  let dredges := (g.player p).graveyard.filterMap fun o =>
    ((e₀.chars o).keywords.find? fun k => k.kind == .dredge
      && k.n ≤ (g.player p).library.length).map fun k => (Choice.object o, (o, k.n))
  if let some (o, n) := (← choose p .orderReplacements dredges 0 1).head? then
    let _ ← mill p n
    let _ ← moveAll [{ obj := o, dest := .hand }]
    return []
  match (g.player p).library with
  | [] =>
    set (g.modifyPlayer p fun q => { q with drewFromEmpty := true })
    return []
  | o :: _ =>
    let extra := e₀.waiting.filterMap fun w => match w.r with
      | .draw who c => if ((e₀.withCtx w.c).players who).contains p then some c else none
      | _ => none
    let total := extra.foldl (fun n c => c.apply n) 1
    let r ← moveAll [{ obj := o, dest := .hand, cause := .draw }]
    modify fun g => g.modifyPlayer p fun q => { q with stats.cardsDrawn := q.stats.cardsDrawn + 1 }
    let new := (r.head?.join).getD o
    notice e₀ [.drew p new]
    -- a card drawn while a spell is being cast stays face down until that's done (121.8)
    if g.casting then modify fun g => g.modifyObj new fun ob => { ob with hidden := some [] }
    -- the first card drawn in a turn may be revealed for its miracle ability
    if ((← get).player p).stats.cardsDrawn == 1 then
      if let some k := ((← get).env.chars new).keywords.find? (·.kind == .miracle) then
        if ← yesNo p (.may new) then
          modify fun g => g.learn (List.range g.numPlayers) [new]
          modify fun g => { g with pending := g.pending ++ [{
            body := Body.of (.castFree (.ref .event) 1 { cost := .alternative k.cost, tag := "miracle" })
            key := { obj := new, index := 995 }
            ctx := { you := p, source := new, event := { object := some new, newObject := some new } } }] }
    -- the additional cards of "draw that many plus one" aren't increased again (614.5)
    let mut all := [new]
    for _ in List.range (total - 1) do
      if let some o := ((← get).player p).library.head? then
        let e₁ := (← get).env
        let r ← moveAll [{ obj := o, dest := .hand, cause := .draw }]
        modify fun g => g.modifyPlayer p fun q =>
          { q with stats.cardsDrawn := q.stats.cardsDrawn + 1 }
        notice e₁ [.drew p ((r.head?.join).getD o)]
        all := all ++ [(r.head?.join).getD o]
    return all

@[cr "121.2" "121.2a" "121.2b"]
def draw (p : PlayerId) (n : Nat) : M (List ObjId) := do
  let mut all := []
  for _ in List.range n do all := all ++ (← drawOne p)
  return all

/-! ## Creating tokens -/

/-- The faces of a token that is a copy of this object, and whether its back face is up.  A copy of a
double-faced permanent or card can transform just like it. -/
@[cr "707.8a"]
def _root_.MTG.Game.tokenFaces (g : Game) (o : ObjId) (exceptions : List Mod) : Face × Option Face × Bool :=
  let ob := g.current o
  let now := ob.toCopy.except exceptions
  match ob.card.layout, ob.card.back with
  | .transforming, some b =>
    if ob.faceDown then (now, none, false)
    else if ob.copyOf.isSome then (now, some now, ob.back)
    else (ob.card.front.except exceptions, some (b.except exceptions), ob.back)
  | _, _ => (now, none, false)

/-- Create tokens (111.2, 701.7).  A token starts outside the game and enters the battlefield like
any other permanent, so everything that looks at permanents entering applies to it. -/
@[cr "111.1" "111.2" "111.3" "111.4" "111.5" "701.7" "701.7a" "701.7b" "614.1a" "616.1f"]
def createTokens (p : PlayerId) (n : Nat) (t : Face) (tapped := false)
    (attacking : Option Defender := none) (back : Option Face := none)
    (counters : List (CounterKind × Nat) := []) (attachTo : Option Target := none) (backUp := false) :
    M (List ObjId) := do
  let e := (← get).env
  if (e.g.player p).lost || n == 0 then return []
  -- they may be copies of something else instead
  let mut (t, back, backUp) := (t, back, backUp)
  for w in e.waiting do
    if let .tokensAreCopies r := w.r then
      if w.c.you == p then
        if let some o := ((e.withCtx w.c).refs r).head? then
          if ← yesNo p (.may w.c.source) then (t, back, backUp) := e.g.tokenFaces o []
  let cs := e.waiting.filterMap fun w => match w.r with
    | .createTokens who c =>
      if ((e.withCtx w.c).players who).contains p then some (w.c.source, c) else none
    | _ => none
  let n ← applyChanges p n cs
  let mut ids : List ObjId := []
  for _ in List.range n do
    let (g, id) := (← get).newObj fun id =>
      { id, kind := .token, owner := p, controller := p, zone := .outside
        card := { front := t, back, layout := if back.isSome then .transforming else .normal } }
    set g
    ids := ids ++ [id]
  if n > 0 then modify fun g => g.modifyPlayer p fun q =>
    { q with stats.tokensCreated := q.stats.tokensCreated + 1 }
  let r ← moveAll (ids.map fun o =>
    { obj := o, dest := .battlefield, tapped, attacking, counters, attachTo, back := backUp })
  return r.filterMap id

/-! ## Predefined tokens -/

namespace Token

/-- "Sacrifice this artifact: …" -/
private def sacFor (t : ArtifactType) (name : String) (cost : List Cost) (e : Effect)
    (sorcerySpeed := false) : Face :=
  { name, line := { types := [.artifact], subtypes := [.artifact t] }
    abilities := [.activated { cost := cost ++ [.sacrificeSelf], body := Body.of e, sorcerySpeed }] }

@[cr "111.10" "111.10a"]
def treasure : Face := sacFor .treasure "Treasure" [.tap] (.addMana (.anyOneColor 1))
@[cr "111.10b"]
def food : Face := sacFor .food "Food" [.mana [.generic 2], .tap] (.gainLife .you 3)
@[cr "111.10c"]
def gold : Face := sacFor .gold "Gold" [] (.addMana (.anyOneColor 1))
@[cr "111.10f"]
def clue : Face := sacFor .clue "Clue" [.mana [.generic 2]] (.draw .you 1)
@[cr "111.10g"]
def blood : Face := sacFor .blood "Blood" [.mana [.generic 1], .tap, .discard 1 .any] (.draw .you 1)
@[cr "111.10h"]
def powerstone : Face :=
  { name := "Powerstone", line := { types := [.artifact], subtypes := [.artifact .powerstone] }
    abilities := [.activated {
      cost := [.tap]
      body := Body.of (.addMana (.exactly [.colorless])
        { onlyCast := some (.type .artifact), orActivate := some .any }) }] }

/-- An ordinary creature token. -/
def creature (name : String) (colors : List Color) (ts : List CreatureType) (p t : Int)
    (keywords : List KeywordKind := []) (abilities : List Ability := []) : Face :=
  { name, colorIndicator := colors, power := some p, toughness := some t
    line := { types := [.creature], subtypes := ts.map .creature }
    abilities := keywords.map (fun k => .keyword { kind := k }) ++ abilities }

end Token

end MTG
