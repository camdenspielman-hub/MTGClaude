import MTG.Turn

/-!
# Agents

The rules say which answers are legal; an agent picks one.  This file contains a solver that taps
lands sensibly, a scripted agent for tests, and a random agent.
-/

namespace MTG

/-! ## Paying mana -/

/-- One way a mana ability could be used: the mana it would add. -/
structure Source where
  key : AbilityKey
  mana : List ManaType
  /-- sources that cost something more than tapping are used last -/
  price : Nat
  deriving Repr, Inhabited, BEq

/-- What an effect could add if everything goes the usual way. -/
def possibleMana (e : Env) : Effect → List (List ManaType)
  | .addMana m _ => match m with
    | .exactly ms => [ms]
    | .oneOf ms => ms.map ([·])
    | .anyOneColor n => Color.all.map fun c => List.replicate (e.nat n) (.color c)
    | .manyOf n ms => ms.map fun t => List.replicate (e.nat n) t
    | .many n t => [List.replicate (e.nat n) t]
    | .commanderIdentity => (e.g.commanderColors e.c.you).map fun c => [ManaType.color c]
    | .chosenColor => ((e.g.obj e.c.source).chosenColor.map fun c => [ManaType.color c]).toList
    | .eachColorAmong s =>
      let os := e.select s
      [(Color.all.filter fun k => os.any fun o => (e.chars o).colors.contains k).map ManaType.color]
    | .typeProduced => e.c.event.mana.eraseDups.map ([·])
    | .symbols ss => ss.foldl (init := [[]]) fun all s =>
      let ways : List (List ManaType) := match s with
        | .colored c | .phyrexian c => [[.color c]]
        | .colorless => [[.colorless]]
        | .generic n => [List.replicate n .colorless]
        | .hybrid a b | .hybridPhyrexian a b => [[.color a], [.color b]]
        | .monoHybrid n c => [[.color c], List.replicate n .colorless]
        | .colorlessHybrid c => [[.color c], [.colorless]]
        | _ => [[]]
      all.flatMap fun l => ways.map (l ++ ·)
  | .seq a b => match possibleMana e a, possibleMana e b with
    | [], l | l, [] => l
    | l, m => l.flatMap fun x => m.map (x ++ ·)
  | .ite c a b => if e.cond c then possibleMana e a else possibleMana e b
  | .as _ a => possibleMana e a
  | _ => []

def riderOf : Effect → ManaRider
  | .addMana _ r => r
  | .seq a b => match a with | .addMana _ r => r | _ => riderOf b
  | _ => {}

/-- Mana abilities `p` could use right now for this purpose. -/
def sources (e : Env) (p : PlayerId) (pu : Purpose) : List Source :=
  -- the permanent whose ability is being activated is probably needed for its own cost
  let busy := e.g.stack.head?.bind fun s => (e.g.obj s).text.map (·.ctx.source)
  -- triggered mana abilities that will add something extra (106.12a)
  let extras := e.triggers.filterMap fun (_, c, t) => match t.event with
    | .tapsForMana w f => if ((e.withCtx c).players w).contains p && t.body.couldBeMana then
        some (e.withCtx c, f, (t.body.modes.head?.map (·.effect)).getD .skip) else none
    | _ => none
  -- replacement effects that make a tapped permanent produce more (106.12b)
  let factors := e.waiting.filterMap fun w => match w.r with
    | .mana ws f ch => some (e.withCtx w.c, ws, f, ch)
    | _ => none
  let more (o : ObjId) (ms : List ManaType) : List ManaType :=
    let n := factors.foldl (init := ms.length) fun n (ew, ws, f, ch) =>
      if (ew.players ws).contains p && ew.sat f o then ch.apply n else n
    if factors.isEmpty then ms else (List.range n).map fun i => ms[i % ms.length]?.getD .colorless
  (e.activatable p true).flatMap fun (i, a) =>
    let bonus (made : List ManaType) := if !a.cost.contains .tap then [] else extras.flatMap fun (ec, f, eff) =>
      let event : EventInfo := { object := some i.key.obj, player := some p, mana := made }
      if ec.sat f i.key.obj then (possibleMana (ec.withCtx { ec.c with event }) eff).headD [] else []
    let ea := e.ofObj i.key.obj i.granter
    let effect := (a.body.modes.head?.map (·.effect)).getD .skip
    let price := a.cost.foldl (fun n c => match c with
      | .tap => n
      | .mana _ => n + 100
      | _ => n + 10) ((if (e.chars i.key.obj).isCreature then 1 else 0) +
        if busy == some i.key.obj then 50 else 0)
    let ok := e.mayUse pu { type := .colorless, source := some i.key.obj, rider := riderOf effect }
    if price ≥ 100 || !ok then [] else
    (possibleMana ea effect).map fun mana =>
      let made := if a.cost.contains .tap then more i.key.obj mana else mana
      { key := i.key, mana := made ++ bonus made, price }

/-- Find sources that, together with the pool, pay for the symbols.  Symbols that few sources can pay
come first; `budget` bounds the search.  Sources with other uses are saved: those that cost more, make
more colors, or make a color that is scarce. -/
def solve : Nat → List ManaSymbol → Nat → List ManaUnit → List Source → Option (List Source)
  | 0, _, _, _, _ => none
  | budget + 1, syms, generic, pool, srcs =>
    let score (s : Source) : Nat :=
      let breadth := (srcs.filter (·.key.obj == s.key.obj)).length
      let common := if s.mana.contains .colorless then 90 else
        min 90 (srcs.filter fun t => t.mana.any s.mana.contains).length
      s.price * 10000 + breadth * 100 + (90 - common)
    let best (l : List Source) : Option Source :=
      l.foldl (init := none) fun b s => match b with
        | some b => if score s < score b then some s else some b
        | none => some s
    let use (s : Source) := (solve budget syms generic
      (pool ++ s.mana.map fun m => { type := m }) (srcs.filter (·.key.obj != s.key.obj))).map (s :: ·)
    match syms with
    | [] => if pool.length ≥ generic then some [] else (best srcs).bind use
    | sym :: rest => match pool.find? (·.pays false sym) with
      | some u => solve budget rest generic (pool.erase u) srcs
      | none => (best (srcs.filter fun s =>
          s.mana.any fun m => ({ type := m } : ManaUnit).pays false sym)).bind use

/-- A plan for paying a plain cost, or `none`. -/
def planMana (e : Env) (p : PlayerId) (cost : ManaCost) (pu : Purpose) : Option (List Source) :=
  let symbols := cost.filter fun | .generic _ => false | _ => true
  let srcs := sources e p pu
  let rare := symbols.mergeSort fun a b =>
    let n (s : ManaSymbol) := (srcs.filter fun x =>
      x.mana.any fun m => ({ type := m } : ManaUnit).pays false s).length
    n a ≤ n b
  solve 60 rare cost.genericPart ((e.g.player p).mana.filter (e.mayUse pu)) srcs

/-- What the mana being asked for will be spent on. -/
def purposeNow (g : Game) : Purpose :=
  match g.stack.head? with
  | some s => match (g.obj s).text with
    | some t => .activate t.ctx.source (g.env.keywordOf t.key)
    | none => .cast s
  | none => .other

/-- Choose the simplest concrete form of a cost, for planning. -/
def roughCost (m : ManaCost) : ManaCost :=
  m.map fun
    | .hybrid a _ => .colored a
    | .monoHybrid _ c | .colorlessHybrid c | .phyrexian c => .colored c
    | .hybridPhyrexian a _ => .colored a
    | .x => .generic 0
    | s => s

/-- Can the player's mana, or one of their mana sources, pay for this symbol? -/
def canProduce (e : Env) (p : PlayerId) (pu : Purpose) (s : ManaSymbol) : Bool :=
  ((e.g.player p).mana.any fun u => e.mayUse pu u && u.pays false s) ||
    (sources e p pu).any fun x => x.mana.any fun m => ({ type := m } : ManaUnit).pays false s

/-- The plain symbols that can stand for a symbol, the most natural one first. -/
def forms : ManaSymbol → List ManaSymbol
  | .hybrid a b => [.colored a, .colored b]
  | .monoHybrid n c => [.colored c, .generic n]
  | .colorlessHybrid c => [.colored c, .colorless]
  | .phyrexian c => [.colored c, .generic 0]
  | .hybridPhyrexian a b => [.colored a, .colored b, .generic 0]
  | s => [s]

/-- A plain form of the cost that the player can pay, if there is one among the first few. -/
def payableForm (e : Env) (p : PlayerId) (pu : Purpose) (m : ManaCost) : Option ManaCost :=
  let ways := m.foldr (init := [[]]) fun s acc => ((forms s).flatMap fun f => acc.map (f :: ·)).take 64
  ways.find? fun w => (planMana e p w pu).isSome

/-- The cheapest concrete form of a cost given what the player's mana sources make: another color for
a hybrid symbol, or nothing for a Phyrexian symbol that has to be paid with life. -/
def roughCostFor (e : Env) (p : PlayerId) (pu : Purpose) (m : ManaCost) : ManaCost :=
  let can (c : Color) : Bool := canProduce e p pu (.colored c)
  if (m.filter fun s => (forms s).length > 1).length > 1 then
    if let some w := payableForm e p pu m then w else roughCost m
  else roughCost <| m.map fun
    | .hybrid a b => .colored (if can a then a else b)
    | .monoHybrid n c => if can c then .colored c else .generic n
    | .colorlessHybrid c => if can c then .colored c else .colorless
    | .phyrexian c => if can c then .colored c else .generic 0
    | .hybridPhyrexian a b => if can a then .colored a else if can b then .colored b else .generic 0
    | s => s

/-- Could `p` pay for this action?  Only an estimate, used to avoid proposing hopeless actions. -/
def affordable (g : Game) (p : PlayerId) (a : Action) : Bool :=
  let e := g.env
  match a with
  | .cast o i => match (e.permissions p o)[i]? with
    | none => false
    | some q =>
      let costs := match q.cost with
        | .normal => [Cost.mana (((g.obj o).faceFor q).manaCost.getD [])]
        | .free => []
        | .alternative cs => cs
      let extra := (e.abilities o).flatMap fun x => match x.ability with
        | .static (.additionalCost cs) _ _ => cs
        | _ => []
      let mana := (costs ++ extra ++ q.additional).flatMap fun | .mana m => m | _ => []
      let (more, less, lessMana) := e.costChanges p o
      let mana := if e.anyManaFor p q o then ManaCost.anyType mana else mana
      let mana := ManaCost.reduce (.generic more :: roughCostFor e p (.cast o) mana) less
      (planMana e p (mana.reduceBy lessMana) (.cast o)).isSome
  | .activate k => match (e.activatable p).find? (·.1.key == k) with
    | none => false
    | some (i, a) =>
      let mana := a.cost.flatMap fun | .mana m => m | _ => []
      let (more, less, lessBy) := e.abilityCostChanges p i a
      let mana := ManaCost.reduce (.generic more :: roughCostFor e p (.activate k.obj (e.keywordOf k)) mana) less
      (planMana e p (mana.reduceBy lessBy) (.activate k.obj (e.keywordOf k))).isSome
  | _ => true

/-- Answer the questions that come up while paying mana.  `none` for other questions. -/
def payAnswer (g : Game) (q : Query) : Option (List Nat) :=
  match q with
  | .choose who (.manaAbility cost) opts _ _ =>
    let e := g.env
    match planMana e who cost (purposeNow g) with
    | some (s :: _) => some ((opts.findIdx? (· == .action (.activate s.key))).toList)
    | _ => some []
  | .choose who (.choose src) opts 1 1 =>
    -- which color should this source make?  Look at what the spell on the stack still needs.
    if opts.all (fun | .color _ | .mana _ => true | _ => false) && !opts.isEmpty then
      match g.stack.head? with
      | none => some [0]
      | some s =>
        let cost := roughCost (((g.env.chars s).manaCost).getD
          (((g.obj s).text.map fun t => match (g.env.abilities t.key.obj).find? (·.key == t.key) with
            | some { ability := .activated a, .. } => a.cost.flatMap fun | .mana m => m | _ => []
            | _ => []).getD []))
        let pool := (g.player who).mana
        let missing := cost.foldl (init := (([] : List ManaSymbol), pool)) fun (miss, pool) sym =>
          match sym with
          | .colored _ | .colorless => match pool.find? (·.pays false sym) with
            | some u => (miss, pool.erase u)
            | none => (miss ++ [sym], pool)
          | _ => (miss, pool)
        let want := missing.1.filterMap fun
          | .colored c => opts.findIdx? fun o => o == .color c || o == .mana (.color c)
          | .colorless => opts.findIdx? (· == .mana .colorless)
          | _ => none
        let _ := src
        some [want.headD 0]
    else none
  | .choose who (.payWith s others) opts _ _ =>
    -- the first kind of mana that leaves the rest of the cost payable, or that can be had at all, or else life
    -- or generic mana
    let e := g.env
    let pu := purposeNow g
    let can (c : Choice) : Bool := match c with
      | .color c => canProduce e who pu (.colored c)
      | .mana _ => canProduce e who pu .colorless
      | _ => true
    let fits (i : Nat) : Bool := match (forms s)[i]? with
      | some f => (payableForm e who pu (f :: others)).isSome
      | none => false
    let good := if opts.length > 1 && (forms s).length == opts.length then (List.range opts.length).find? fits else none
    some [good.getD ((opts.findIdx? can).getD 0)]
  | _ => none

/-! ## A scripted agent for tests -/

/-- One line of a script: what a player does the next time it's possible. -/
inductive Say where
  /-- with priority: cast the card with this name (`way` picks among several methods) -/
  | cast (name : String) (way : Nat := 0)
  | play (name : String)
  /-- activate the `n`-th usable non-mana ability of the permanent with this name -/
  | use (name : String) (n : Nat := 0)
  /-- exile a card from hand with suspend, foretell or plot -/
  | aside (name : String)
  /-- unlock the door with this name -/
  | unlock (name : String)
  | faceUp (name : String)
  /-- another special action, by its label: "stop …", "ignore …", "throw away …", "companion" -/
  | special (label : String)
  /-- do nothing until this step (of any turn, or of this player's turn) -/
  | wait (s : Step) (mine : Bool := false)
  /-- do nothing until there's a permanent with this name -/
  | once (name : String)
  /-- let the stack resolve completely before going on -/
  | resolve
  /-- answer the next question by picking the options with these labels, in order -/
  | pick (names : List String)
  | num (n : Nat)
  | yes
  | no
  | attack (names : List String)
  | block (pairs : List (String × String))
  /-- the next random number asked for is this one, counting from 1: a die roll, or 2 for heads -/
  | roll (n : Nat)
  deriving Repr, Inhabited, BEq

structure Script where
  /-- one queue per player -/
  lines : List (List Say)
  seed : Nat := 1
  /-- who had to choose something, in order; priority, combat and mana don't count -/
  asked : List PlayerId := []
  deriving Inhabited

def nameOf (g : Game) (o : ObjId) : String :=
  let n := (g.env.chars o).name
  if n == "" then match (g.obj o).text with
    | some t => (g.env.chars t.ctx.source).name
    | none => if (g.obj o).hidden.isSome then (g.obj o).card.front.name else "face-down"
  else n

def Choice.describe (g : Game) : Choice → String
  | .yes => "yes" | .no => "no"
  | .object o => nameOf g o
  | .player p => s!"player {p}"
  | .label s => s
  | .mode i => s!"mode {i}"
  | .color c => (reprStr c).splitOn "." |>.getLastD ""
  | .mana m => reprStr m
  | .manaUnit m _ => reprStr m
  | .creatureType t => (CreatureType.table.find? (·.2 == t)).map (·.1) |>.getD "?"
  | .cardName s => s
  | .counter k => reprStr k
  | .attack a d => s!"{nameOf g a} attacks {match d with
      | .player p => s!"player {p}" | .object o => nameOf g o}"
  | .block b a => s!"{nameOf g b} blocks {nameOf g a}"
  | .action a => match a with
    | .pass => "pass"
    | .playLand o _ => s!"play {nameOf g o}"
    | .cast o _ => s!"cast {nameOf g o}"
    | .activate k => s!"use {nameOf g k.obj}"
    | .turnFaceUp o => s!"turn up {nameOf g o}"
    | .setAside o i => s!"set aside {nameOf g o} ({i})"
    | .unlock o right => s!"unlock {(if right then (g.obj o).card.back.getD {} else (g.obj o).card.front).name}"
    | .stopEffect group => "stop " ++ ((g.lasting.find? fun l => l.stop.any (·.2.2 == group)).map fun l =>
        nameOf g l.ctx.source).getD "?"
    | .ignoreEffect o => s!"ignore {nameOf g o}"
    | .discardThis o => s!"throw away {nameOf g o}"
    | .companion => "companion"
    | .concede => "concede"

/-- A question and the answer it got, for traces. -/
def Query.describe (g : Game) (q : Query) (a : Option (List Nat)) : String :=
  let shown (l : List String) := ", ".intercalate l
  match q with
  | .choose who why opts lo hi =>
    let names := opts.map (Choice.describe g)
    let answer := match a with
      | some l => shown (l.map fun i => names.getD i "?")
      | none => "default"
    s!"P{who} {reprStr why} ({lo}–{hi}) [{shown names}] → {answer}"
  | .number who why lo hi => s!"P{who} {reprStr why} ({lo}–{hi}) → {a}"
  | _ => "random"

/-- A simple linear congruential generator. -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def Script.core (g : Game) (q : Query) (st : Script) : Option (List Nat) × Script :=
  let rec pickAll (left : List Nat) (labels : List String) (opts : Array String) : List Nat :=
    match labels with
    | [] => []
    | l :: ls => match left.find? fun i => opts[i]? == some l with
      | some i => i :: pickAll (left.filter (· != i)) ls opts
      | none => pickAll left ls opts
  match q with
  | .choose asked why opts _ _ =>
    -- another player may be making this player's choices
    let who := g.decider asked
    -- lines that only wait are dropped as soon as what they wait for has happened
    let waited : Say → Bool := fun
      | .resolve => (why matches .priority) && g.stack.isEmpty
      | .wait s mine => g.step == s && (!mine || g.active == who || g.decider g.active == who)
      | .once n => (g.env.visible .battlefield).any (nameOf g · == n)
      | _ => false
    let queue := ((st.lines[who]?).getD []).dropWhile waited
    let st := { st with lines := st.lines.set who queue }
    let pop (l : List Nat) (rest : List Say) :=
      (some l, { st with lines := st.lines.set who rest })
    match why with
    | .concede =>
      match ((st.lines[asked]?).getD [] : List Say) with
      | .special "concede" :: rest => (some [1], { st with lines := st.lines.set asked rest })
      | _ => (some [0], st)
    | .priority =>
      let find (p : Action → Bool) : Option Nat := opts.findIdx? fun
        | .action a => p a | _ => false
      let act (i : Option Nat) (rest : List Say) := match i with
        | some i => pop [i] rest
        | none => (some [0], st)
      match queue with
      | .cast n way :: rest => act (find fun
          | .cast o i => (nameOf g o == n || (g.env.chars o).names.contains n) && i == way
          | _ => false) rest
      | .play n :: rest => act (find fun | .playLand o _ => nameOf g o == n | _ => false) rest
      | .faceUp n :: rest => act (find fun
          | .turnFaceUp o => (g.obj o).card.name == n | _ => false) rest
      | .unlock n :: rest => act (find fun
          | .unlock o r => (if r then (g.obj o).card.back.getD {} else (g.obj o).card.front).name == n
          | _ => false) rest
      | .aside n :: rest => act (find fun | .setAside o _ => nameOf g o == n | _ => false) rest
      | .special s :: rest => act (find fun a => (Choice.action a).describe g == s) rest
      | .use n k :: rest =>
        let e := g.env
        let idx := opts.zipIdx.filterMap fun (c, i) => match c with
          | .action (.activate key) =>
            let mana := match (e.activatable asked).find? (·.1.key == key) with
              | some (_, a) => a.isMana
              | none => true
            if nameOf g key.obj == n && !mana then some i else none
          | _ => none
        act idx[k]? rest
      | _ => (some [0], st)
    | .attackers => match queue with
      | .attack ns :: rest =>
        let names := (opts.map fun | .attack a _ => nameOf g a | _ => "").toArray
        let full := (opts.map (Choice.describe g)).toArray
        -- "Bear" attacks the first possible defender; "Bear attacks Kaito" is explicit
        let picks := ns.foldl (init := ([] : List Nat)) fun acc n =>
          let free := (List.range opts.length).filter fun i => !acc.any fun j =>
            j == i || (match opts[i]?, opts[j]? with
              | some (.attack a _), some (.attack b _) => a == b
              | _, _ => false)
          acc ++ ((free.find? fun i => names[i]? == some n || full[i]? == some n).toList)
        pop picks rest
      | _ => (some [], st)
    | .blockers => match queue with
      | .block ps :: rest =>
        pop (pickAll (List.range opts.length) (ps.map fun (b, a) => s!"{b} blocks {a}")
          (opts.map (Choice.describe g)).toArray) rest
      | _ => (some [], st)
    | _ =>
      -- while something resolves, the script may say which color of mana to make
      let picked := match g.stage, why, queue with
        | .resolveTop, .choose _, .pick ns :: rest =>
          match pickAll (List.range opts.length) ns (opts.map (Choice.describe g)).toArray with
          | [] => none
          | l => some (l, rest)
        | _, _, _ => none
      if let some (l, rest) := picked then pop l rest else
      match payAnswer g q with
      | some l => (some l, st)
      | none =>
        -- a line that doesn't fit the question stays, and the question gets its default answer
        let labels := (opts.map (Choice.describe g)).toArray
        match queue with
        | .pick ns :: rest => match pickAll (List.range opts.length) ns labels with
          | [] => if ns.isEmpty then pop [] rest else (none, st)
          | l => pop l rest
        | .yes :: rest => match opts.idxOf? .yes with
          | some i => pop [i] rest
          | none => (none, st)
        | .no :: rest => match opts.idxOf? .no with
          | some i => pop [i] rest
          | none => (none, st)
        | _ => (none, st)
  | .number asked _ _ _ =>
    let who := g.decider asked
    match (st.lines[who]?).getD [] with
    | .num n :: rest => (some [n], { st with lines := st.lines.set who rest })
    | _ => (none, st)
  | .random _ =>
    -- whoever has a roll ready provides it
    match st.lines.zipIdx.findSome? fun (l, p) => match l with
      | .roll n :: rest => some (n, p, rest)
      | _ => none with
    | some (n, p, rest) => (some [n - 1], { st with lines := st.lines.set p rest })
    | none => (none, st)
  | _ => (none, st)

def Script.agent : Prog.Agent Game Script := fun g q st =>
  let (l, st) := Script.core g q st
  let st := match q with
    | .choose who why .. =>
      if why matches .priority | .concede | .manaAbility _ | .payWith .. | .attackers | .blockers then st
      else { st with asked := st.asked ++ [who] }
    | .number who .. => { st with asked := st.asked ++ [who] }
    | _ => st
  (match l with | some l => q.answer l | none => q.default, st)

/-! ## A random agent -/

structure Rng where
  state : Nat
  deriving Inhabited

def Rng.next (r : Rng) (n : Nat) : Nat × Rng :=
  let s := lcg r.state
  ((s / 2 ^ 20) % max n 1, { state := s })

/-- `k` different random numbers below `n`. -/
def Rng.sample (r : Rng) (n : Nat) : Nat → List Nat × Rng
  | 0 => ([], r)
  | k + 1 =>
    let (l, r) := r.sample n k
    let rest := (List.range n).filter (!l.contains ·)
    let (i, r) := r.next rest.length
    match rest[i]? with
    | some x => (x :: l, r)
    | none => (l, r)

/-- What a player who makes random legal moves answers, and what chance does.  The player taps mana
sensibly, prefers doing things to passing, and doesn't concede. -/
def randomCore (g : Game) (q : Query) (r : Rng) : List Nat × Rng :=
  match q with
  | .choose who why opts lo hi =>
    match payAnswer g q with
    | some l => (l, r)
    | none =>
    match why with
    | .concede => ([0], r)
    | .priority =>
      let e := g.env
      let good := opts.zipIdx.filterMap fun (c, i) => match c with
        | .action .pass | .action .concede => none
        | .action a@(.activate k) =>
          let mana := match (e.activatable who).find? (·.1.key == k) with
            | some (_, a) => a.isMana
            | none => true
          if !mana && affordable g who a then some i else none
        | .action a => if affordable g who a then some i else none
        | _ => none
      let (n, r) := r.next 4
      if good.isEmpty || n == 0 then ([0], r) else
      let (k, r) := r.next good.length
      ([good.getD k 0], r)
    | .attackers =>
      let step := fun (acc : List Nat × List ObjId × Rng) (x : Choice × Nat) =>
        let (l, used, r) := acc
        let (b, r) := r.next 2
        match x.1 with
        | .attack a _ => if b == 0 || used.contains a then (l, used, r) else (l ++ [x.2], a :: used, r)
        | _ => (l, used, r)
      let (l, _, r) := opts.zipIdx.foldl step ([], [], r)
      (l, r)
    | .blockers =>
      let step := fun (acc : List Nat × List ObjId × Rng) (x : Choice × Nat) =>
        let (l, used, r) := acc
        let (b, r) := r.next 3
        match x.1 with
        | .block a _ => if b != 0 || used.contains a then (l, used, r) else (l ++ [x.2], a :: used, r)
        | _ => (l, used, r)
      let (l, _, r) := opts.zipIdx.foldl step ([], [], r)
      (l, r)
    | _ =>
      let top := min hi opts.length
      let lo := min lo opts.length
      let (k, r) := r.next (top - lo + 1)
      let (l, r) := r.sample opts.length (lo + k)
      (l, r)
  | .number who (.valueOfX _) lo hi =>
    -- something affordable: no more than the mana sources left over
    let n := (sources g.env who (purposeNow g)).map (·.key.obj) |>.eraseDups |>.length
    let (k, r) := r.next (min (hi - lo) (n / 2 + 1) + 1)
    ([lo + k], r)
  | .number _ _ lo hi =>
    let (k, r) := r.next (min (hi - lo) 20 + 1)
    ([lo + k], r)
  | .shuffle n =>
    let (l, r) := r.sample n n
    (l, r)
  | .random n =>
    let (k, r) := r.next (n + 1)
    ([k], r)

end MTG
