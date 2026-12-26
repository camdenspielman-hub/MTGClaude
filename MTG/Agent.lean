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
    | .many n t => [List.replicate (e.nat n) t]
    | .chosenColor => ((e.g.obj e.c.source).chosenColor.map fun c => [ManaType.color c]).toList
  | .seq a b => match possibleMana e a with
    | [] => possibleMana e b
    | l => l
  | .ite c a b => if e.cond c then possibleMana e a else possibleMana e b
  | _ => []

def riderOf : Effect → ManaRider
  | .addMana _ r => r
  | .seq a b => match a with | .addMana _ r => r | _ => riderOf b
  | _ => {}

/-- Mana abilities `p` could use right now for this purpose. -/
def sources (e : Env) (p : PlayerId) (pu : Purpose) : List Source :=
  (e.activatable p true).flatMap fun (i, a) =>
    let ea := e.ofObj i.key.obj i.granter
    let effect := (a.body.modes.head?.map (·.effect)).getD .skip
    let price := a.cost.foldl (fun n c => match c with
      | .tap => n
      | .mana _ => n + 100
      | _ => n + 10) (if (e.chars i.key.obj).isCreature then 1 else 0)
    let ok := e.mayUse pu { type := .colorless, source := some i.key.obj, rider := riderOf effect }
    if price ≥ 100 || !ok then [] else
    (possibleMana ea effect).map fun mana => { key := i.key, mana, price }

/-- Find sources that, together with the pool, pay for the symbols.  Symbols that few sources can pay
come first; `budget` bounds the search. -/
def solve : Nat → List ManaSymbol → Nat → List ManaUnit → List Source → Option (List Source)
  | 0, _, _, _, _ => none
  | budget + 1, [], generic, pool, srcs =>
    if pool.length ≥ generic then some [] else
    match srcs with
    | [] => none
    | s :: rest =>
      (solve budget [] generic (pool ++ s.mana.map fun m => { type := m })
        (rest.filter (·.key.obj != s.key.obj))).map (s :: ·)
  | budget + 1, sym :: syms, generic, pool, srcs =>
    match pool.find? (·.pays false sym) with
    | some u => solve budget syms generic (pool.erase u) srcs
    | none =>
      let able := srcs.filter fun s => s.mana.any fun m => ({ type := m } : ManaUnit).pays false sym
      -- prefer the source that is useful for the fewest colors
      let breadth (s : Source) := (srcs.filter (·.key.obj == s.key.obj)).length
      let able := able.mergeSort fun a b => a.price * 100 + breadth a ≤ b.price * 100 + breadth b
      able.head?.bind fun s =>
        (solve budget (sym :: syms) generic (pool ++ s.mana.map fun m => { type := m })
          (srcs.filter (·.key.obj != s.key.obj))).map (s :: ·)

/-- A plan for paying a plain cost, or `none`. -/
def planMana (e : Env) (p : PlayerId) (cost : ManaCost) (pu : Purpose) : Option (List Source) :=
  let symbols := cost.filter fun | .generic _ => false | _ => true
  let srcs := (sources e p pu).mergeSort fun a b => a.price ≤ b.price
  let rare := symbols.mergeSort fun a b =>
    let n (s : ManaSymbol) := (srcs.filter fun x =>
      x.mana.any fun m => ({ type := m } : ManaUnit).pays false s).length
    n a ≤ n b
  solve 60 rare cost.genericPart ((e.g.player p).mana.filter (e.mayUse pu)) srcs

/-- What the mana being asked for will be spent on. -/
def purposeNow (g : Game) : Purpose :=
  match g.stack.head? with
  | some s => match (g.obj s).text with
    | some t => .activate t.ctx.source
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
      let (more, less) := e.costChanges p o
      (planMana e p (ManaCost.reduce (.generic more :: roughCost mana) less) (.cast o)).isSome
  | .activate k => match (e.activatable p).find? (·.1.key == k) with
    | none => false
    | some (_, a) =>
      let mana := a.cost.flatMap fun | .mana m => m | _ => []
      mana.isEmpty || (planMana e p (roughCost mana) (.activate k.obj)).isSome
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
  | .choose _ (.payWith _) _ _ _ => some [0]
  | _ => none

/-! ## A scripted agent for tests -/

/-- One line of a script: what a player does the next time it's possible. -/
inductive Say where
  /-- with priority: cast the card with this name (`way` picks among several methods) -/
  | cast (name : String) (way : Nat := 0)
  | play (name : String)
  /-- activate the `n`-th usable non-mana ability of the permanent with this name -/
  | use (name : String) (n : Nat := 0)
  | faceUp (name : String)
  /-- do nothing until this step (of any turn, or of this player's turn) -/
  | wait (s : Step) (mine : Bool := false)
  /-- let the stack resolve completely before going on -/
  | resolve
  /-- answer the next question by picking the options with these labels, in order -/
  | pick (names : List String)
  | num (n : Nat)
  | yes
  | no
  | attack (names : List String)
  | block (pairs : List (String × String))
  deriving Repr, Inhabited, BEq

structure Script where
  /-- one queue per player -/
  lines : List (List Say)
  seed : Nat := 1
  /-- questions that were answered by default although a script line was waiting -/
  log : List String := []
  deriving Inhabited

def nameOf (g : Game) (o : ObjId) : String :=
  let n := (g.env.chars o).name
  if n == "" then match (g.obj o).text with
    | some t => (g.env.chars t.ctx.source).name
    | none => "face-down"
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
    | .concede => "concede"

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
  | .choose who why opts _ _ =>
    let queue := (st.lines[who]?).getD []
    let pop (l : List Nat) (rest : List Say) :=
      (some l, { st with lines := st.lines.set who rest })
    match why with
    | .priority =>
      let find (p : Action → Bool) : Option Nat := opts.findIdx? fun
        | .action a => p a | _ => false
      let act (i : Option Nat) (rest : List Say) := match i with
        | some i => pop [i] rest
        | none => (some [0], st)
      match queue with
      | .cast n way :: rest => act (find fun | .cast o i => nameOf g o == n && i == way | _ => false) rest
      | .play n :: rest => act (find fun | .playLand o _ => nameOf g o == n | _ => false) rest
      | .faceUp n :: rest => act (find fun
          | .turnFaceUp o => (g.obj o).card.name == n | _ => false) rest
      | .use n k :: rest =>
        let e := g.env
        let idx := opts.zipIdx.filterMap fun (c, i) => match c with
          | .action (.activate key) =>
            let mana := match (e.activatable who).find? (·.1.key == key) with
              | some (_, a) => a.isMana
              | none => true
            if nameOf g key.obj == n && !mana then some i else none
          | _ => none
        act idx[k]? rest
      | .resolve :: rest => if g.stack.isEmpty then
          -- look at the next line right away
          (some [0], { st with lines := st.lines.set who rest }) else (some [0], st)
      | .wait s mine :: rest =>
        if g.step == s && (!mine || g.active == who) then
          (some [0], { st with lines := st.lines.set who rest }) else (some [0], st)
      | _ => (some [0], st)
    | .attackers => match queue with
      | .attack ns :: rest =>
        pop (pickAll (List.range opts.length) ns
          (opts.map fun | .attack a _ => nameOf g a | _ => "").toArray) rest
      | _ => (some [], st)
    | .blockers => match queue with
      | .block ps :: rest =>
        pop (pickAll (List.range opts.length) (ps.map fun (b, a) => s!"{b} blocks {a}")
          (opts.map (Choice.describe g)).toArray) rest
      | _ => (some [], st)
    | _ => match payAnswer g q with
      | some l => (some l, st)
      | none => match queue with
        | .pick ns :: rest => pop (pickAll (List.range opts.length) ns
            (opts.map (Choice.describe g)).toArray) rest
        | .yes :: rest => pop [1] rest
        | .no :: rest => pop [0] rest
        | _ => (none, st)
  | .number who _ _ _ => match (st.lines[who]?).getD [] with
    | .num n :: rest => (some [n], { st with lines := st.lines.set who rest })
    | _ => (none, st)
  | _ => (none, st)

def Script.agent : Prog.Agent Game Script := fun g q st =>
  let (l, st) := Script.core g q st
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

/-- Plays random legal moves, but taps mana sensibly, prefers doing things to passing, and doesn't
concede. -/
def randomCore (g : Game) (q : Query) (r : Rng) : List Nat × Rng :=
  match q with
  | .choose who why opts lo hi =>
    match payAnswer g q with
    | some l => (l, r)
    | none =>
    match why with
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

def randomAgent : Prog.Agent Game Rng := fun g q r =>
  let (l, r) := randomCore g q r
  (q.answer l, r)

end MTG
