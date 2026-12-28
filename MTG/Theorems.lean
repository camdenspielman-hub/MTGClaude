import MTG.Sight

/-!
# Theorems

Facts about the rules that hold in every position, for every card and every decision.  They are proved
about the same definitions that the engine runs, not about a simplified model.
-/

namespace MTG

open Prog

/-! ## Decisions -/

section Decisions

/-- `x` is a possible outcome of running `m` in position `g`. -/
def M.Outcome {α} (m : M α) (g : Game) (x : Except Stop (α × Game)) : Prop :=
  Reaches (m g).run x

/-- The game never gets stuck: from every position, each small step can be completed with legal
answers, whatever the position. -/
theorem Game.tick_total (g : Game) : ∃ r, Reaches g.tick r := exists_reaches _

theorem Session.tick_total (s : Session) : ∃ r, Reaches s.tick r := exists_reaches _

/-- Without subgames a session is just its game: if no subgame has been asked for and none is going on, a
step of the session is a step of the game. -/
@[cr "730.1a"]
theorem Session.tick_plain (g : Game) (h : ∀ c e, g.request ≠ some (.subgame c e)) :
    Session.tick { game := g } = Prog.bind g.tick fun
      | .ok g' => .pure (.ok { game := g' })
      | .error e => .pure (.error e) := by
  unfold Session.tick
  split
  · simp_all
  · rename_i h'; exact absurd h' (h _ _)
  · rfl

private theorem foldl_keeps {α β} {P : β → Prop} {f : β → α → β} (h : ∀ b a, P b → P (f b a)) :
    ∀ (l : List α) (b : β), P b → P (l.foldl f b)
  | [], _, hb => hb
  | a :: l, b, hb => foldl_keeps h l (f b a) (h b a hb)

/-- Still undecided, with `p` to take the first turn. -/
private def Fresh (p : PlayerId) (g : Game) : Prop := g.outcome = none ∧ g.first = some p

private theorem Fresh.newObj {p : PlayerId} {g : Game} (h : Fresh p g) (mk : ObjId → Obj) :
    Fresh p (g.newObj mk).1 := by
  unfold Game.newObj Game.insertInZone Game.modifyPlayer
  dsimp only
  split <;> exact h

private theorem Fresh.addOutside {p : PlayerId} {g : Game} (h : Fresh p g) (q : PlayerId) (card : Card) :
    Fresh p (g.addOutside q card) := by
  unfold Game.addOutside Game.modifyPlayer
  exact h.newObj _

/-- A game that has just been restarted hasn't been won, lost or drawn by anyone, and the player who
restarted it takes the first turn. -/
@[cr "728.1" "728.1a"]
theorem Game.restarted_fresh (g : Game) (os : List ObjId) (c : Ctx) (e : Effect) :
    (g.restarted os c e).outcome = none ∧ (g.restarted os c e).first = some c.you := by
  unfold Game.restarted
  dsimp only
  refine foldl_keeps (P := fun x : Game × List ObjId => Fresh c.you x.1) ?_ _ _ ?_
  · intro b o h
    dsimp only
    exact h.newObj _
  · refine foldl_keeps (P := Fresh c.you) ?_ _ _ ⟨rfl, rfl⟩
    intro b x h
    exact foldl_keeps (P := Fresh c.you) (fun b o h => h.addOutside _ _) _ _ h

/-- Every question has a legal answer (compare 608.2d: a player can't be asked for the impossible). -/
@[cr "608.2d"]
theorem Query.has_answer (q : Query) : Nonempty q.Answer := ⟨q.default⟩

/-- 734.1: if a player tries something illegal, the game returns to exactly the position before. -/
@[cr "734.1"]
theorem M.attempt_rewinds {α} (m : M α) (g g' : Game) (why : String)
    (h : (M.attempt m).Outcome g (.ok (.error why, g'))) : g' = g := by
  obtain ⟨r, _, h⟩ := reaches_bind.1 h
  match r, h with
  | .ok (_, _), h => cases h
  | .error (.illegal _), h => cases h; rfl
  | .error .tooDeep, h => cases h; rfl

/-- An attempt never stops the game. -/
theorem M.attempt_never_stops {α} (m : M α) (g : Game) (s : Stop) :
    ¬ (M.attempt m).Outcome g (.error s) := by
  intro h
  obtain ⟨r, _, h⟩ := reaches_bind.1 h
  match r, h with
  | .ok (_, _), h => cases h
  | .error (.illegal _), h => cases h
  | .error .tooDeep, h => cases h

/-- If an attempt succeeds, it did what the attempted action does. -/
theorem M.attempt_succeeds {α} (m : M α) (g g' : Game) (a : α)
    (h : (M.attempt m).Outcome g (.ok (.ok a, g'))) : m.Outcome g (.ok (a, g')) := by
  obtain ⟨r, hr, h⟩ := reaches_bind.1 h
  match r, hr, h with
  | .ok (_, _), hr, h => cases h; exact hr
  | .error (.illegal _), _, h => cases h
  | .error .tooDeep, _, h => cases h

/-- Whatever the agent does, playing only ever visits positions the rules allow. -/
theorem Game.play_reachable {τ : Type} (agent : Agent Game τ) (n : Nat) (g g' : Game) (t : τ)
    (h : (g.play agent n t).1 = .ok g') : g.Reachable g' := by
  suffices H : ∀ n g₁ t, g.Reachable g₁ → (Game.play agent n g₁ t).1 = .ok g' → g.Reachable g' from
    H n g t .refl h
  intro n
  induction n with
  | zero => intro g₁ t hr h; cases h; exact hr
  | succ n ih =>
    intro g₁ t hr h
    unfold Game.play at h
    split at h
    · cases h; exact hr
    · split at h
      · rename_i g₂ t' heq
        refine ih _ _ (.tick hr ?_) h
        have := run_reaches agent g₁.tick t
        rw [heq] at this
        exact this
      · cases h

end Decisions

/-! ## The end of the game -/

section TheEnd

theorem advance_finished (g : Game) (h : g.outcome.isSome = true) :
    (advance g).run = Prog.pure (.ok ((), { g with stage := .over })) := by
  unfold advance
  change ExceptT.run ((ite (g.outcome.isSome = true) (set { g with stage := .over }) _ : M Unit) g) = _
  rw [if_pos h]; rfl

/-- Once somebody has won, or the game is drawn, every later position is the same one, marked as
over. -/
theorem Game.outcome_final (g g' : Game) (h : g.outcome.isSome = true) (hn : g.Next g') :
    g' = { g with stage := .over } := by
  unfold Game.Next Game.tick at hn
  rw [advance_finished g h] at hn
  cases hn; rfl

/-- 104.1: the outcome of a game never changes. -/
@[cr "104.1"]
theorem Game.outcome_never_changes (g g' : Game) (h : g.outcome.isSome = true) (hr : g.Reachable g') :
    g'.outcome = g.outcome := by
  induction hr with
  | refl => rfl
  | tick _ hn ih =>
    rename_i g₁ g₂ _
    have := Game.outcome_final g₁ g₂ (by rw [ih]; exact h) hn
    rw [this]; exact ih

end TheEnd

/-! ## Turns and players -/

section Turns

theorem Game.mem_livingPlayers (g : Game) (p : PlayerId) :
    p ∈ g.livingPlayers ↔ p < g.numPlayers ∧ (g.player p).lost = false := by
  simp [Game.livingPlayers]

private theorem rotate_injective {n p a b : Nat} (ha : a < n) (hb : b < n)
    (h : (p + a) % n = (p + b) % n) : a = b := by
  have h1 := Nat.div_add_mod (p + a) n
  have h2 := Nat.div_add_mod (p + b) n
  rcases Nat.lt_trichotomy ((p + a) / n) ((p + b) / n) with hd | hd | hd
  · have := Nat.mul_le_mul_left n hd
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at this
    omega
  · rw [hd] at h1; omega
  · have := Nat.mul_le_mul_left n hd
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at this
    omega

private theorem rotate_surjective {n p q : Nat} (hq : q < n) : ∃ i, i < n ∧ (p + i) % n = q := by
  have hn : 0 < n := by omega
  have hp : p % n < n := Nat.mod_lt _ hn
  refine ⟨(q + (n - p % n)) % n, Nat.mod_lt _ hn, ?_⟩
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have : p + (q + (n - p % n)) = q + n * (p / n + 1) := by
    have := Nat.div_add_mod p n
    rw [Nat.mul_add]; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

/-- 101.4: APNAP order contains exactly the players who are still in the game. -/
@[cr "101.4"]
theorem Game.mem_turnOrderFrom (g : Game) (p q : PlayerId) :
    q ∈ g.turnOrderFrom p ↔ q < g.numPlayers ∧ (g.player q).lost = false := by
  simp only [Game.turnOrderFrom, List.mem_filter, List.mem_map, List.mem_range, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    exact ⟨Nat.mod_lt _ (Nat.zero_lt_of_lt hi), h⟩
  · rintro ⟨hq, h⟩
    exact ⟨rotate_surjective hq, h⟩

/-- 101.4: APNAP order starts with the active player. -/
@[cr "101.4"]
theorem Game.apnap_starts_with_active (g : Game) (h : g.active < g.numPlayers)
    (hl : (g.player g.active).lost = false) : g.apnap.head? = some g.active := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
  simp only [Game.apnap, Game.turnOrderFrom]
  rw [hn] at h ⊢
  rw [Nat.succ_eq_add_one, List.range_succ_eq_map, List.map_cons, Nat.add_zero, Nat.mod_eq_of_lt h,
    List.filter_cons_of_pos (by simp [hl])]
  rfl

/-- Nobody comes up twice in APNAP order. -/
theorem Game.turnOrder_nodup (g : Game) (p : PlayerId) : (g.turnOrderFrom p).Nodup := by
  refine List.Nodup.sublist List.filter_sublist ?_
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine (List.pairwise_lt_range (n := g.numPlayers)).imp_of_mem ?_
  intro a b ha hb hab h
  exact Nat.ne_of_lt hab (rotate_injective (List.mem_range.1 ha) (List.mem_range.1 hb) h)

/-- 500.1: the steps of a turn after the untap step, in order. -/
@[cr "500.1"]
theorem turnSteps_eq : turnSteps = [.upkeep, .draw, .main1, .beginCombat, .declareAttackers,
    .declareBlockers, .combatDamage, .endCombat, .main2, .endStep, .cleanup] := rfl

/-- Finding out whose turn is next doesn't change the number of turns there have been. -/
theorem Game.whoIsNext_turn (g : Game) (n : Nat) : (g.whoIsNext n).1.turn = g.turn := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    simp only [Game.whoIsNext]
    split <;> split <;> simp_all [Game.modifyPlayer]

/-- Each new turn starts with the untap step. -/
theorem nextTurn_starts (g : Game) : (nextTurn g).step = .untap ∧ (nextTurn g).turn = g.turn + 1 ∧
    (nextTurn g).upcoming = turnSteps := by
  refine ⟨rfl, ?_, rfl⟩
  show ((g.whoIsNext 100).1.modifyPlayer _ _).turn + 1 = g.turn + 1
  simp [Game.modifyPlayer, Game.whoIsNext_turn]

/-- 500.7: the most recently created extra turn is taken first. -/
@[cr "500.7"]
theorem nextTurn_extra (g : Game) (p : PlayerId) (ps : List PlayerId)
    (h : g.extraTurns = p :: ps) (hl : (g.player p).lost = false)
    (hs : (g.player p).skipTurns = 0) : (nextTurn g).active = p := by
  simp only [Game.player] at hl hs
  simp [nextTurn, Game.whoIsNext, h, hl, hs, Game.player]

/-- 102.1: without extra turns, the turn passes to the next player who is still in the game. -/
@[cr "102.1"]
theorem nextTurn_passes (g : Game) (h : g.extraTurns = [])
    (hs : (g.player (g.nextPlayer g.regularTurn)).skipTurns = 0) :
    (nextTurn g).active = g.nextPlayer g.regularTurn := by
  simp only [Game.player] at hs
  simp [nextTurn, Game.whoIsNext, h, hs, Game.player]

/-- 614.10: a player who is to skip a turn doesn't get an extra turn either; one skip is used up. -/
@[cr "614.10"]
theorem Game.whoIsNext_skips (g : Game) (p : PlayerId) (ps : List PlayerId) (n : Nat)
    (h : g.extraTurns = p :: ps) (hl : (g.player p).lost = false)
    (hs : 0 < (g.player p).skipTurns) :
    g.whoIsNext (n + 1) =
      (({ g with extraTurns := (ps.filter fun q => !(g.player q).lost) } : Game).modifyPlayer p
        fun q => { q with skipTurns := q.skipTurns - 1 }).whoIsNext n := by
  simp only [Game.player] at hl hs
  simp [Game.whoIsNext, h, hl, hs, Game.player]

/-- The next player is somebody who is still in the game. -/
theorem Game.nextPlayer_alive (g : Game) (p q : PlayerId) (hq : q ∈ g.livingPlayers) :
    g.nextPlayer p ∈ g.livingPlayers := by
  have hq' := (g.mem_turnOrderFrom (p + 1) q).2 ((g.mem_livingPlayers q).1 hq)
  unfold Game.nextPlayer
  cases h : g.turnOrderFrom (p + 1) with
  | nil => rw [h] at hq'; cases hq'
  | cons a l =>
    have ha : a ∈ g.turnOrderFrom (p + 1) := by rw [h]; exact List.mem_cons_self
    exact (g.mem_livingPlayers _).2 ((g.mem_turnOrderFrom _ _).1 ha)

/-- In a two-player game, turns alternate. -/
theorem Game.two_players_alternate (g : Game) (h : g.numPlayers = 2)
    (h0 : (g.player 0).lost = false) (h1 : (g.player 1).lost = false) :
    g.nextPlayer 0 = 1 ∧ g.nextPlayer 1 = 0 := by
  simp [Game.nextPlayer, Game.turnOrderFrom, h, h0, h1, List.range_succ_eq_map]

end Turns

/-! ## Objects -/

section Objects

@[simp] theorem Game.insertInZone_objs (g : Game) (o p z b) : (g.insertInZone o p z b).objs = g.objs := by
  cases z <;> rfl

@[simp] theorem Game.removeFromZone_objs (g : Game) (o p z) : (g.removeFromZone o p z).objs = g.objs := by
  cases z <;> rfl

/-- A new object gets a number that no object, present or past, has had. -/
theorem Game.newObj_fresh (g : Game) (mk b) : (g.newObj mk b).2 = g.objs.size := rfl

theorem Game.newObj_size (g : Game) (mk b) : (g.newObj mk b).1.objs.size = g.objs.size + 1 := by
  simp [Game.newObj]

/-- Creating an object doesn't touch any other. -/
theorem Game.newObj_old (g : Game) (mk b) (o : ObjId) (h : o < g.objs.size) :
    (g.newObj mk b).1.obj o = g.obj o := by
  simp [Game.newObj, Game.obj, Array.getElem?_push, Nat.ne_of_lt h]

/-- Handing cards over to the permanent that a spell became changes nothing but who exiled them. -/
theorem Game.relink_obj (g : Game) (os : List ObjId) (a b o : ObjId) :
    ∃ e, (g.relink os a b).obj o = { g.obj o with exiledBy := e } := by
  induction os generalizing g with
  | nil => exact ⟨_, rfl⟩
  | cons x os ih =>
    obtain ⟨e, he⟩ := ih (g.modifyObj x fun y => if y.exiledBy == some a then { y with exiledBy := some b } else y)
    refine ⟨e, ?_⟩
    rw [Game.relink, List.foldl_cons, ← Game.relink, he]
    simp only [Game.modifyObj, Game.obj, Array.getElem?_modify]
    split
    · cases g.objs[o]? with
      | none => rfl
      | some y => simp only [Option.map_some, Option.getD_some]; cases y.exiledBy == some a <;> rfl
    · rfl

theorem Game.relink_fields (g : Game) (os : List ObjId) (a b o : ObjId) :
    let x := (g.relink os a b).obj o
    let y := g.obj o
    x.damage = y.damage ∧ x.tapped = y.tapped ∧ x.counters = y.counters ∧ x.attachedTo = y.attachedTo
      ∧ x.zone = y.zone ∧ x.card = y.card ∧ x.owner = y.owner ∧ x.movedTo = y.movedTo := by
  obtain ⟨e, he⟩ := g.relink_obj os a b o
  simp [he]

theorem Game.relink_size (g : Game) (os : List ObjId) (a b : ObjId) :
    (g.relink os a b).objs.size = g.objs.size := by
  induction os generalizing g with
  | nil => rfl
  | cons x os ih => rw [Game.relink, List.foldl_cons, ← Game.relink, ih]; simp [Game.modifyObj]

/-- 400.7: an object that changes zones becomes a new object, with a number never used before. -/
@[cr "400.7"]
theorem Game.move_new_object (g : Game) (v : View) (m : Move) (h : m.obj < g.objs.size) :
    (g.move v m).2 = g.objs.size ∧ (g.move v m).2 ≠ m.obj := by
  have : (g.move v m).2 = g.objs.size := by
    simp only [Game.move, Game.newPlace, Game.newObj, Game.removeFromZone_objs]
  exact ⟨this, this ▸ Nat.ne_of_gt h⟩

/-- Moving never destroys the record of an object: the number of objects only grows. -/
theorem Game.move_size (g : Game) (v : View) (m : Move) :
    (g.move v m).1.objs.size = g.objs.size + 1 := by
  cases h₁ : m.exiledBy <;> cases h₂ : m.attacking <;>
    simp [Game.move, Game.relink_size, Game.newPlace, h₁, h₂, Game.newObj, Game.modifyObj, Game.modifyPlayer, apply_ite Game.objs]

theorem Game.newPlace_no_memory (g : Game) (v : View) (m : Move) (h : m.obj < g.objs.size)
    (hx : m.exiledBy.all (· < g.objs.size)) :
    let new := (g.newPlace v m).1.obj (g.newPlace v m).2
    new.damage = 0 ∧ new.tapped = m.tapped ∧ new.counters = m.counters ∧ new.attachedTo = m.attachTo
      ∧ new.zone = m.dest ∧ new.card = (g.obj m.obj).card ∧ new.owner = (g.obj m.obj).owner
      ∧ new.movedTo = none := by
  have hne : m.obj ≠ g.objs.size := Nat.ne_of_lt h
  cases h₁ : m.exiledBy with
  | none =>
    cases h₂ : m.attacking <;>
    simp [Game.newPlace, h₁, h₂, Game.newObj, Game.modifyObj, Game.modifyPlayer, apply_ite Game.objs,
      Game.obj, Array.getElem_modify, Array.getElem_push, hne]
  | some x =>
    have hx' : x ≠ g.objs.size := by
      rw [h₁] at hx; simp at hx; exact Nat.ne_of_lt hx
    cases h₂ : m.attacking <;>
    simp [Game.newPlace, h₁, h₂, Game.newObj, Game.modifyObj, Game.modifyPlayer, apply_ite Game.objs,
      Game.obj, Array.getElem_modify, Array.getElem_push, hne, hx']

/-- 400.7: the new object has no memory of the old one.  It enters its zone undamaged, untapped and
without counters or attachments, except for what the effect that moved it says. -/
@[cr "400.7"]
theorem Game.move_no_memory (g : Game) (v : View) (m : Move) (h : m.obj < g.objs.size)
    (hx : m.exiledBy.all (· < g.objs.size)) :
    let new := (g.move v m).1.obj (g.move v m).2
    new.damage = 0 ∧ new.tapped = m.tapped ∧ new.counters = m.counters ∧ new.attachedTo = m.attachTo
      ∧ new.zone = m.dest ∧ new.card = (g.obj m.obj).card ∧ new.owner = (g.obj m.obj).owner
      ∧ new.movedTo = none := by
  simpa [Game.move, Game.relink_fields] using g.newPlace_no_memory v m h hx

theorem Game.newPlace_leaves_trace (g : Game) (v : View) (m : Move) (h : m.obj < g.objs.size) :
    ((g.newPlace v m).1.obj m.obj).movedTo = some (g.newPlace v m).2 := by
  cases h₁ : m.exiledBy with
  | none =>
    cases h₂ : m.attacking <;>
    simp [Game.newPlace, h₁, h₂, Game.newObj, Game.modifyObj, Game.modifyPlayer, apply_ite Game.objs,
      Game.obj, Array.getElem?_modify, Array.getElem?_push, Nat.ne_of_lt h, h]
  | some x =>
    by_cases hx : x = m.obj <;>
    cases h₂ : m.attacking <;>
    simp [Game.newPlace, h₁, h₂, Game.newObj, Game.modifyObj, Game.modifyPlayer, apply_ite Game.objs,
      Game.obj, Array.getElem?_modify, Array.getElem?_push, Nat.ne_of_lt h, h, hx]

/-- 400.7, 603.10: the old object remembers where it went and what it last looked like. -/
@[cr "400.7" "603.10"]
theorem Game.move_leaves_trace (g : Game) (v : View) (m : Move) (h : m.obj < g.objs.size) :
    ((g.move v m).1.obj m.obj).movedTo = some (g.move v m).2 := by
  simpa [Game.move, Game.relink_fields] using g.newPlace_leaves_trace v m h

end Objects

/-! ## State-based actions -/

section StateBased

/-- 704.5a: a player with 0 or less life loses the game, unless an effect says that they don't, or that they
can't lose (101.2). -/
@[cr "704.5a" "101.2"]
theorem zero_life_loses (e : Env) (p : PlayerId) (h : p < e.g.numPlayers)
    (alive : (e.g.player p).lost = false) (hl : (e.g.player p).life ≤ 0)
    (can : e.playerHas p .cantLose = false) (mortal : e.playerHas p .survivesNoLife = false) :
    p ∈ e.sbaLosers := by
  simp only [Env.sbaLosers, List.mem_filter, Game.mem_livingPlayers]
  exact ⟨⟨h, alive⟩, by simp [hl, can, mortal]⟩

/-- 704.5c: so does a player with ten or more poison counters. -/
@[cr "704.5c"]
theorem ten_poison_loses (e : Env) (p : PlayerId) (h : p < e.g.numPlayers)
    (alive : (e.g.player p).lost = false) (hl : getCount (e.g.player p).counters .poison ≥ 10)
    (can : e.playerHas p .cantLose = false) : p ∈ e.sbaLosers := by
  simp only [Env.sbaLosers, List.mem_filter, Game.mem_livingPlayers]
  exact ⟨⟨h, alive⟩, by simp [hl, can]⟩

/-- 101.2: "can't" beats "can".  A player who can't lose the game doesn't, whatever their life total. -/
@[cr "101.2"]
theorem cant_lose (e : Env) (p : PlayerId) (h : e.playerHas p .cantLose = true) :
    p ∉ e.sbaLosers := by
  simp [Env.sbaLosers, h]

/-- Outside Commander, a player with positive life, fewer than ten poison counters and no failed draw
doesn't lose to state-based actions. -/
theorem healthy_player_stays (e : Env) (p : PlayerId) (hl : 0 < (e.g.player p).life)
    (hd : (e.g.player p).drewFromEmpty = false)
    (hp : getCount (e.g.player p).counters .poison < 10) (hc : e.g.format.commander = false) :
    p ∉ e.sbaLosers := by
  simp only [Env.sbaLosers, List.mem_filter, not_and, Bool.not_eq_true]
  intro _
  simp [hd, hc, Int.not_le.2 hl, Nat.not_le.2 hp]

end StateBased

/-! ## Counters -/

section Counters

variable {α : Type} [BEq α] [LawfulBEq α]

theorem lookup_map_set (l : List (α × Nat)) (k : α) (n : Nat) (h : l.any (·.1 == k)) :
    (l.map fun e => if e.1 == k then (e.1, n) else e).lookup k = some n := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a.1 = k
    · subst ha; simp
    · have ha' : (a.1 == k) = false := by simp [ha]
      have hk : (k == a.1) = false := by simp [Ne.symm ha]
      simp only [List.any_cons, ha', Bool.false_or] at h
      simp only [List.map_cons, ha', Bool.false_eq_true, ↓reduceIte]
      rw [show a = (a.1, a.2) from rfl, List.lookup_cons, hk]
      exact ih h

theorem lookup_none_of_not_any (l : List (α × Nat)) (k : α) (h : l.any (·.1 == k) = false) :
    l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    have : (k == a.1) = false := by
      have := h.1; simp only [beq_eq_false_iff_ne, ne_eq] at this ⊢; exact Ne.symm this
    rw [show a = (a.1, a.2) from rfl, List.lookup_cons, this]
    exact ih h.2

/-- Setting a counter to a positive number and reading it back gives that number. -/
theorem getCount_setCount (l : List (α × Nat)) (k : α) (n : Nat) (hn : n ≠ 0) :
    getCount (setCount l k n) k = n := by
  unfold getCount setCount
  split
  · rename_i h
    have key := lookup_map_set l k n h
    generalize (l.map fun e => if e.1 == k then (e.1, n) else e) = m at key
    induction m with
    | nil => simp at key
    | cons a m ih =>
      rw [show a = (a.1, a.2) from rfl, List.lookup_cons] at key
      by_cases hk : (k == a.1) = true
      · simp only [hk] at key
        cases key
        rw [List.filter_cons_of_pos (by simpa using hn)]
        rw [show a = (a.1, a.2) from rfl, List.lookup_cons]
        simp [hk]
      · simp only [Bool.not_eq_true] at hk
        simp only [hk] at key
        rw [List.filter_cons]
        split
        · rw [show a = (a.1, a.2) from rfl, List.lookup_cons]; simp only [hk]; exact ih key
        · exact ih key
  · rename_i h
    simp only [hn, beq_iff_eq, ↓reduceIte]
    have h' : l.any (·.1 == k) = false := by
      rwa [Bool.not_eq_true] at h
    rw [List.lookup_append, lookup_none_of_not_any l k h']
    simp

/-- 122.1: putting `n` more counters of a kind on something adds exactly `n`. -/
@[cr "122.1"]
theorem getCount_addCount (l : List (α × Nat)) (k : α) (n : Nat) (hn : n ≠ 0) :
    getCount (addCount l k n) k = getCount l k + n :=
  getCount_setCount l k _ (by omega)

end Counters

/-! ## Mana -/

section Mana

/-- 118.3: a cost can be paid only with at least as much mana as it has symbols. -/
@[cr "118.3"]
theorem canPay_needs_enough (any : Bool) (syms : List ManaSymbol) (pool : List ManaUnit) (n : Nat)
    (h : canPay any syms pool n) :
    (syms.filter fun | .generic _ => false | _ => true).length + n ≤ pool.length := by
  induction syms generalizing pool with
  | nil => simpa [canPay] using h
  | cons s ss ih =>
    cases s with
    | generic k => simpa [canPay] using ih pool (by simpa [canPay] using h)
    | _ =>
      simp only [canPay, List.any_eq_true, List.mem_range] at h
      obtain ⟨i, hi, h⟩ := h
      rw [List.getElem?_eq_getElem hi] at h
      simp only [Bool.and_eq_true] at h
      have := ih _ h.2
      rw [List.length_eraseIdx_of_lt hi] at this
      simp only [List.filter_cons, ↓reduceIte, List.length_cons]
      omega

/-- 106.6 and 609.4b: colored mana costs need mana of that color, unless an effect says otherwise. -/
@[cr "106.6" "609.4b"]
theorem colored_needs_color (u : ManaUnit) (c : Color) (h : u.pays false (.colored c)) :
    u.type = .color c := by
  simpa [ManaUnit.pays] using h

/-- 118.7c: reducing a cost never removes a colored requirement. -/
@[cr "118.7c"]
theorem reduce_keeps_colors (m : ManaCost) (n : Nat) (c : Color) (h : ManaSymbol.colored c ∈ m) :
    ManaSymbol.colored c ∈ m.reduce n := by
  simp only [ManaCost.reduce]
  split
  · exact List.mem_filter.2 ⟨h, rfl⟩
  · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨h, rfl⟩)

end Mana

/-! ## Combat -/

section Combat

/-- 508.1a: tapped creatures can't attack. -/
@[cr "508.1a"]
theorem tapped_cant_attack (e : Env) (p : PlayerId) (o : ObjId) (h : (e.g.obj o).tapped = true) :
    e.canAttack p o = false := by
  simp [Env.canAttack, h]

/-- 702.3b: creatures with defender can't attack, unless an effect lets them. -/
@[cr "702.3b"]
theorem defender_cant_attack (e : Env) (p : PlayerId) (o : ObjId)
    (h : (e.chars o).hasKeyword .defender = true)
    (still : (e.chars o).quality .attacksDespiteDefender = false) : e.canAttack p o = false := by
  simp [Env.canAttack, h, still]

/-- 302.6: a creature that just came under your control can't attack without haste. -/
@[cr "302.6"]
theorem summoning_sickness (e : Env) (p : PlayerId) (o : ObjId) (h : (e.g.obj o).sick = true)
    (hh : (e.chars o).hasKeyword .haste = false) : e.canAttack p o = false := by
  simp [Env.canAttack, h, hh]

/-- 702.9b: a creature with flying can be blocked only by creatures with flying or reach. -/
@[cr "702.9b"]
theorem flying_evasion (e : Env) (b a : ObjId) (hf : (e.chars a).hasKeyword .flying = true)
    (h : e.canBlock b a = true) :
    (e.chars b).hasKeyword .flying = true ∨ (e.chars b).hasKeyword .reach = true := by
  simp only [Env.canBlock, hf, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at h
  exact h.1.1.1.1.1.1.1.1

/-- 702.28b: shadow works both ways. -/
@[cr "702.28b"]
theorem shadow_evasion (e : Env) (b a : ObjId) (h : e.canBlock b a = true) :
    (e.chars a).hasKeyword .shadow = (e.chars b).hasKeyword .shadow := by
  simp only [Env.canBlock, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.2

/-- 702.16f: a creature with protection can't be blocked by creatures with the stated quality. -/
@[cr "702.16f"]
theorem protection_evasion (e : Env) (b a : ObjId) (hp : e.protectedFrom (.object a) b = true) :
    e.canBlock b a = false := by
  simp [Env.canBlock, hp]

/-- 702.2c: with deathtouch, 1 damage is always lethal. -/
@[cr "702.2c"]
theorem deathtouch_lethal (e : Env) (o : ObjId) (h : (e.chars o).isCreature = true) :
    e.lethal o true ≤ 1 := by
  simp only [Env.lethal, h, ↓reduceIte]
  exact Nat.min_le_right _ _

/-- 120.8: a source that would deal 0 damage does not deal damage at all. -/
@[cr "120.8"]
theorem zero_damage_is_nothing (ds : List Damage) (h : ∀ d ∈ ds, d.n = 0) :
    dealDamage ds = dealDamage [] := by
  unfold dealDamage
  congr 1
  funext g
  have (q : Damage → Bool) : ds.filter (fun d => decide (d.n > 0) && q d) = [] := by
    rw [List.filter_eq_nil_iff]
    intro d hd
    simp [h d hd]
  simp only [this, List.filter_nil]

/-- 120.6: damage already marked counts toward lethal damage. -/
@[cr "120.6"]
theorem lethal_counts_marked (e : Env) (o : ObjId) (h : (e.chars o).isCreature = true)
    (t : Int) (ht : (e.chars o).toughness = some t) :
    (e.lethal o false : Int) = max 0 (t - (e.g.obj o).damage) := by
  simp only [Env.lethal, h, ↓reduceIte, ht, Option.getD_some, Bool.false_eq_true]
  omega

end Combat

/-! ## Targets -/

section Targets

/-- 702.18a: a permanent with shroud can't be the target of anything, not even its controller's own
spells. -/
@[cr "702.18a"]
theorem shroud_no_target (e : Env) (src about : ObjId) (spec : TargetSpec) (o : ObjId)
    (hz : (e.g.obj o).zone = .battlefield) (h : (e.chars o).hasKeyword .shroud = true) :
    e.canTarget src about spec (.object o) = false := by
  unfold Env.canTarget
  cases spec.filter <;> simp [hz, h]

/-- 702.16b: a permanent with protection can't be the target of sources with the stated quality. -/
@[cr "702.16b"]
theorem protection_no_target (e : Env) (src about : ObjId) (spec : TargetSpec) (o : ObjId)
    (hz : (e.g.obj o).zone = .battlefield) (h : e.protectedFrom (.object o) about = true) :
    e.canTarget src about spec (.object o) = false := by
  unfold Env.canTarget
  cases spec.filter <;> simp [hz, h]

/-- 115.5: a spell or ability on the stack can't target itself. -/
@[cr "115.5"]
theorem no_self_target (e : Env) (src about : ObjId) (spec : TargetSpec) :
    e.canTarget src about spec (.object src) = false := by
  unfold Env.canTarget
  cases spec.filter <;> simp

/-- 800.4 and 115.1: a player who has left the game can't be a target. -/
@[cr "800.4" "115.1"]
theorem lost_player_no_target (e : Env) (src about : ObjId) (spec : TargetSpec) (p : PlayerId)
    (h : (e.g.player p).lost = true) : e.canTarget src about spec (.player p) = false := by
  unfold Env.canTarget
  cases spec.players <;> simp [h]

/-- Every target the engine offers is legal. -/
theorem offered_targets_legal (e : Env) (src about : ObjId) (spec : TargetSpec) (t : Target)
    (h : t ∈ e.legalTargets src about spec) : e.canTarget src about spec t = true :=
  (List.mem_filter.1 h).2

end Targets

/-! ## Hidden information -/

section Sight

/-- What a player sees of an object doesn't depend on the card, if they can't see which card it is. -/
theorem Obj.asSeenBy_card (eyes : List PlayerId) (ob : Obj) (c : Card) (h : ob.hiddenFrom eyes) :
    ({ ob with card := c } : Obj).asSeenBy eyes = ob.asSeenBy eyes := by
  have h' : ({ ob with card := c } : Obj).hiddenFrom eyes = true := h
  unfold Obj.asSeenBy
  rw [h, h']
  simp only [Bool.not_true, Bool.false_eq_true, if_false]

private theorem hides_card (g : Game) (eyes : List PlayerId) (o x : ObjId) (c : Card) :
    (g.modifyObj o fun ob => { ob with card := c }).hides eyes x = g.hides eyes x := by
  simp only [Game.hides, Game.obj, Game.modifyObj, Array.getElem?_modify]
  split
  · cases g.objs[x]? <;> rfl
  · rfl

private theorem disguise_congr {g g' : Game} {eyes : List PlayerId} (h : ∀ x, g'.hides eyes x = g.hides eyes x) :
    ∀ (os : List ObjId) (n : Nat), g'.disguise eyes n os = g.disguise eyes n os
  | [], _ => rfl
  | o :: os, n => by simp only [Game.disguise, h, disguise_congr h os]

private theorem disguiseHand_congr {g g' : Game} {eyes : List PlayerId} (h : ∀ x, g'.hides eyes x = g.hides eyes x)
    (n : Nat) (os : List ObjId) : g'.disguiseHand eyes n os = g.disguiseHand eyes n os := by
  simp only [Game.disguiseHand, h]

/-- 400.2: the position that a player sees is the same whatever card lies behind an object they can't see. -/
@[cr "400.2" "401.2" "402.3" "708.5"]
theorem Game.asSeenBy_card (g : Game) (p : PlayerId) (o : ObjId) (c : Card) (h : g.hides (g.eyes p) o) :
    (g.modifyObj o fun ob => { ob with card := c }).asSeenBy p = g.asSeenBy p := by
  let g' := g.modifyObj o fun ob => { ob with card := c }
  have hh : ∀ x, g'.hides (g.eyes p) x = g.hides (g.eyes p) x := fun x => hides_card g _ o x c
  have hb : ∀ i, g'.backs i = g.backs i := fun i => by simp [g', Game.backs, Game.modifyObj]
  have ho : g'.objs.map (·.asSeenBy (g.eyes p)) = g.objs.map (·.asSeenBy (g.eyes p)) := by
    apply Array.ext
    · simp [g', Game.modifyObj]
    · intro i h₁ h₂
      simp only [g', Game.modifyObj, Array.getElem_map, Array.getElem_modify]
      split
      · next e =>
        subst e
        apply Obj.asSeenBy_card
        have hi : o < g.objs.size := by simpa using h₂
        simpa [Game.hides, Game.obj, hi] using h
      · rfl
  show g'.asSeenBy p = g.asSeenBy p
  have he : g'.eyes p = g.eyes p := rfl
  have hp : g'.players = g.players := rfl
  have h₁ : g'.cardBacks = g.cardBacks := by funext q; simp only [Game.cardBacks, hb]
  have h₂ : g'.cardsSeenBy (g.eyes p) = g.cardsSeenBy (g.eyes p) := by
    funext q; simp only [Game.cardsSeenBy, hb, disguise_congr hh, disguiseHand_congr hh, hh]
  simp only [Game.asSeenBy, he, hp, ho, h₁, h₂]
  rfl

/-- Two libraries that differ only in cards that can't be seen. -/
def Game.SameToEyes (g : Game) (eyes : List PlayerId) : List ObjId → List ObjId → Prop
  | [], [] => True
  | a :: l, b :: l' => (a = b ∨ (g.hides eyes a ∧ g.hides eyes b)) ∧ g.SameToEyes eyes l l'
  | _, _ => False

private theorem disguise_order {g : Game} {eyes : List PlayerId} :
    ∀ {l l' : List ObjId}, g.SameToEyes eyes l l' → ∀ n, g.disguise eyes n l' = g.disguise eyes n l
  | [], [], _, _ => rfl
  | a :: l, b :: l', h, n => by
    obtain ⟨hab, h⟩ := h
    rcases hab with rfl | ⟨ha, hb⟩ <;> simp [Game.disguise, disguise_order h, *]

private theorem disguise_length (g : Game) (eyes : List PlayerId) :
    ∀ (l : List ObjId) (n : Nat), (g.disguise eyes n l).length = l.length
  | [], _ => rfl
  | _ :: l, n => by simp [Game.disguise, disguise_length g eyes l]

/-- 401.2: the position that a player sees doesn't say in what order the cards are that they can't tell apart:
it's the same if hidden cards of a library change places, or are other objects altogether.  In a hand, only
the cards that can be seen and the number of the others matter. -/
@[cr "401.2" "401.4" "402.3" "701.24a"]
theorem Game.asSeenBy_order (g : Game) (p q : PlayerId) (library hand : List ObjId)
    (hl : g.SameToEyes (g.eyes p) (g.player q).library library)
    (hh : (g.player q).hand.filter (fun o => !g.hides (g.eyes p) o) = hand.filter (fun o => !g.hides (g.eyes p) o))
    (hn : (g.player q).hand.length = hand.length) :
    (g.modifyPlayer q fun a => { a with library, hand }).asSeenBy p = g.asSeenBy p := by
  let f : Player → Player := fun a => { a with library, hand }
  have hlen : library.length = (g.player q).library.length := by
    have := congrArg List.length (disguise_order hl 0)
    simpa [disguise_length] using this
  have hq : ∀ i a, g.players.toList[i]? = some a → i = q → a = g.player q := by
    intro i a h e; subst e
    simp [Game.player, Array.getElem?_toList] at h ⊢
    simp [h]
  have get : ∀ i, (g.players.modify q f).toList[i]? = (g.players.toList[i]?).map fun a => if i = q then f a else a := by
    intro i
    simp only [Array.getElem?_toList, Array.getElem?_modify]
    by_cases e : q = i <;> simp [e, eq_comm]
  have hb : ∀ i, (g.modifyPlayer q f).backs i = g.backs i := by
    intro i
    simp only [Game.backs, Game.modifyPlayer]
    congr 2
    rw [List.map_take, List.map_take]
    congr 1
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_map, get]
    cases h : g.players.toList[j]? with
    | none => rfl
    | some a =>
      by_cases e : j = q
      · simp [e, f, hq j a h e, hlen, hn]
      · simp [e]
  have same : ∀ {β : Type} (F F' : Player × Nat → β), (∀ a i, i ≠ q → F' (a, i) = F (a, i)) →
      F' (f (g.player q), q) = F (g.player q, q) →
      (g.players.modify q f).toList.zipIdx.map F' = g.players.toList.zipIdx.map F := by
    intro β F F' h₁ h₂
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_map, List.getElem?_zipIdx, get]
    cases h : g.players.toList[j]? with
    | none => rfl
    | some a =>
      by_cases e : j = q
      · have := hq j a h e
        subst this; subst e
        simpa using h₂
      · simpa [e] using h₁ a j e
  show (g.modifyPlayer q f).asSeenBy p = g.asSeenBy p
  have hps : (g.modifyPlayer q f).players = g.players.modify q f := rfl
  have hobjs : (g.modifyPlayer q f).objs = g.objs := rfl
  have he : (g.modifyPlayer q f).eyes p = g.eyes p := rfl
  have hhide : ∀ x, (g.modifyPlayer q f).hides (g.eyes p) x = g.hides (g.eyes p) x := fun _ => rfl
  have h₁ : (g.players.modify q f).toList.zipIdx.map (g.modifyPlayer q f).cardBacks
      = g.players.toList.zipIdx.map g.cardBacks := by
    apply same
    · intro a i _; simp only [Game.cardBacks, hb]
    · simp only [Game.cardBacks, hb, f, hlen, hn]
  have h₂ : (g.players.modify q f).toList.zipIdx.map ((g.modifyPlayer q f).cardsSeenBy (g.eyes p))
      = g.players.toList.zipIdx.map (g.cardsSeenBy (g.eyes p)) := by
    apply same
    · intro a i _
      simp only [Game.cardsSeenBy, hb, disguise_congr hhide, disguiseHand_congr hhide, hhide]
    · simp only [Game.cardsSeenBy, hb, disguise_congr hhide, hhide, f, hlen,
        disguise_order hl, Game.disguiseHand, ← hh, ← hn]
  simp only [Game.asSeenBy, he, hps, hobjs, List.flatMap_def, h₁, h₂]
  rfl

/-- What a strategy decides depends only on what its player sees: if two positions, and the questions asked in
them, look the same to the player, the decision is the same. -/
theorem Strategy.decide_sees {τ : Type} (s : Strategy τ) (g g' : Game) (p : PlayerId) (q q' : Query) (memory : τ)
    (hg : g.asSeenBy p = g'.asSeenBy p) (hq : q.asSeenBy g p = q'.asSeenBy g' p) :
    s.decide g p q memory = s.decide g' p q' memory := by
  simp only [Strategy.decide, hg, hq]

end Sight
/-! ## Audit

Nothing above rests on `sorry` or on trusting compiled code: only on Lean's three standard axioms. -/

/-- info: 'MTG.Game.outcome_never_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Game.outcome_never_changes

end MTG
