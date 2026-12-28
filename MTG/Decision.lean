import MTG.Syntax

/-!
# Decisions

A game of Magic is a tree.  At each internal node some player makes a choice, or a random event
happens; the leaves are finished computations.  `Query` describes one such node, and `Query.Answer q`
is the type of answers that the rules allow, so an illegal answer cannot even be expressed.
-/

namespace MTG

/-- What an attacking creature attacks (508.1b). -/
@[cr "508.1b" "506.3"]
inductive Defender where
  | player (p : PlayerId)
  /-- a planeswalker or a battle -/
  | object (o : ObjId)
  deriving DecidableEq, Repr, Inhabited

/-- Something chosen as a target, or dealt damage: an object or a player. -/
@[cr "115.1"]
inductive Target where
  | object (o : ObjId)
  | player (p : PlayerId)
  deriving DecidableEq, Repr, Inhabited

/-- Identifies one ability of one object: which object, what granted it (0 for a printed ability,
otherwise the granter's number plus one), and its position there. -/
structure AbilityKey where
  obj : ObjId
  granter : Nat := 0
  index : Nat := 0
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- What a player with priority may do (117.1). -/
@[cr "117.1" "117.1a" "117.1b" "117.1c" "117.1d" "116.1" "116.2a" "116.2b" "104.3a"]
inductive Action where
  | pass
  | playLand (o : ObjId) (method : Nat)
  /-- cast a card using the `method`-th permission that applies to it -/
  | cast (o : ObjId) (method : Nat)
  | activate (k : AbilityKey)
  | turnFaceUp (o : ObjId)
  /-- exile a card from hand with suspend, foretell or plot -/
  | setAside (o : ObjId) (method : Nat)
  /-- pay to unlock the left or the right door of a Room (709.5e) -/
  | unlock (o : ObjId) (right : Bool)
  /-- pay to end an effect that allows it (116.2c) -/
  | stopEffect (group : Nat)
  /-- pay to ignore a static ability of this object for the turn (116.2d) -/
  | ignoreEffect (o : ObjId)
  /-- discard a card that says so (116.2e) -/
  | discardThis (o : ObjId)
  /-- pay {3} to put your companion into your hand (116.2g) -/
  | companion
  | concede
  deriving DecidableEq, Repr, Inhabited

/-- One option offered by a query. -/
inductive Choice where
  | yes | no
  | object (o : ObjId)
  | player (p : PlayerId)
  | label (s : String)
  | mode (i : Nat)
  | color (c : Color)
  | mana (m : ManaType)
  /-- pay with a mana unit that looks like this: its type, and whether spending it is restricted -/
  | manaUnit (m : ManaType) (restricted : Bool)
  | creatureType (t : CreatureType)
  | cardName (s : String)
  | action (a : Action)
  | attack (attacker : ObjId) (defender : Defender)
  | block (blocker attacker : ObjId)
  | counter (k : CounterKind)
  deriving DecidableEq, Repr, Inhabited

/-- Why a question is being asked. -/
inductive Prompt where
  | priority
  | manaAbility (remaining : ManaCost)
  /-- how to pay for this symbol; when it's a symbol that can be paid in several ways, `others` is the rest of
  the cost, as far as it's settled -/
  | payWith (s : ManaSymbol) (others : ManaCost := [])
  | payLifeFor (s : ManaSymbol)
  | target (source : ObjId) (slot : Nat)
  | divide (source : ObjId) (among : Target)
  | modes (source : ObjId)
  | valueOfX (source : ObjId)
  | optionalCost (tag : String)
  | whichCost
  | costObjects (source : ObjId) (what : String)
  | attackers | blockers | band
  | damageAssignment (source : ObjId) (to : Option Target)
  | orderTriggers | orderReplacements | orderCards
  /-- which of several choices to be made at the same time the player makes first (101.4c) -/
  | whichFirst
  /-- which of the objects that enter together gets an earlier timestamp (613.7m) -/
  | timestamps
  /-- which permanents aren't untapped during the untap step (502.3) -/
  | stayTapped
  | may (source : ObjId)
  | choose (source : ObjId)
  | search | discard | sacrifice | scryBottom | surveilGraveyard
  | asEnters | nameCard
  | mulligan | bottomCards | openingHand
  | legendRule | startingPlayer
  | commandZone
  /-- asked of a player whose decisions somebody else makes, and answered by that player (724.6) -/
  | concede
  | random
  deriving Repr, Inhabited

/-- A question put to a player, or to chance. -/
@[cr "608.2d" "107.1c" "705.1" "706.1" "701.24a"]
inductive Query where
  /-- choose between `lo` and `hi` of the options, in order -/
  | choose (who : PlayerId) (why : Prompt) (options : List Choice) (lo hi : Nat)
  | number (who : PlayerId) (why : Prompt) (lo hi : Nat)
  /-- a random order of `n` things -/
  | shuffle (n : Nat)
  /-- one of `n + 1` equally likely outcomes -/
  | random (n : Nat)
  deriving Repr, Inhabited

namespace Query

/-- How many options must be chosen: `lo`, or all of them if there are fewer. -/
def atLeast (n lo : Nat) : Nat := min lo n

/-- `l` lists `lo` to `hi` different things out of `n` (all `n` if there are fewer than `lo`). -/
def Valid (n lo hi : Nat) (l : List (Fin n)) : Prop :=
  l.Nodup ∧ atLeast n lo ≤ l.length ∧ l.length ≤ max (atLeast n lo) hi

instance (n lo hi) (l : List (Fin n)) : Decidable (Valid n lo hi l) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The answers the rules allow. -/
def Answer : Query → Type
  | .choose _ _ options lo hi => { l : List (Fin options.length) // Valid options.length lo hi l }
  | .number _ _ lo hi => { k : Nat // lo ≤ k ∧ k ≤ max lo hi }
  | .shuffle n => { l : List (Fin n) // l.Nodup ∧ l.length = n }
  | .random n => Fin (n + 1)

/-- The first `k` numbers below `n` that aren't already in `l`. -/
private def firstChoices (n k : Nat) : List (Fin n) := (List.finRange n).take k

theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := List.nodup_finRange n

/-- There is always a legal answer: rule 608.2d never leaves a player without one, because options
that cannot be chosen are not offered. -/
def default : (q : Query) → q.Answer
  | .choose _ _ options lo hi =>
    ⟨firstChoices options.length (atLeast options.length lo), by
      refine ⟨(List.take_sublist _ _).nodup (nodup_finRange _), ?_, ?_⟩ <;>
        simp [firstChoices, atLeast] <;> omega⟩
  | .number _ _ lo hi => ⟨lo, Nat.le_refl _, Nat.le_max_left _ _⟩
  | .shuffle n => ⟨List.finRange n, nodup_finRange n, by simp⟩
  | .random n => (0 : Fin (n + 1))

instance (q : Query) : Inhabited q.Answer := ⟨default q⟩

/-- Turn a plain list of option numbers into an answer if it is legal, and otherwise use the default.
This is how agents written outside the type discipline take part. -/
def answer : (q : Query) → List Nat → q.Answer
  | .choose who why options lo hi, l =>
    let picked := l.filterMap fun i => if h : i < options.length then some ⟨i, h⟩ else none
    if h : Valid options.length lo hi picked then ⟨picked, h⟩
    else default (.choose who why options lo hi)
  | .number who why lo hi, l =>
    match l with
    | k :: _ => if h : lo ≤ k ∧ k ≤ max lo hi then ⟨k, h⟩ else default (.number who why lo hi)
    | [] => default (.number who why lo hi)
  | .shuffle n, l =>
    let picked := l.filterMap fun i => if h : i < n then some ⟨i, h⟩ else none
    if h : picked.Nodup ∧ picked.length = n then ⟨picked, h⟩ else default (.shuffle n)
  | .random n, l => Fin.ofNat (n + 1) (l.headD 0)

end Query

/-! ## Decision trees -/

universe u v

/-- A computation that may stop to ask questions.  `σ` is the type of positions: every question is
labelled with the position in which it is asked. -/
inductive Prog (σ : Type u) (α : Type v) where
  | pure (a : α)
  | ask (position : σ) (q : Query) (k : q.Answer → Prog σ α)

namespace Prog

variable {σ : Type u} {α β γ : Type v}

protected def bind : Prog σ α → (α → Prog σ β) → Prog σ β
  | .pure a, f => f a
  | .ask s q k, f => .ask s q fun a => (k a).bind f

instance : Monad (Prog σ) where
  pure := .pure
  bind := Prog.bind

@[simp] theorem pure_bind' (a : α) (f : α → Prog σ β) : Prog.bind (.pure a) f = f a := rfl

theorem bind_pure' (m : Prog σ α) : Prog.bind m .pure = m := by
  induction m with
  | pure a => rfl
  | ask s q k ih => simp only [Prog.bind]; congr; funext a; exact ih a

theorem bind_assoc' (m : Prog σ α) (f : α → Prog σ β) (g : β → Prog σ γ) :
    Prog.bind (Prog.bind m f) g = Prog.bind m fun a => Prog.bind (f a) g := by
  induction m with
  | pure a => rfl
  | ask s q k ih => simp only [Prog.bind]; congr; funext a; exact ih a

instance : LawfulMonad (Prog σ) := LawfulMonad.mk'
  (id_map := bind_pure')
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := bind_assoc')

/-- An agent answers every question for everyone, chance included, using some private state. -/
def Agent (σ : Type u) (τ : Type) := σ → (q : Query) → τ → q.Answer × τ

/-- Play a computation out against an agent. -/
def run {τ : Type} (agent : Agent σ τ) : Prog σ α → τ → α × τ
  | .pure a, t => (a, t)
  | .ask s q k, t => let (a, t') := agent s q t; run agent (k a) t'

/-- `Reaches m a`: some sequence of legal answers leads the computation `m` to the result `a`. -/
inductive Reaches : Prog σ α → α → Prop where
  | pure (a : α) : Reaches (.pure a) a
  | ask {s : σ} {q : Query} {k : q.Answer → Prog σ α} (ans : q.Answer) {a : α} :
      Reaches (k ans) a → Reaches (.ask s q k) a

theorem run_reaches {τ : Type} (agent : Agent σ τ) (m : Prog σ α) (t : τ) :
    Reaches m (m.run agent t).1 := by
  induction m generalizing t with
  | pure a => exact .pure a
  | ask s q k ih => exact .ask _ (ih _ _)

/-- Every computation reaches some result: no decision ever gets stuck. -/
theorem exists_reaches (m : Prog σ α) : ∃ a, Reaches m a := by
  induction m with
  | pure a => exact ⟨a, .pure a⟩
  | ask s q k ih => obtain ⟨a, h⟩ := ih q.default; exact ⟨a, .ask _ h⟩

theorem reaches_bind {m : Prog σ α} {f : α → Prog σ β} {b : β} :
    Reaches (Prog.bind m f) b ↔ ∃ a, Reaches m a ∧ Reaches (f a) b := by
  induction m with
  | pure a =>
    constructor
    · exact fun h => ⟨a, .pure a, h⟩
    · rintro ⟨_, ⟨⟩, h⟩; exact h
  | ask s q k ih =>
    constructor
    · intro h
      cases h with
      | ask ans h => obtain ⟨a, h₁, h₂⟩ := (ih ans).1 h; exact ⟨a, .ask ans h₁, h₂⟩
    · rintro ⟨a, h₁, h₂⟩
      cases h₁ with
      | ask ans h => exact .ask ans ((ih ans).2 ⟨a, h, h₂⟩)

end Prog

end MTG
