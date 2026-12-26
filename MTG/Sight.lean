import MTG.Session

/-!
# What a player can see

Hands, libraries and face-down cards are hidden information.  Every object remembers which players know what
card it is (`Obj.seenBy`), and `Game.asSeenBy` is the position as one player sees it: a card they can't see
is blank, and cards that they can't tell apart have numbers that depend only on their place, so that nothing
in the position says which of them is which.  `MTG.Theorems` proves that neither the card behind a hidden
object nor the order of hidden cards makes any difference to it.

A `Strategy` plays from that position alone.  `table` seats a strategy for each player and lets chance be
decided by a generator of random numbers.  The rules themselves work on the full position.
-/

namespace MTG

/-! ## Positions -/

/-- Whose knowledge a player can use: their own, and that of a player they control (724.4). -/
@[cr "724.4"]
def Game.eyes (g : Game) (p : PlayerId) : List PlayerId :=
  match g.control with
  | some (q, by_) => if by_ == p && q != p then [p, q] else [p]
  | none => [p]

/-- Is this one of the cards that are blank to these players?  Cards outside the game stay hidden from someone
who controls their owner, so only the first player counts for them. -/
@[cr "724.4"]
def Obj.hiddenFrom (ob : Obj) (eyes : List PlayerId) : Bool :=
  !(if ob.zone == .outside then eyes.take 1 else eyes).any ob.visibleTo

/-- An object as these players see it.  Of a face-down card that lies on the table, everything but the card
itself is public; anything else they can't see is a blank card. -/
def Obj.asSeenBy (eyes : List PlayerId) (ob : Obj) : Obj :=
  if !ob.hiddenFrom eyes then ob else
  match ob.zone with
  | .battlefield | .stack | .exile | .command =>
    { ob with card := { front := {} }, back := false, copyOf := none, ownCopy := none, seenBy := [] }
  | _ => { id := ob.id, owner := 0, controller := 0, zone := .outside, card := { front := {} } }

/-- A card in a library or hand of which only the back is visible. -/
def Obj.back_ (id : ObjId) (owner : PlayerId) (zone : ZoneKind) : Obj :=
  { id, owner, controller := owner, zone, card := { front := {} }, hidden := some [] }

namespace Game

def hides (g : Game) (eyes : List PlayerId) (o : ObjId) : Bool := (g.obj o).hiddenFrom eyes

/-- The numbers of the cards in a library: a card that can't be seen gets a number that says only how far
down it is. -/
def disguise (g : Game) (eyes : List PlayerId) : Nat → List ObjId → List ObjId
  | _, [] => []
  | n, o :: os => (if g.hides eyes o then n else o) :: g.disguise eyes (n + 1) os

/-- For each player, where the numbers for the backs of their cards begin. -/
def backs (g : Game) (p : PlayerId) : Nat :=
  g.objs.size + ((g.players.toList.take p).map fun q => q.library.length + q.hand.length).sum

/-- A hand: the cards that can be seen, then the others. -/
def disguiseHand (g : Game) (eyes : List PlayerId) (n : Nat) (hand : List ObjId) : List ObjId :=
  let seen := hand.filter fun o => !g.hides eyes o
  seen ++ (List.range (hand.length - seen.length)).map (n + ·)

/-- The backs of the cards in a player's library and hand. -/
def cardBacks (g : Game) (q : Player × PlayerId) : List Obj :=
  (List.range q.1.library.length).map (fun k => .back_ (g.backs q.2 + k) q.2 .library) ++
    (List.range q.1.hand.length).map fun k => .back_ (g.backs q.2 + q.1.library.length + k) q.2 .hand

/-- One player's cards as somebody sees them. -/
def cardsSeenBy (g : Game) (eyes : List PlayerId) (q : Player × PlayerId) : Player :=
  { q.1 with
    library := g.disguise eyes (g.backs q.2) q.1.library
    hand := g.disguiseHand eyes (g.backs q.2 + q.1.library.length) q.1.hand
    outside := q.1.outside.filter fun o => !g.hides eyes o }

/-- The position as a player sees it. -/
@[cr "400.2" "401.2" "401.3" "402.3" "724.4"]
def asSeenBy (g : Game) (p : PlayerId) : Game :=
  let ps := g.players.toList.zipIdx
  { g with
    objs := g.objs.map (·.asSeenBy (g.eyes p)) ++ (ps.flatMap g.cardBacks).toArray
    players := (ps.map (g.cardsSeenBy (g.eyes p))).toArray
    seen := [], choices := [] }

/-- What an object is called in the position that a player sees. -/
def alias (g : Game) (p : PlayerId) (o : ObjId) : ObjId :=
  let eyes := g.eyes p
  if !g.hides eyes o then o else
  let ob := g.obj o
  let q := g.player ob.owner
  match ob.zone with
  | .library => g.backs ob.owner + q.library.idxOf o
  | .hand => g.backs ob.owner + q.library.length + (q.hand.filter (g.hides eyes)).idxOf o
  | _ => o

end Game

/-! ## Questions -/

def Defender.rename (f : ObjId → ObjId) : Defender → Defender
  | .object o => .object (f o)
  | d => d

def AbilityKey.rename (f : ObjId → ObjId) (k : AbilityKey) : AbilityKey := { k with obj := f k.obj }

def Action.rename (f : ObjId → ObjId) : Action → Action
  | .playLand o i => .playLand (f o) i
  | .cast o i => .cast (f o) i
  | .activate k => .activate (k.rename f)
  | .turnFaceUp o => .turnFaceUp (f o)
  | .setAside o i => .setAside (f o) i
  | .unlock o r => .unlock (f o) r
  | .ignoreEffect o => .ignoreEffect (f o)
  | .discardThis o => .discardThis (f o)
  | a => a

def Choice.rename (f : ObjId → ObjId) : Choice → Choice
  | .object o => .object (f o)
  | .action a => .action (a.rename f)
  | .attack a d => .attack (f a) (d.rename f)
  | .block b a => .block (f b) (f a)
  | c => c

def Prompt.rename (f : ObjId → ObjId) : Prompt → Prompt
  | .target s i => .target (f s) i
  | .divide s t => .divide (f s) (match t with | .object o => .object (f o) | t => t)
  | .modes s => .modes (f s)
  | .valueOfX s => .valueOfX (f s)
  | .costObjects s w => .costObjects (f s) w
  | .damageAssignment s t => .damageAssignment (f s) (t.map fun | .object o => .object (f o) | t => t)
  | .may s => .may (f s)
  | .choose s => .choose (f s)
  | p => p

/-- The question as the player who answers it sees it.  The options stay in the same order. -/
def Query.asSeenBy (g : Game) (p : PlayerId) : Query → Query
  | .choose who why options lo hi =>
    .choose who (why.rename (g.alias p)) (options.map (·.rename (g.alias p))) lo hi
  | .number who why lo hi => .number who (why.rename (g.alias p)) lo hi
  | q => q

/-- The player who is asked, unless it's left to chance. -/
def Query.who : Query → Option PlayerId
  | .choose who .. | .number who .. => some who
  | _ => none

/-- The objects a question offers. -/
def Choice.objects : Choice → List ObjId
  | .object o => [o]
  | .action a => match a with
    | .playLand o _ | .cast o _ | .turnFaceUp o | .setAside o _ | .unlock o _ | .ignoreEffect o
    | .discardThis o => [o]
    | .activate k => [k.obj]
    | _ => []
  | .attack a (.object o) => [a, o]
  | .attack a _ => [a]
  | .block a b => [a, b]
  | _ => []

/-- Cards in a hand or library that a question offers to a player who can't see them.  There should be none,
except cards drawn while a spell is being cast, which nobody may look at yet (121.8). -/
def Query.blind (g : Game) : Query → List ObjId
  | .choose who _ options .. => (options.flatMap (·.objects)).filter fun o =>
      g.hides (g.eyes (g.decider who)) o && ((g.obj o).zone matches .library | .hand) && (g.obj o).hidden.isNone
  | _ => []

/-! ## Playing with hidden information -/

/-- A way of playing: from the position and the question as the player sees them, and what the player
remembers, the numbers of the options to choose. -/
def Strategy (τ : Type) := Game → Query → τ → List Nat × τ

/-- What a seat at the table answers.  It depends on nothing but what that player sees and remembers. -/
def Strategy.decide {τ : Type} (s : Strategy τ) (g : Game) (p : PlayerId) (q : Query) (memory : τ) :
    List Nat × τ :=
  s (g.asSeenBy p) (q.asSeenBy g p) memory

/-- A game between players who see only what the rules let them see.  Each has a memory of their own; chance
has a generator of random numbers. -/
def table {τ : Type} [Inhabited τ] (players : PlayerId → Strategy τ) : Prog.Agent Game (List τ × Rng) :=
  fun g q (memories, luck) =>
    match q.who with
    | some asked =>
      let p := g.decider asked
      let (l, m) := (players p).decide g p q (memories.getD p default)
      (q.answer l, memories.set p m, luck)
    | none =>
      let (l, luck) := randomCore g q luck
      (q.answer l, memories, luck)

end MTG
