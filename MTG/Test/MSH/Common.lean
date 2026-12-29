import MTG.Test.LorwynRulings

/-! # Scenarios for Marvel Super Heroes: what several files use -/

namespace MTG.Test.MSH

/-- The script holds something that must not be possible. -/
def never (t : Test) : Test := { t with unfinished := true }

/-- The other player's next turn begins; nothing happens before its second main phase. -/
def theirLate : List Say := [.wait .endStep, .wait .upkeep, .wait .main2]

/-- The first main phase of the player whose script it is. -/
def main : Say := .wait .main1 true

/-- Names on the battlefield under this player's control. -/
def fieldOf (r : Result) (n : String) (p : PlayerId) : Nat := r.count .battlefield n (some p)

/-- Power and toughness of every permanent with this name. -/
def pts (r : Result) (n : String) : List (Int × Int) := (r.named .battlefield n).filterMap fun o =>
  let c := r.game.env.chars o
  match c.power, c.toughness with | some p, some t => some (p, t) | _, _ => none

def isType (r : Result) (n : String) (t : CardType) : Bool :=
  (r.named .battlefield n).any fun o => (r.game.env.chars o).hasType t

/-- How many counters of this kind a player has. -/
def playerHas (r : Result) (p : PlayerId) (k : CounterKind) : Nat :=
  (((r.game.player p).counters.filter (·.1 == k)).map (·.2)).sum

/-- Can a permanent with this name now pay generic mana for a mana ability?  (Scripts can't use one, since the
question which color to make is answered for them.) -/
def filtersMana (r : Result) (n : String) : Bool := (r.game.env.activatable 0).any fun (x, a) =>
  (r.game.obj x.key.obj).card.name == n && a.isMana && a.cost.any (· matches .mana _)

end MTG.Test.MSH
