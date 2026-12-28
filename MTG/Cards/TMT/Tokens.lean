import MTG.Cards.ECL.Tokens

/-! # Teenage Mutant Ninja Turtles: tokens, and shorthand that several cards share -/

namespace MTG.Cards.TMT
open Filter Ability

def mutagen : Face := Token.mutagen
def mutant22 := tok "Mutant" [.red] [.mutant] 2 2
def ninja11 := tok "Ninja" [.black] [.ninja] 1 1
def spirit11 := tok "Ninja Turtle Spirit" [.white] [.ninja, .turtle, .spirit] 1 1
def dinosaur22 := tok "Dinosaur Soldier" [.white] [.dinosaur, .soldier] 2 2
def robot11 : Face := { tok "Robot" [] [.robot] 1 1 with
  line := { types := [.artifact, .creature], subtypes := [.creature .robot] } }

def sneak (m : ManaCost) : Ability := .kwCost .sneak [.mana m]

/-- "if its sneak cost was paid" -/
def sneaked : Cond := .paid "sneak"

/-- "Alliance — Whenever another creature you control enters, …" -/
def alliance (e : Effect) (targets : List TargetSpec := []) : Ability :=
  whenever (.enters (.mine &&& .other)) e targets

/-- "Whenever this enters or attacks, …" -/
def entersOrAttacks (e : Effect) (targets : List TargetSpec := []) : Ability :=
  whenever (.either (.enters .self) (.attacks .self)) e targets

/-- "Whenever this enters or leaves the battlefield, …" -/
def comesOrGoes (e : Effect) (targets : List TargetSpec := []) : Ability :=
  whenever (.either (.enters .self) (.leaves .self)) e targets

/-- the ability that every Food has -/
def eatIt : Ability := act [.mana (mana! "{2}"), .tap, .sacrificeSelf] (.gainLife .you 3)

def aFood : Filter := .subtype (.artifact .food)
def ninjaOrTurtle : Filter := .tribe .ninja ||| .tribe .turtle
def mutantNinjaTurtle : Filter := .tribe .mutant ||| ninjaOrTurtle

/-- "If it isn't a creature, it becomes a 0/0 [type] creature in addition to its other types." -/
def awaken (t : CreatureType) : Effect := .whenC (.isA .target (~~~.creature))
  (.modify T [.addTypes [.creature], .addSubtypes [.creature t], .setPT (some 0) (some 0)] .forever)

end MTG.Cards.TMT
