import MTG.Cards.ECL.Tokens

/-! # Teenage Mutant Ninja Turtles: tokens, and shorthand that several cards share -/

namespace MTG.Cards.TMT
open Filter Ability

def mutagen : Face := Token.mutagen
def mutant22 := tok "Mutant" [.red] [.mutant] 2 2
def ninja11 := tok "Ninja" [.black] [.ninja] 1 1
def spirit11 := tok "Ninja Turtle Spirit" [.white] [.ninja, .turtle, .spirit] 1 1
def dinosaur22 := tok "Dinosaur Soldier" [.white] [.dinosaur, .soldier] 2 2
def rat11 := tok "Rat" [.black] [.rat] 1 1
def insect11 := tok "Insect Warrior" [.black] [.insect, .warrior] 1 1 [.flying]
def robot11 : Face := { tok "Robot" [] [.robot] 1 1 with
  line := { types := [.artifact, .creature], subtypes := [.creature .robot] } }

def sneak (m : ManaCost) : Ability := .kwCost .sneak [.mana m]

/-- it was cast by paying its sneak cost -/
def sneaked : Cond := .paid "sneak"

/-- each time a creature of yours other than this one arrives -/
def alliance (e : Effect) (targets : List TargetSpec := []) : Ability :=
  whenever (.enters (.mine &&& .other)) e targets

def entersOrAttacks (e : Effect) (targets : List TargetSpec := []) : Ability :=
  whenever (.either (.enters .self) (.attacks .self)) e targets

def comesOrGoes (e : Effect) (targets : List TargetSpec := []) : Ability :=
  whenever (.either (.enters .self) (.leaves .self)) e targets

/-- a permanent of yours left the battlefield this turn -/
def vanished : Cond := .cmp (.happened (.leaves .yours)) .ge 1

def disappear (e : Effect) (targets : List TargetSpec := []) : Ability := atYour .endStep e targets (cond := vanished)

/-- the ability that every Food has -/
def eatIt : Ability := act [.mana (mana! "{2}"), .tap, .sacrificeSelf] (.gainLife .you 3)

def aFood : Filter := .subtype (.artifact .food)
def ninjaOrTurtle : Filter := .tribe .ninja ||| .tribe .turtle
def mutantNinjaTurtle : Filter := .tribe .mutant ||| ninjaOrTurtle

/-- A noncreature target turns into a 0/0 creature of this type for good, and stays what it was besides. -/
def awaken (t : CreatureType) : Effect := .whenC (.isA .target (~~~.creature))
  (.modify T [.addTypes [.creature], .addSubtypes [.creature t], .setPT (some 0) (some 0)] .forever)

end MTG.Cards.TMT
