import MTG.Text
import MTG.Eval

/-!
# Two commanders (702.124)
-/

namespace MTG

namespace Card

def partners (c : Card) : List Partner := c.front.abilities.filterMap fun
  | .static (.partner p) .. => some p
  | _ => none

def isLegendary (c : Card) : Bool := c.front.line.supertypes.contains .legendary

/-- May the owner of `a` and `b` designate both as their commander?  Every variant of partner has its own
condition, and only two cards that fulfill the same one go together. -/
@[cr "702.124a" "702.124f" "702.124g" "702.124h" "702.124i" "702.124j" "702.124k" "702.124m"]
def canPartner (a b : Card) : Bool :=
  let oneWay (a b : Card) : Bool := a.partners.any fun
    | .partner => b.partners.contains .partner
    | .group s => b.partners.contains (.group s)
    | .with n => n == b.front.name && b.partners.contains (.with a.front.name)
    | .chooseABackground =>
      b.front.line.types.contains .enchantment && b.front.line.subtypes.contains (.enchantment .background)
    | .doctorsCompanion =>
      b.front.line.types.contains .creature && b.front.line.subtypes.contains (.creature .timeLord) &&
      b.front.line.subtypes.contains (.creature .doctor) && b.front.line.subtypes.all fun
        | .creature t => t == .timeLord || t == .doctor
        | _ => true
  a.isLegendary && b.isLegendary && (oneWay a b || oneWay b a)

end Card

/-- Can these cards be the commanders of one deck?  Nobody has more than two, and a Background needs a
partner. -/
@[cr "702.124a" "702.124g" "702.124k"]
def canLead : List Card → Bool
  | [c] => c.isLegendary && !c.front.line.subtypes.contains (.enchantment .background)
  | [a, b] => a.canPartner b
  | _ => false

end MTG
