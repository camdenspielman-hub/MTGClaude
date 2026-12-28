import MTG.Cards.FDN.ExtraWUB
import MTG.Cards.TMT.Tokens

/-! # Teenage Mutant Ninja Turtles: blue cards -/

namespace MTG.Cards.TMT
open Filter Ability

-- GAP 29 April O'Neil, Hacktivist
defcard 30 "April, Reporter of the Weird" "{2}{U}" "Legendary Creature — Human Detective" 2/2 [
  hitsPlayer (.draw .you .eventAmount >> .discard .you 1)]
defcard 31 "Bespoke Bō" "{2}{U}" "Artifact — Equipment" [etb (.toHand T) [upTo 1 (.nonland &&& .other)],
  attachedGets 2 1 [.has .vigilance], .equip (mana! "{3}")]
defcard 32 "Buzz Bots" "{1}{U}" "Artifact Creature — Robot Insect" 1/1 [.flying, .vigilance, dies (.draw .you 1)]
defcard 33 "Crustacean Commando" "{1}{U}" "Creature — Crab Mutant Soldier" 0/3 [etb (make 1 mutagen)]
-- GAP 34 Does Machines
defcard 35 "Donatello, Gadget Master" "{2}{U}" "Legendary Creature — Mutant Ninja Turtle" 3/2 [
  sneak (mana! "{1}{U}"), hitsPlayer (.createCopy .you 1 .target) [tgt (.artifact &&& .yours)]]
-- GAP 36 Donatello, Mutant Mechanic
defcard 37 "Donatello, Turtle Techie" "{3}{U}" "Legendary Creature — Mutant Ninja Turtle" 3/4 [
  etb (.draw .you 1) (cond := youControl .artifact)]
defcard 38 "Donatello, Way with Machines" "{2}{U}" "Legendary Creature — Mutant Ninja Turtle" 1/2 [.flying,
  whenever (.enters (.artifact &&& .yours)) (grow me)]
defcard 39 "Donatello's Technique" "{2}{U}" "Sorcery" [sneak (mana! "{U}"), spell (.draw .you 2)]
-- GAP 40 Fugitive Droid
defcard 41 "Kitsune, Dragon's Daughter" "{4}{U}{U}" "Legendary Creature — Fox Warlock Avatar" 6/6 [.vigilance,
  whenever (.either (.enters .self) (.dealsDamage .self none (some .each) (some true)))
    (.may (.exchangeControl .target (.target 1)))
    [tgt (.creature &&& .other), tgt (.creature &&& .other &&& ~~~.controlledBy (.controller .target))]]
defcard 42 "Kitsune's Technique" "{4}{U}{U}" "Instant" [sneak (mana! "{1}{U}"),
  spell (.mill .target (.half true (.count (.all .library (.ownedBy .target))))) [tgtOpponent]]
defcard 43 "Krang, Master Mind" "{6}{U}{U}" "Legendary Artifact Creature — Utrom Warrior" 1/4 [
  .affinity .artifact,
  etb (.draw .you (4 - .count (.all .hand .owned))) (cond := .cmp (.count (.all .hand .owned)) .lt 4),
  selfGets (countField (.artifact &&& .yours &&& .other)) 0]
defcard 44 "Metalhead" "{4}{U}" "Legendary Artifact Creature — Robot Turtle" 4/4 [
  etb (.toHand T) [upTo 1 ((.artifact ||| .creature) &&& .other)],
  act [.mana (mana! "{R}"), .sacrifice 1 (.artifact &&& .other)] (grow me >> gain me [.has .menace, .has .haste])]
defcard 45 "Mind Transfer Protocol" "{2}{U}" "Instant" [
  spell (gain T [.addTypes [.artifact, .creature], .setPT (some 4) (some 5)] >> .draw .you 1)
    [tgt (.artifact ||| .creature)]]
-- the color it has just become is settled for each use, since "the chosen color" may be another one later in the turn
defcard 46 "Mondo Gecko" "{1}{U}{U}" "Legendary Creature — Lizard Mutant" 2/3 [
  act [.mana (mana! "{1}"), .discard 1 .any] (.chooseValue .color >> gain me [.isChosenColor] >>
    .all (Color.all.map fun k => .whenC (.isA .self (.color k))
      (gain me [.setColors [k], .addAbility (.hexproofFrom (.color k))]))),
  hitsPlayer (.draw .you ECL.vivid)]
reprint 47 "Negate"
defcard 48 "Ooze Spill" "{1}{U}{U}" "Instant" [spell (.counterSpell T >> make 1 mutagen) [tgtSpell]]
-- GAP 49 Ray Fillet, Man Ray
defcard 50 "Renet, Temporal Apprentice" "{3}{U}{U}" "Legendary Creature — Human Wizard" 4/3 [.flash,
  etb (.toHand (field (.nonland &&& .other &&& .arrivedThisTurn)))]
defcard 51 "Retro-Mutation" "{2}{U}" "Enchantment — Aura" [.flash, .enchant .creature,
  attachedHas [.loseAllAbilities, .setSubtypes [.creature .turtle], .setPT (some 0) (some 1), .quality .cantAttack]]
defcard 52 "Return to the Sewers" "{3}{U}" "Instant" [
  spell (.toLibrary T .ownersChoice >> make 1 mutagen) [tgt .creature]]
defcard 53 "Sewer-veillance Cam" "{U}" "Artifact" [.flash,
  comesOrGoes (.may (.choose .you "tap" (.tap T) "untap" (.untap T))) [tgt .creature],
  act [.mana (mana! "{3}{U}"), .sacrificeSelf] (.draw .you 2)]
defcard 54 "Stockman, Mad Fly-entist" "{4}{U}" "Legendary Creature — Insect Mutant Scientist" 3/4 [.flying,
  etb loot, .cycling (mana! "{2}") (ECL.landType .island)]
-- GAP 55 Turtles in Time
defcard 56 "Utrom Scientists" "{2}{U}" "Artifact Creature — Utrom Robot Scientist" 2/2 [
  etb (.tap T >> .putCounters T .stun 1) [upTo 1 .creature]]

end MTG.Cards.TMT
