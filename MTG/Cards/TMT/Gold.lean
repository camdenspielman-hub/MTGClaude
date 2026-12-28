import MTG.Cards.Registry
import MTG.Cards.TMT.Tokens

/-! # Teenage Mutant Ninja Turtles: multicolored cards -/

namespace MTG.Cards.TMT
open Filter Ability

defcard 139 "Baxter Stockman" "{3}{U}{R}" "Legendary Creature — Human Scientist" 3/3 [etb (make 1 robot11),
  atYour .beginCombat (pump T 3 0 [.has .firstStrike, .has .vigilance]) [tgt (.artifact &&& .mine)]]
defcard 140 "Bebop & Rocksteady" "{1}{B/G}{B/G}" "Legendary Creature — Boar Rhino Mutant" 7/5 [
  whenever (.either (.attacks .self) (.blocks .self)) (.mayPay .you [.discard 1 .any] .skip (.sacrifice .you 1))]
defcard 141 "Brilliance Unleashed" "{4}{U}{R}" "Sorcery" [
  spellModes [mode (damageTo T 5) [tgt .creature],
    mode (.ite (.isA .target .creature) (.toBattlefield T) (.toBattlefield T (mods := [
        .addTypes [.artifact, .creature], .setSubtypes [.creature .robot], .setPT (some 3) (some 3), .has .flying])))
      [ECL.fromYard .artifact]] 1 2]
defcard 142 "Dark Leo & Shredder" "{W}{B}" "Legendary Creature — Mutant Ninja Turtle Human" 1/3 [
  sneak (mana! "{W}{B}"), teamHas (.tribe .ninja &&& .attacking &&& .yours) [.has .deathtouch],
  hitsPlayer (make 1 ninja11 >>
    .whenC (youControl (.tribe .ninja) 5) (.loseLife .event (.half true (.life .event))))]
defcard 143 "Don & Leo, Problem Solvers" "{3}{W/U}{W/U}" "Legendary Creature — Mutant Ninja Turtle" 4/6 [.vigilance,
  atYour .endStep (.exile (.union T T2) >> .toBattlefield it) [upTo 1 (.artifact &&& .yours), upTo 1 .mine]]
defcard 144 "Don & Raph, Hard Science" "{1}{U/R}{U/R}" "Legendary Creature — Mutant Ninja Turtle" 2/4 [.menace,
  attacks (.nextSpell .noncreature [.addAbility (.affinity .artifact)] .endOfTurn)]
defcard 145 "EPF Point Squad" "{1}{R/W}{R/W}" "Creature — Human Soldier" 2/1 [alliance (grow me)]
defcard 146 "Foot Elite" "{2}{W/B}" "Creature — Human Ninja" 2/4 [
  attacks (pump T 1 0 [.has .indestructible]) [tgt (.mine &&& .other)]]
defcard 147 "Foot Ninjas" "{4}{W/B}{W/B}" "Creature — Human Ninja" 5/5 [sneak (mana! "{3}{W/B}"),
  etb (.gainLife .you 3)]
defcard 148 "Genghis Frog" "{G}{U}" "Legendary Creature — Frog Mutant Rogue" 1/3 [.trample,
  whenever (.enters (.self ||| .tribe .mutant &&& .yours)) (make 1 mutagen)]
defcard 149 "Go Ninja Go" "{R}{W}" "Sorcery" [
  spellModes [mode (.exile T >> .toBattlefield it) [tgt .mine],
    mode (damageTo T (.greatest .power (field .mine))) [tgt .enemy]] 1 2]
defcard 150 "Ice Cream Kitty" "{1}{B/G}" "Artifact Creature — Food Cat Mutant" 1/3 [
  actSorcery [.mana (mana! "{2}"), .sacrifice 1 ((.creature ||| .token) &&& .other)] (.draw .you 1), eatIt]
defcard 151 "Karai, Future of the Foot" "{1}{W}{B}" "Legendary Creature — Human Ninja" 3/3 [
  sneak (mana! "{2}{W}{B}"),
  hitsPlayer (.ite (sneaked &&& .isA .self .arrivedThisTurn) (.toBattlefield T) (.toHand T))
    [ECL.fromYard .creature]]
defcard 152 "Karai's Technique" "{1}{W}{B}" "Sorcery" [sneak (mana! "{W}{B}"),
  spellModes [mode (pump T 3 3) [tgt .creature], mode (pump T (-3) (-3)) [tgt .creature]] 1 2]
defcard 153 "Krang & Shredder" "{4}{U/B}{U/B}" "Legendary Creature — Utrom Human Ninja" 6/7 [
  entersOrAttacks (.turnOver .opponents (.cmp (.count (.only it .nonland)) .ge 1) (exile := true)),
  disappear (.castFree (.all .exile (.exiledWith .self)) 1)]
defcard 154 "The Last Ronin" "{4}{B}{G}" "Enchantment — Saga" [
  chapter [1] (.destroy (field .creature)),
  chapter [2] (.mill .you 4 >> .whenC (.cmp .thatMuch .ge 1)
    (.whenYouDo (Body.of (.toHand T) [ECL.fromYard .creature]))),
  chapter [3] (.delayed (.attacksAlone .mine) (once := false) (d := .endOfTurn) (Body.of
    (grow (.ref .event) 3 >> gain (.ref .event) [.has .trample, .has .lifelink, .has .indestructible])))]
defcard 155 "Lessons from Life" "{2}{G}{U}" "Sorcery" [
  spell (.draw .you 3 >> .chooseObjects .you .hand (.owned &&& .land) 0 1 >> .toBattlefield it (tapped := true))]
defcard 156 "Mechanized Ninja Cavalry" "{1}{R/W}" "Artifact Creature — Robot Ninja" 1/1 [etb (make 1 robot11)]
defcard 157 "Mikey & Don, Party Planners" "{2}{G/U}{G/U}" "Legendary Creature — Mutant Ninja Turtle" 3/3 [
  .ward [.mana (mana! "{2}")], static (.player .you .lookAtTop),
  static (.permission { zone := .library, topOnly := true, lands := true, filter := .owned &&& (.land ||| mutantNinjaTurtle)
                        counters := [(.p1p1, 1)] })]
defcard 158 "Mikey & Leo, Chaos & Order" "{G/W}{G/W}" "Legendary Creature — Mutant Ninja Turtle" 2/2 [
  whenever (.countersPut .you none .mine) (.draw .you 1) (perTurn := some 1)]
defcard 159 "Mouser Mark III" "{1}{U/R}" "Artifact Creature — Robot" 2/3 [
  selfHas [.quality .cantAttack] (cond := ~~~youControl (.artifact &&& .other))]
defcard 160 "The Neutrinos" "{2}{R}{W}" "Legendary Creature — Elf Rebel" 2/4 [.flying, alliance (pump me 1 0),
  attacks (.exile T >> .putOnto T { underYou := true, tapped := true, attacking := true })
    [upTo 1 (.creature &&& .owned)]]
defcard 161 "Nobody" "{1}{U/R}{U/R}" "Artifact Creature — Human Hero" 3/2 [
  etb (.toHand T >> .scry 1) [upTo 1 (.artifact &&& .yours &&& .other)]]
defcard 162 "North Wind Avatar" "{2}{U}{U}{R}" "Creature — Dragon Spirit Avatar" 5/5 [.flying,
  etb (.wish .you .any 1 .hand) (cond := .wasCast)]
defcard 163 "Pizza Face, Gastromancer" "{3}{B}{G}" "Legendary Artifact Creature — Food Mutant" 2/4 [etb (make 1 food),
  disappear (grow T 3 >> awaken .mutant) [upTo 1 ((.artifact ||| .creature) &&& .other)],
  act [.mana (mana! "{10}"), .tap, .sacrificeSelf] (.gainLife .you 15)]
defcard 164 "Punk Frogs" "{3}{G/U}{G/U}" "Creature — Frog Mutant Rebel" 4/5 [.ward [.mana (mana! "{3}")]]
defcard 165 "Putrid Pals" "{2}{B/G}{B/G}" "Creature — Human Ooze Mutant" 3/3 [.deathtouch,
  entersWith 2 (cond := vanished)]
defcard 166 "Raph & Leo, Sibling Rivals" "{1}{R/W}{R/W}" "Legendary Creature — Mutant Ninja Turtle" 2/4 [
  attacks (.untap T >> .extraCombat false) [tgt (.creature &&& .attacking) 1 2] (cond := .firstCombat)]
defcard 167 "Raph & Mikey, Troublemakers" "{5}{R/G}{R/G}" "Legendary Creature — Mutant Ninja Turtle" 7/7 [
  .trample, .haste,
  attacks (.turnOver .you (.cmp (.count (.only it .creature)) .ge 1) >> .note 0 >>
    .putOnto (.only it .creature) { tapped := true, attacking := true } >>
    .toLibrary (.all .library (.is (.noted 0))) .bottomRandom)]
defcard 168 "Slithering Cryptid" "{2}{G/U}" "Creature — Fish Mutant" 2/3 [etb (make 1 mutagen)]
defcard 169 "Splinter, Radical Rat" "{1}{W/B}{W/B}" "Legendary Creature — Mutant Ninja Rat" 2/4 [
  static (.extraTrigger none (.tribe .ninja &&& .mine)),
  act [.mana (mana! "{1}{U}")] (gain T [.quality .cantBeBlocked]) [tgt (.tribe .ninja)]]
defcard 170 "Tainted Treats" "{1}{B}{G}" "Instant" [
  spell (.destroy T >> .whenC (.cmp (.stat .manaValue .target) .le 4) (make 1 food)) [tgt (.artifact ||| .creature)]]
defcard 171 "Tokka & Rahzar, Terrible Twos" "{B/R}{B/R}" "Legendary Creature — Turtle Wolf Mutant" 3/2 [
  cantBeCountered, .menace,
  whenever (.casts .each .any) (damageEach .event 3) (cond := .cmp .eventAmount .lt (.stat .manaValue .event))]

end MTG.Cards.TMT
