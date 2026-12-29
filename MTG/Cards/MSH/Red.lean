import MTG.Cards.Registry
import MTG.Cards.MSH.Tokens

/-! # Marvel Super Heroes: red cards -/

namespace MTG.Cards.MSH
open Filter Ability

defcard 124 "Avengers Disassembled" "{1}{R}{R}" "Sorcery" [
  spellModes [mode (damageTo (field .creature) 3),
    mode (.destroy T >> .as (.controller .target) (.may (.search .you .basicLand 1 .battlefield (tapped := true))))
      [tgt .land]] 1 2]
defcard 125 "Blazing Crescendo" "{1}{R}" "Instant" [
  spell (pump T 3 1 >> impulse 1 .endOfYourNextTurn) [tgt .creature]]
defcard 126 "Crimson Operative" "{3}{R}" "Artifact Creature — Human Villain" 3/2 [.prowess,
  etb (impulse 1 .endOfYourNextTurn)]
defcard 127 "Death to Our Enemies" "{2}{R}" "Enchantment — Plan" [
  whenever (.casts .you .noncreature) (make 1 treasure true >> plan),
  planWhenDone 4 (.damageDivided .self 0) [{ anyTarget with lo := 1, hi := 2, divide := some 7 }]]
defcard 128 "Evil's Thrall" "{2}{R}" "Sorcery" [
  spell (.ite (youControl (villain &&& .stat .manaValue .gt (.stat .manaValue .target)))
      (.modify T [.control .you] .endOfYourNextTurn) (gain T [.control .you]) >>
    .untap T >> gain T [.has .haste]) [tgt .creature]]
defcard 129 "Fin Fang Foom" "{2}{R}{R}" "Legendary Creature — Alien Dragon Villain" 3/5 [.flying,
  whenever (.casts .you (.instantOrSorcery &&& .targeting (.inZone .battlefield &&& (.artifact ||| .land))))
    (.copySpell .event 1 >> grow me 2)]
defcard 130 "Hawkeye, Master Marksman" "{1}{R}" "Legendary Creature — Human Archer Hero" 2/2 [
  .reach, .firstStrike,
  let arrows (n : Amount) : Effect := .whenYouDo { lo := 0, hi := n, modal := true, modes := [
    mode (gain T [.quality .cantBlock]) [tgt .creature],
    mode (.damage .self none (some .target) 2) [tgtPlayer], mode (.discard .you 1 >> .draw .you 1)] }
  let pay1 (yes no : Effect) : Effect := .mayPay .you [.mana (mana! "{1}")] yes no
  whenever (.taps .self) (pay1 (pay1 (pay1 (arrows 3) (arrows 2)) (arrows 1)) .skip)]
defcard 131 "Hawkeye, Young Avenger" "{3}{R}" "Legendary Creature — Human Archer Hero" 2/4 [.reach,
  static (.replacement (.damage .yours (some .theirs) (some .opponents) (some false) (.more (.stat .power .self))))]
defcard 132 "Hawkeye's Bow" "{R}" "Artifact — Equipment" [attachedGets 1 0 [.has .reach],
  whenever (.taps (.is .attached)) (.damage .event none (some .opponents) 1), .equip (mana! "{1}")]
defcard 133 "Hex Magic" "{2}{R}" "Sorcery — Arcane" [
  spell (.exile (.all .hand .owned) >> .note 0 >> .draw .you .thatMuch >>
    .mayPlay (.ref (.noted 0)) playIt .endOfYourNextTurn)]
defcard 134 "Hire a Crew" "{2}{R}" "Instant" [spell (make 1 villain21 >> pump (field .mine) 1 0)]
defcard 135 "HULK SMASH!" "{1}{R}" "Instant" [teamwork 4,
  teamModes [mode (.destroy T) [tgt (.artifact &&& .noncreature)],
    mode (.damage .target (some T2) none (.stat .power .target)) [tgt .mine, tgt .enemy]]]
defcard 136 "Human Torch, Johnny Storm" "{2}{R}" "Legendary Creature — Human Hero" 2/2 [.flying,
  whenever (.draws .you) (damageEach .target 1) [tgtOpponent] (cond := youControl (hero &&& .other)),
  powers (mana! "{6}{R}") (grow me 3)]
defcard 137 "HYDRA Assault Robot" "{1}{R}" "Artifact Creature — Robot Villain" 1/3 [
  whenever (.enters ((villain ||| .artifact) &&& .yours &&& .other)) (damageEach .target 1) [tgtOpponent]]
defcard 138 "Iron Fist, Living Weapon" "{2}{R}" "Legendary Creature — Human Warrior Hero" 2/3 [
  whenever castsAtMine (gain me [.addAbility (act [.tap] (damageAny (.stat .power .self)) [anyOtherTarget])])]
defcard 139 "Jessica Jones, Private Eye" "{2}{R}" "Legendary Creature — Human Detective Hero" 2/3 [
  act [.tap, .putCounters .stun 1] (impulse (.stat .power .self) .endOfTurn)]
defcard 140 "K'un-Lun Warrior" "{1}{R}" "Creature — Human Warrior Hero" 2/2 [
  etb (.mayPay .you [scrapOrDiscard] (.draw .you 1) .skip)]
defcard 141 "Kree Sentinel" "{4}{R}" "Artifact Creature — Kree Robot Villain" 5/5 [.reach, basicLandcycling]
defcard 142 "Lightning Strike" "{1}{R}" "Instant" [spell (damageAny 3) [anyTarget]]
defcard 143 "Loki Laufeyson" "{1}{R}" "Legendary Creature — God Sorcerer Villain" 2/1 [
  act [.mana (mana! "{1}"), .tap] (.delayed (.casts .you (.instantOrSorcery &&& .mvLE (.stat .power .self)))
    (Body.of (.copySpell .event 1)) true .endOfTurn),
  powers (mana! "{4}{R}") (grow me 2)]
defcard 144 "Machinesmith Automaton" "{2}{R}" "Artifact Creature — Robot Villain" 2/2 [.trample,
  whenever (.enters (.artifact &&& .yours &&& .other)) (grow me)]
defcard 145 "Misty Knight, Hero for Hire" "{1}{R}" "Legendary Creature — Human Detective Hero" 3/1 [
  act [.mana (mana! "{2}"), .tap, .discard 1 .any] (.draw .you (.happened (.discards .you .any)))]
defcard 146 "Mjölnir, Hammer of Thor" "{3}{R}" "Legendary Artifact — Equipment" [
  etb (damageTo T 4) [upTo 1 .creature],
  static (.replacement (.damage (.is .attached) (some .any) (some .each) none (.change (.times 2)))),
  .equip (mana! "{1}") .worthy,
  .activated { cost := [.mana (mana! "{2}{R}"), .discardSelf], zone := .hand
               body := Body.of (damageTo (field .creature) 2) }]
defcard 147 "Photon Blast Barrage" "{X}{R}{R}" "Sorcery" [
  .triggered { event := .casts .you .self, zones := [.stack], body := Body.of (.copySpell .self (.xOf .self)) },
  spell (damageTo T 1) [tgt .creature]]
defcard 148 "Quicksilver, Brash Blur" "{R}" "Legendary Creature — Mutant Hero" 1/1 [
  staticIn [.hand] .beginOnBattlefield, .haste,
  powers (mana! "{4}{R}") (grow me >> .putCounters me (.keyword .doubleStrike) 1)]
defcard 149 "Red Hulk" "{4}{R}{R}" "Legendary Creature — Gamma Berserker Villain" 6/7 [.reach, .trample,
  enrage (grow me >> .whenC (.isA .it .any)
    (.whenYouDo (Body.of (damageAny (.counters .p1p1 .self)) [anyOtherTarget])))]
defcard 150 "Repulsor Blast" "{3}{R}" "Sorcery" [teamwork 2,
  spell (damageTo T 5 >> .whenC team (damageEach (.controller .target) 2)) [tgt .creature]]
defcard 151 "The Scarlet Witch" "{2}{R}" "Legendary Creature — Mutant Warlock Hero" 2/3 [
  static (.spellCost .you (.instantOrSorcery &&& .stat .manaValue .ge 4) (.less (.stat .power .self)))]
defcard 152 "Speed, Young Avenger" "{1}{R}" "Legendary Creature — Mutant Hero" 2/2 [.haste,
  whenever (.casts .you .noncreature) (.mayPay .you [.mana (mana! "{1}")] (.whenYouDo (Body.of
    (gain T [.quality (.cantBeBlockedBy (~~~(.keyword .haste)))]) [tgt (.creature &&& .keyword .haste)])) .skip)]
defcard 153 "Stark Industries Executive" "{R}" "Creature — Human Advisor" 1/2 [
  act [.mana (mana! "{2}"), .tap] (make 1 treasure)]
defcard 154 "Super Speed" "{R}" "Enchantment — Aura" [.flash, .enchant .creature,
  etb (gain (.ref .attached) [.has .firstStrike]), attachedGets 1 0 [.has .haste]]
defcard 155 "Team Tactics" "{1}{R}" "Instant" [teamwork 1,
  spell (gain T [.has .doubleStrike] >> .whenC team (gain T [.has .trample])) [tgt .creature]]
defcard 156 "Thor, God of Thunder" "{3}{R}{R}" "Legendary Creature — God Warrior Hero" 5/5 [.flying,
  etb (.exile T >> .mayPlay it playIt .endOfYourNextTurn)
    [tgtIn .graveyard ((equipment ||| .instantOrSorcery) &&& .owned)],
  whenever (.casts .you .noncreature) (damageAny (.stat .manaValue .event)) [anyTarget]]
defcard 157 "Truck Toss" "{2}{R}{R}" "Instant" [costsLess 2 (youControl vehicle),
  spell (damageAny 4) [anyTarget]]
defcard 158 "Vision of Love" "{1}{R}" "Instant" [spell (.mayPay .you [scrapOrDiscard] (.draw .you 2) .skip)]
defcard 159 "Volcanic Villain" "{2}{R}" "Creature — Elemental Villain" 3/2 [.haste,
  powers (mana! "{5}{R}") (grow me 2)]
defcard 160 "Wonder Man, Hollywood Hero" "{3}{R}{R}" "Legendary Creature — Human Performer Hero" 4/4 [
  .flying, static (.morePowerUps .yours), powers (mana! "{5}{R}{R}") (grow me 2)]

end MTG.Cards.MSH
