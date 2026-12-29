import MTG.Cards.Registry
import MTG.Cards.FRA.Tokens

/-! # Reality Fracture: green cards -/

namespace MTG.Cards.FRA
open Filter Ability

defcard 97 "Arcane Amphisbaena" "{1}{G}" "Creature — Snake" 1/1 [.deathtouch, etb (Act.empowerJace 2)]
defcard 98 "Bestial Incursion" "{3}{G}" "Sorcery" [spell (make 1 beast44), .flashback [.mana (mana! "{5}{G}")]]
defcard 99 "Budding Insurgent" "{2}{G}" "Creature — Dryad Scout" 3/3 [.vigilance,
  actSorcery [.sacrificeSelf]
    (.destroy T >> .whenC (.isA (.target 0) (.legendary &&& .enchantment)) (.draw .you 1)) [tgt (.artifact ||| .enchantment)]]
defcard 100 "Carnivorous Cultivator" "{1}{G}" "Creature — Elf Warlock" 2/3 [.deathtouch, prepared,
  hitsPlayer (.toHand T) [fromYard .land]]
  prepare "Enroot" "{G}" "Sorcery" [spell (.search .you .land 1 .graveyard)]
defcard 101 "Compel Brutality" "{1}{G}" "Instant" [
  spellModes [mode (.damage (.target 0) (some T2) none (.stat .power (.target 0))) [tgt .mine, tgt (cp &&& .theirs)],
    mode (.damage (.target 0) (some T2) none (.stat .loyalty (.target 0))) [tgt walkers, tgt (cp &&& .theirs)]]]
defcard 102 "Flourishing Grapple" "{G}" "Instant" [
  spell (gain T [.loseAllAbilities] >> .damage (.target 1) (some T) none (.stat .power (.target 1)))
    [tgt (cp &&& .theirs &&& (.color .red ||| .color .white)), tgt .mine]]
defcard 103 "Gardenize" "{1}{G}{G}" "Enchantment" [
  whenever (.dies .mine) (.putCounters me (.named "charge") 1),
  atYour .main1 (.addMana (.many (.counters (.named "charge") .self) (.color .green)))]
defcard 104 "Greenhouse Propagator" "{2}{G}" "Creature — Cat Druid" 2/3 [
  whenever (.enters (.mine &&& .other)) (.gainLife .you 1), tapFor [.color .green]]
defcard 105 "Heartwood Crafter" "{G}" "Creature — Elf Artificer" 1/1 [prepared,
  act [.tap] (.addMana (.exactly [.colorless]) { notCast := some (.cameFrom .hand) })]
  prepare "Soul Tether" "{2}{R/G}" "Sorcery" soulTether
defcard 106 "Hexhaven Invigorator" "{G}{G}{G}{G}" "Creature — Chimera Horror" 6/6 [.vigilance,
  whenever (.isDealtDamage (some .self) none none) (.may (.search .you .land .eventAmount .battlefield (tapped := true)))]
defcard 107 "Hungering Puppetbeast" "{3}{G}{G}" "Artifact Creature — Beast Construct" 5/5 [etb (make 1 heartwood),
  act [.mana (mana! "{1}"), .sacrifice 1 (.artifact &&& .other)]
    (grow me >> .choose .you "trample" (gain me [.has .trample]) "hexproof or haste"
      (.choose .you "hexproof" (gain me [.has .hexproof]) "haste" (gain me [.has .haste])))]
defcard 108 "Hunter's Axe" "{G}" "Artifact — Equipment" [
  attachedGets 2 0 [.addAbility (attacks (.choose .you "trample" (gain me [.has .trample])
    "deathtouch" (gain me [.has .deathtouch])))],
  .equip (mana! "{2}")]
defcard 109 "Inspired Tethermage" "{2}{G}" "Creature — Elf Warrior" 3/2 [
  whenever (.countersPut .you (some .loyalty) .planeswalker) (grow me),
  act [.mana (mana! "{6}")] (Act.empowerJace 2)]
defcard 110 "Omnipresence" "{5}{G}{G}{G}" "Enchantment" [
  static (.permission { zone := .hand, filter := .owned &&& .mvLE (countField .mine), cost := .free })]
defcard 111 "Puppet Crafting" "{1}{G}" "Enchantment — Aura" [
  .enchant (.artifact ||| (.enchantment &&& ~~~(.subtype (.enchantment .aura)))),
  attachedHas [.addTypes [.creature], .addSubtypes [.creature .construct], .setPT (some 5) (some 5)],
  regrows (mana! "{4}{G}")]
defcard 112 "Restore with Empathy" "{2}{G}" "Instant" [
  spell (.toHand T >> .gainLife .you 4) [fromYard .permanentCard]]
defcard 113 "Simulacrum Shaper" "{1}{G}{G}" "Creature — Elf Druid" 2/2 [
  etb (.may (.search .you .basicLand 1 .battlefield (tapped := true))), dies (.draw .you 1)]
defcard 114 "Something Worth Saving" "{1}{G}" "Instant" [
  spell (.mill .you 4 >> ECL.fromAmong .permanentCard (.toHand it) >> .gainLife .you 1)]
defcard 115 "Sureshot Sower" "{1}{G}" "Creature — Human Archer" 3/1 [.reach,
  fromHand (mana! "{3}{G}") (.destroy T) [tgt (.creature &&& .flying)]]
defcard 116 "Tarmogoyf" "{1}{G}" "Creature — Lhurgoyf" 0/1 [
  let n := kindsAmong (Parse.cardTypeTable.map (.type ·.2)) fun f => .count (.all .graveyard f)
  staticIn everywhere (.defines [.setPT (some n) (some (n + 1))])]
defcard 117 "Tethermage's Advantage" "{G}" "Instant" [spell (pump T 2 2 [.has .reach] >> .untap T) [tgt .creature]]
defcard 118 "Verdant Kraken" "{4}{G}{G}{G}" "Creature — Plant Kraken" 6/6 [
  whenever (.begins .upkeep .each) (make 1 forestTentacle33)]
defcard 119 "Vinelasher Adept" "{4}{G}{G}" "Creature — Rhino Soldier" 2/4 [.reach,
  etb (grow T 3) [tgt .creature], basicLandcycling2]
defcard 120 "Wrecking Gecko" "{4}{G}" "Artifact Creature — Lizard Construct" 5/5 [.ward [.mana (mana! "{2}")],
  act [.mana (mana! "{6}{G}{G}")] (pump me 4 4 [.has .trample])]
defcard 257 "Edgar, Moonlit Sovereign" "{3}{G}{G}" "Legendary Creature — Werewolf Noble" 4/4 [.flash,
  atYour .endStep (grow me 2) (cond := .cmp (.thisTurn .spellsCast .you) .eq 0),
  act [.mana (mana! "{4}{G}")] (grow (field (.mine &&& .withP1P1)))]
defcard 258 "Fblthp, Knows the Way" "{X}{G}{G}" "Legendary Creature — Homunculus Scout" 0/2 [
  staticIn everywhere (.defines [.setPT (some (.domain .you)) none]),
  etb (.search .you .basicLand .x .hand (differentNames := true))]
defcard 259 "Garruk, Curse Breaker" "{3}{G}{G}" "Legendary Planeswalker — Garruk" loyalty 5 [
  whenever (.enters (.mine &&& .powerGE 4)) (.draw .you 1), loyalty 2 (.untap T) [upTo 2 .land], loyalty (-3) (make 1 beast44),
  loyalty (-4) (.delayed (.playerAttacksPlayer .each .opponents) (Body.of (pump (.ref .eventOthers) 2 2 [.has .trample]))
    (once := false) .untilYourNextTurn)]
defcard 260 "Ghalta the Unstoppable" "{8}{G}" "Legendary Creature — Elder Dinosaur" 8/8 [
  costsLess (.greatest .power (field .mine)), .trample, teamHas (.mine &&& .other) [.has .trample]]
defcard 261 "Jiang Yanggu, Never Alone" "{3}{G}" "Legendary Creature — Human Druid" 2/2 [etb (make 1 mowu),
  atYour .endStep (.untap (field (.token &&& .yours)))]
defcard 262 "Loot, the Nexus" "{2}{G}" "Legendary Creature — Beast Noble" 2/1 [
  act [.tap] (.addMana (.anyOneColor (.different .power (field .mine))))]
defcard 263 "Marwyn, the Preserver" "{1}{G}" "Legendary Creature — Elf Druid" 3/2 [
  teamHas (.land &&& .yours) [.has .hexproof], act [.mana (mana! "{2}")] (.toHand T) [fromYard .land]]
defcard 264 "Pia, Aether Ascetic" "{2}{G}" "Legendary Creature — Human Druid" 2/2 [
  etb (.mayPay .you [.discard 1 .any] (.search .you .enchantment 1 .hand) .skip)]
defcard 265 "Ruric Thar, Magecrusher" "{5}{G}{G}" "Legendary Creature — Ogre Warrior" 7/7 [
  cantBeCountered, .reach, .vigilance, .trample, selfHas [.has .hexproof] (~~~(.designated "dealt combat damage"))]
defcard 266 "Titanbones, Towering Heart" "{3}{G}" "Legendary Creature — Skeleton Druid" 4/3 [.reach,
  whenever (.gainsLife .you) (grow me 2),
  .triggered { event := .discards .you .self, zones := everywhere, body := Body.of (.gainLife .you 3) }]
defcard 267 "Way of the Paradox" "{2}{G}" "Legendary Enchantment" [etb (Act.empowerJace 5),
  whenever (.does .you .useLoyalty) (.gainLife .you 1 >> .playerGets .you (.extraLands 1) .endOfTurn)]
defcard 268 "Way of the Wildspeaker" "{4}{G}" "Legendary Enchantment" [etb (Act.empowerJace 7),
  walkersCan (-4) (make 1 beast44)]
defcard 269 "Yoshimaru, Scrappy Stray" "{1}{G}" "Legendary Creature — Dog" 1/1 [
  etb (.fight (.target 0) (.target 1)) [tgt (.mine &&& .other), upTo 1 .enemy],
  act [.mana (mana! "{6}")] (grow T) [tgt (.creature &&& ~~~.legendary)]]

end MTG.Cards.FRA
