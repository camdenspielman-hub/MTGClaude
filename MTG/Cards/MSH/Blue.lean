import MTG.Cards.Registry
import MTG.Cards.MSH.Tokens

/-! # Marvel Super Heroes: blue cards -/

namespace MTG.Cards.MSH
open Filter Ability

defcard 43 "Aerial Doombot" "{U}" "Artifact Creature — Robot Villain" 1/1 [.flying,
  powers (mana! "{5}{U}") (grow me 3)]
defcard 44 "A.I.M. Scientists" "{3}{U}" "Creature — Human Scientist Villain" 3/3 [
  etb (Act.connive .self), basicLandcycling]
defcard 45 "Atlantean Cavalry" "{2}{U}" "Creature — Merfolk Soldier" 3/2 [.vigilance, onSecondDraw (grow me)]
defcard 46 "Atlantis Attacks" "{5}{U}{U}" "Sorcery" [teamwork 4,
  teamModes [mode (.create .target 1 leviathan65) [tgtPlayer], mode (.toHand T) [tgt .nonland 1 2]]]
defcard 47 "Attuma, Atlantean Warlord" "{2}{U}{U}" "Legendary Creature — Merfolk Warrior Villain" 3/4 [
  teamGets (.tribe .merfolk &&& .yours &&& .other) 1 1,
  -- once for each player who is attacked by at least one of them
  whenever (.playerAttacksPlayer .you .each) (.draw .you 1)
    (given := .cmp (countField (.tribe .merfolk &&& .yours &&& .attackingPlayer .event)) .ge 1)]
defcard 48 "Bold Biochemist" "{1}{U}" "Creature — Human Scientist" 1/3 [
  powers (mana! "{5}{U}") (grow me >> .draw .you 2)]
defcard 49 "Bruce Banner" "{U}" "Legendary Creature — Human Scientist Hero" 1/1 [
  actSorcery [.mana (mana! "{X}{X}"), .tap] (.draw .you .x), turns (mana! "{2}{R}{R}{G}{G}")]
  other "The Incredible Hulk" "{2}{R}{R}{G}{G}" "Legendary Creature — Gamma Berserker Hero" 8/8 [
    .reach, .trample,
    enrage (grow me >> .whenC (.isA .self .attacking) (.untap me >> .extraCombat false))]
defcard 50 "Depower" "{2}{U}" "Instant" [
  costsLess 2 (.isA .self (.targeting (.creature &&& .attacking))),
  spell (pump T (-4) 0 >> .draw .you 1) [tgt .creature]]
-- GAP 51 Echo, Perceptive Prodigy
defcard 52 "Falcon, Winged Wonder" "{4}{U}" "Legendary Creature — Human Hero" 3/4 [.flying, etb (make 1 redwing)]
defcard 53 "Falcon's Wing Harness" "{1}{U}" "Artifact — Equipment" [
  etb (.attach .self .target) [tgt .mine],
  attachedGets 1 1 [.has .flying, .addAbility ward1], .equip (mana! "{2}{U}")]
defcard 54 "Frozen in Ice" "{2}{U}" "Enchantment — Aura" [.enchant .creature,
  etb (.tap (.ref .attached)), attachedHas [.loseAllAbilities, .quality .cantUntap]]
defcard 55 "Futurist Forge" "{1}{U}" "Artifact" [etb (.draw .you 1),
  act [.mana (mana! "{3}{U}"), .sacrificeSelf] (.draw .you 2)]
defcard 56 "Giant-Sized Flying Ant" "{3}{U}" "Creature — Insect" 3/2 [.flash, .flying,
  wheneverModes (.enters .self) [mode (.tap T) [tgt .nonland], mode (.untap T) [tgt .nonland]]]
-- GAP 57 Hydraulic Helper
defcard 58 "I Am Iron Man" "{2}{U}" "Instant" [
  spell (.modify T [.addTypes [.artifact, .creature], .setPT (some 4) (some 4), .has .flying] .endOfTurn >>
      .draw .you 1) [tgt (.artifact ||| .creature)]]
defcard 59 "Iron Lad, Diverging Destiny" "{2}{U}" "Legendary Artifact Creature — Human Hero" 2/2 [
  .flying, .vigilance, static (.player .you .lookAtTop),
  act [.tap] (.reveal (.top .you 1) >> .whenC (.isA .it .artifact) (.draw .you 1))]
defcard 60 "Ironheart, Clever Champion" "{4}{U}" "Legendary Artifact Creature — Human Hero" 3/4 [
  .kw .improvise, .flying, static (.modifyIn .stack (.spell &&& .noncreature &&& .yours) [.has .improvise])]
defcard 61 "Justice, Vance Astrovik" "{2}{U}" "Legendary Creature — Mutant Hero" 2/2 [.flying,
  etb (.toHand T) [upTo 1 (.nonland &&& .nontoken)],
  whenever (.leaves (.nonland &&& .yours &&& .other)) (grow me)
    (given := .cmp (.count (.all .hand (.is .eventCard))) .ge 1)]
-- GAP 62 Kang the Conqueror
-- GAP 63 Kid Loki
-- GAP 64 Leader, Super-Genius
-- GAP 65 Loki, God of Mischief
defcard 66 "Mister Fantastic, Reed Richards" "{3}{U}" "Legendary Creature — Human Scientist Hero" 2/4 [.reach,
  whenever (.oneOrMore (.enters (.token &&& .yours))) (.may (.draw .you 1))]
-- GAP 67 Ms. Marvel, Kamala Khan
-- GAP 68 Multiversal Incursion
-- GAP 69 Namor the Sub-Mariner
defcard 70 "Pym Particles" "{U}" "Sorcery" [
  spell (gain T [.has .vigilance, .quality .cantBeBlocked] >> .draw .you 1) [tgt .creature]]
defcard 71 "Rewrite History" "{2}{U}" "Enchantment — Plan" [
  whenever (.oneOrMore (.taps .mine)) (loot >> plan),
  planWhenDone 4 (.toHand T) [tgtIn .graveyard (.instantOrSorcery &&& .owned) 0 2]]
defcard 72 "Secret Invasion" "{1}{U}{U}" "Enchantment — Aura" [.enchant .mine,
  etb (.exileUntilLeaves T >> .becomeCopy (.ref .attached) .target [] .whileSourceRemains)
    [upTo 1 (.creature &&& ~~~(.is .attached))],
  attachedHas [.addAbility ward2]]
defcard 73 "S.H.I.E.L.D. Deployment Drone" "{2}{U}" "Artifact Creature — Robot" 2/2 [
  .flying, etb (make 1 soldier11)]
defcard 74 "S.H.I.E.L.D. Flying Car" "{2}{U}" "Artifact — Vehicle" 3/3 [.flash, .flying,
  etb backLater [upTo 1 .mine], .crew 1]
defcard 75 "Shuri, Wakandan Inventor" "{1}{U}" "Legendary Creature — Human Artificer Hero" 2/1 [
  static (.spellCost .you .artifact (.less 1)),
  actSorcery [.mana (mana! "{1}"), .tap] (.becomeCopy T (.target 1) [.removeSupertypes [.legendary]] .endOfTurn)
    [tgt (.artifact &&& .yours), { tgt (.artifact &&& .yours) with distinct := true }]]
defcard 76 "Stature, Size Shifter" "{U}" "Legendary Creature — Human Hero" 1/1 [
  selfHas [.quality .cantBeBlocked] (.cmp (.stat .power .self) .le 1),
  powers (mana! "{X}{U}{U}") (grow me .x)]
defcard 77 "Super Intelligence" "{U}" "Enchantment — Aura" [.enchant .creature,
  whenever (.begins .upkeep (.controller .attached)) (.draw .event 1)]
defcard 78 "Super Suit" "{1}{U}" "Artifact — Equipment" [.flash,
  etb (.attach .self .target >> .untap T) [tgt .mine], attachedGets 1 2, .equip (mana! "{2}")]
defcard 79 "Thirst for Knowledge" "{2}{U}" "Instant" [
  spell (.draw .you 3 >> .mayDo .you (.discard .you 1 .artifact) .skip (.discard .you 2))]
defcard 80 "Tony Stark" "{1}{U}" "Legendary Creature — Human Artificer Hero" 1/3 [
  act [.mana (mana! "{1}"), .tap] (.dig 4 .artifact 1), turns (mana! "{4}{U}{R}")]
  other "The Invincible Iron Man" "{4}{U}{R}" "Legendary Artifact Creature — Human Hero" 5/5 [
    .flying, .haste,
    atYour .beginCombat (.chooseObjects .you .hand (.artifact &&& .owned) 0 1 >> .toBattlefield it >>
      .whenC (.isA .it equipment) (.attach .it .self))]
defcard 81 "Trickster's Stratagem" "{3}{U}" "Sorcery" [
  spell (.choose (.owner .target) "second from the top" (.toLibrary T (.nth 2)) "bottom" (.toLibrary T .bottom) >>
    Act.connive (.target 1)) [tgt .enemy, upTo 1 .mine]]
defcard 82 "We Say Thee Nay!" "{1}{U}" "Instant — Arcane" [teamwork 2,
  spell (.mayPay (.controller .target) [.generic (.ite team 4 2)] .skip (.counterSpell T)) [tgtSpell]]
defcard 83 "Wiccan, Rising Magician" "{4}{U}" "Legendary Creature — Mutant Warlock Hero" 4/4 [.flying,
  whenever (.casts .you .noncreature) backLater [tgt (.nonland &&& .nontoken &&& .other)]]
defcard 84 "The Wondrous Wasp" "{1}{U}" "Legendary Creature — Human Hero" 2/1 [.flash, .flying,
  etb (.tap T >> .modify T [.loseAllAbilities] .whileSourceRemains) [upTo 1 .creature]]

end MTG.Cards.MSH
