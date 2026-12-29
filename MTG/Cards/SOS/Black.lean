import MTG.Cards.Registry
import MTG.Cards.SOS.Tokens

/-! # Secrets of Strixhaven: black cards -/

namespace MTG.Cards.SOS
open Filter Ability
open ECL (fromYard)

defcard 72 "Adventurous Eater" "{2}{B}" "Creature — Human Warlock" 3/2 [entersPrepared]
  prepare "Have a Bite" "{B}" "Sorcery" [spell (grow T >> .gainLife .you 1) [tgt .creature]]
defcard 73 "Arcane Omens" "{4}{B}" "Sorcery" [spell (.discard .target .colorsSpent) [tgtPlayer]]
defcard 74 "Arnyn, Deathbloom Botanist" "{2}{B}" "Legendary Creature — Vampire Druid" 2/2 [.deathtouch,
  whenever (.dies (.mine &&& (.powerLE 1 ||| .stat .toughness .le 1))) (.loseLife .target 2 >> .gainLife .you 2)
    [tgtOpponent]]
defcard 75 "Burrog Banemaker" "{B}" "Creature — Frog Warlock" 1/1 [.deathtouch, act [.mana (mana! "{1}{B}")] (pump me 1 1)]
defcard 76 "Cheerful Osteomancer" "{3}{B}" "Creature — Orc Warlock" 4/2 [entersPrepared]
  prepare "Raise Dead" "{B}" "Sorcery" [spell (.toHand T) [fromYard .creature]]
defcard 77 "Cost of Brilliance" "{2}{B}" "Sorcery" [
  spell (.draw .target 2 >> .loseLife .target 2 >> grow T2) [tgtPlayer, upTo 1 .creature]]
defcard 78 "Decorum Dissertation" "{3}{B}{B}" "Sorcery — Lesson" [
  spell (.draw .target 2 >> .loseLife .target 2) [tgtPlayer], .kw .paradigm]
defcard 79 "Dissection Practice" "{B}" "Instant" [
  spell (.loseLife .target 1 >> .gainLife .you 1 >> pump T2 1 1 >> pump (.ref (.target 2)) (-1) (-1))
    [tgtOpponent, upTo 1 .creature, upTo 1 .creature]]
defcard 80 "Emeritus of Woe" "{3}{B}" "Creature — Vampire Warlock" 5/4 [entersPrepared,
  atYour .endStep prepareMe (cond := .cmp .creaturesDiedThisTurn .ge 2)]
  prepare "Demonic Tutor" "{1}{B}" "Sorcery" [spell (.search .you .any 1 .hand)]
/-- what the opponent chooses from -/
private def huntable : Filter := (.creature ||| .planeswalker) &&& .controlledBy .target
defcard 81 "End of the Hunt" "{1}{B}" "Sorcery" [
  spell (.chooseObjects .target .battlefield
    (huntable &&& .stat .manaValue .eq (.greatest .manaValue (field huntable))) 1 1 >> .exile it) [tgtOpponent]]
defcard 82 "Eternal Student" "{3}{B}" "Creature — Zombie Warlock" 4/2 [
  fromGrave [.mana (mana! "{1}{B}"), .exileSelf] (make 2 inkling11)]
defcard 83 "Foolish Fate" "{2}{B}" "Instant" [
  spell (.destroy T >> .whenC gained (.loseLife (.controller .target) 3)) [tgt .creature]]
defcard 84 "Forum Necroscribe" "{5}{B}" "Creature — Troll Warlock" 5/4 [.ward [.discard 1 .any],
  repartee (.toBattlefield T) [fromYard .creature]]
defcard 85 "Grave Researcher" "{2}{B}" "Creature — Troll Warlock" 3/3 [
  atYour .upkeep (surveil 1 >> .whenC (.cmp (countYard .creature) .ge 3) prepareMe)]
  prepare "Reanimate" "{B}" "Sorcery" [
    spell (.toBattlefield T (underYou := true) >> .loseLife .you (.stat .manaValue .target)) [tgtIn .graveyard .creature]]
defcard 86 "Last Gasp" "{1}{B}" "Instant" [spell (pump T (-3) (-3)) [tgt .creature]]
defcard 87 "Lecturing Scornmage" "{B}" "Creature — Human Warlock" 1/1 [repartee (grow me)]
defcard 88 "Leech Collector" "{1}{B}" "Creature — Human Warlock" 2/2 [
  whenever (.gainsLife .you) prepareMe (given := firstGain)]
  prepare "Bloodletting" "{B}" "Sorcery" [spell (.loseLife .opponents 2)]
defcard 89 "Masterful Flourish" "{B}" "Instant" [spell (pump T 1 0 [.has .indestructible]) [tgt .mine]]
defcard 90 "Melancholic Poet" "{1}{B}" "Creature — Elf Bard" 2/2 [repartee (drain 1)]
defcard 91 "Moseo, Vein's New Dean" "{2}{B}" "Legendary Creature — Bird Skeleton Warlock" 2/1 [.flying,
  etb (make 1 pest11),
  atYour .endStep (.toBattlefield T) [fromYard (.creature &&& .mvLE (.thisTurn .lifeGained .you)) 0] (cond := gained)]
defcard 92 "Poisoner's Apprentice" "{2}{B}" "Creature — Orc Warlock" 2/2 [
  etb (.whenC gained (pump T (-4) (-4))) [tgt .enemy]]
defcard 93 "Postmortem Professor" "{1}{B}" "Creature — Zombie Warlock" 2/2 [
  selfHas [.quality .cantBlock], attacks (drain 1),
  fromGrave [.mana (mana! "{1}{B}"), .exileFrom .graveyard 1 .instantOrSorcery] (.toBattlefield me)]
/-- Every player picks this many of their own things in a zone; all of them are "it" afterwards. -/
private def eachPicksHalf (z : ZoneKind) (f : Filter) : Effect :=
  let half : Amount := .half false (.count (.all z f))
  .eachPlayer .each (.chooseObjects .current z f half half)
defcard 94 "Pox Plague" "{B}{B}{B}{B}{B}" "Sorcery" [
  spell (.eachPlayer .each (.loseLife .current (.half false (.life .current))) >>
    eachPicksHalf .hand (.ownedBy .current) >> .note 0 >> .discard .each anyNumber (.is (.noted 0)) >>
    eachPicksHalf .battlefield (.controlledBy .current) >> .sacrificeThose it)]
defcard 95 "Pull from the Grave" "{2}{B}" "Sorcery" [
  spell (.toHand T >> .gainLife .you 2) [tgtIn .graveyard (.owned &&& .creature) 0 2]]
defcard 96 "Rabid Attack" "{1}{B}" "Instant" [
  spell (pump T 1 0 [.addAbility (dies (.draw .you 1))]) [tgt .mine 0 anyNumber]]
defcard 97 "Ral Zarek, Guest Lecturer" "{1}{B}{B}" "Legendary Planeswalker — Ral" loyalty 3 [
  loyalty 1 (surveil 2), loyalty (-1) (.discard .target 1) [{ players := some .each, lo := 0, hi := anyNumber }],
  loyalty (-2) (.toBattlefield T) [fromYard (.creature &&& .mvLE 3)],
  loyalty (-7) (.flipCoins 5 >> .times .thatMuch (.skipTurn .target)) [tgtOpponent]]
defcard 98 "Scathing Shadelock" "{4}{B}" "Creature — Snake Warlock" 4/6 [atYour .main1 prepareMe]
  prepare "Venomous Words" "{B}" "Sorcery" [spell (pump T 2 0 [.has .deathtouch]) [tgt .mine]]
defcard 99 "Scheming Silvertongue" "{1}{B}" "Creature — Vampire Warlock" 1/3 [.flying, .lifelink,
  atYour .main2 prepareMe (cond := .cmp (.thisTurn .lifeGained .you) .ge 2)]
  prepare "Sign in Blood" "{B}{B}" "Sorcery" [spell (.draw .target 2 >> .loseLife .target 2) [tgtPlayer]]
defcard 100 "Send in the Pest" "{1}{B}" "Sorcery" [spell (.discard .opponents 1 >> make 1 pest11)]
defcard 101 "Sneering Shadewriter" "{4}{B}" "Creature — Vampire Warlock" 3/3 [.flying, etb (drain 2)]
defcard 102 "Tragedy Feaster" "{2}{B}{B}" "Creature — Demon" 7/6 [.trample, .ward [.discard 1 .any],
  atYour .endStep (.whenC (~~~gained) (.sacrifice .you 1))]
defcard 103 "Ulna Alley Shopkeep" "{2}{B}" "Creature — Goblin Warlock" 2/3 [.menace, selfGets 2 0 [] gained]
defcard 104 "Wander Off" "{3}{B}" "Instant" [spell (.exile T) [tgt .creature]]
defcard 105 "Withering Curse" "{1}{B}{B}" "Sorcery" [
  spell (.ite gained (.destroy (field .creature)) (pump (field .creature) (-2) (-2)))]

end MTG.Cards.SOS
