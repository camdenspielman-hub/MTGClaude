import MTG.Cards.ECL.Tokens

/-! # Lorwyn Eclipsed: black cards -/

namespace MTG.Cards.ECL

defcard 85 "Auntie's Sentence" "{1}{B}" "Sorcery" [
  spellModes [mode (.revealHand .target >> .discard .target 1 (.nonland &&& .permanentCard) .youChoose) [tgtOpponent],
    mode (pump T (-2) (-2)) [tgt .creature]]]
defcard 86 "Barbed Bloodletter" "{1}{B}" "Artifact — Equipment" [.flash,
  etb (.attach .self .target >> gain T [.has .wither]) [tgt .mine], attachedGets 1 2, .equip (mana! "{2}")]
defcard 87 "Bile-Vial Boggart" "{B}" "Creature — Goblin Assassin" 1/1 [
  dies (.putCounters T .m1m1 1) [upTo 1 .creature]]
defcard 88 "Bitterbloom Bearer" "{B}{B}" "Creature — Faerie Rogue" 1/1 [.flash, .flying,
  atYour .upkeep (.loseLife .you 1 >> make 1 faerie11)]
defcard 89 "Blight Rot" "{2}{B}" "Instant" [spell (.putCounters T .m1m1 4) [tgt .creature]]
defcard 90 "Blighted Blackthorn" "{4}{B}" "Creature — Treefolk Warlock" 3/7 [
  whenever (.either (.enters .self) (.attacks .self)) (mayBlightTo 2 (.draw .you 1 >> .loseLife .you 1))]
defcard 91 "Bloodline Bidding" "{6}{B}{B}" "Sorcery" [convoke,
  spell (.chooseValue .creatureType >> .toBattlefield (.all .graveyard (.owned &&& .creature &&& .chosenType)))]
defcard 92 "Boggart Mischief" "{2}{B}" "Kindred Enchantment — Goblin" [
  etb (mayBlightTo 1 (make 2 goblin11)), whenever (.dies (.mine &&& .tribe .goblin)) (drain 1)]
defcard 93 "Boggart Prankster" "{1}{B}" "Creature — Goblin Warrior" 1/3 [
  whenever (.playerAttacks .you .creature 1) (pump T 1 0) [tgt (.tribe .goblin &&& .attacking &&& .yours)]]
defcard 94 "Bogslither's Embrace" "{1}{B}" "Sorcery" [blightOr 1 (mana! "{3}"), spell (.exile T) [tgt .creature]]
defcard 95 "Champion of the Weird" "{3}{B}" "Creature — Goblin Berserker" 5/5 (champion .goblin ++ [
  actSorcery [.life 1, .blight 2] (.as .target (Act.blight 2)) [tgtOpponent]])
defcard 96 "Creakwood Safewright" "{1}{B}" "Creature — Elf Warrior" 5/5 [entersWith 3 .m1m1,
  atYour .endStep (.removeCounters me .m1m1 1) (cond := .cmp (countYard (.tribe .elf)) .ge 1 &&& shrunken)]
defcard 97 "Darkness Descends" "{2}{B}{B}" "Sorcery" [spell (.putCounters (field .creature) .m1m1 2)]
defcard 98 "Dawnhand Dissident" "{B}" "Creature — Elf Warlock" 1/2 [
  act [.tap, .blight 1] (surveil 1), act [.tap, .blight 2] (.exile T) [tgtIn .graveyard .any],
  static (.permission { zone := .exile, filter := .exiledWith .self &&& .owned &&& .creature
                        additional := [.removeCountersAmong 3 .creature], cond := .yourTurn })]
defcard 99 "Dawnhand Eulogist" "{3}{B}" "Creature — Elf Warlock" 3/3 [.menace,
  etb (.mill .you 3 >> .whenC (.cmp (countYard (.tribe .elf)) .ge 1) (drain 2))]
defcard 100 "Dose of Dawnglow" "{4}{B}" "Instant" [
  spell (.toBattlefield T >> .whenC (~~~(.yourTurn &&& (.step .main1 ||| .step .main2))) (Act.blight 2))
    [fromYard .creature]]
defcard 101 "Dream Seizer" "{3}{B}" "Creature — Faerie Rogue" 3/2 [.flying,
  etb (mayBlightTo 1 (.discard .opponents 1))]
defcard 102 "Gloom Ripper" "{3}{B}{B}" "Creature — Elf Assassin" 4/4 [
  etb (pump T (fieldAndYard .elf) 0 >> pump T2 0 (-fieldAndYard .elf)) [tgt .mine, upTo 1 .enemy]]
defcard 103 "Gnarlbark Elm" "{2}{B}" "Creature — Treefolk Warlock" 3/4 [entersWith 2 .m1m1,
  actSorcery [.mana (mana! "{2}{B}"), removeCounter 2] (pump T (-2) (-2)) [tgt .creature]]
defcard 104 "Graveshifter" "{3}{B}" "Creature — Shapeshifter" 2/2 [changeling,
  etb (.may (.toHand T)) [fromYard .creature]]
defcard 105 "Grub, Storied Matriarch" "{2}{B}" "Legendary Creature — Goblin Warlock" 2/1 [.menace,
    arrives (.toHand T) [fromYard (.tribe .goblin) 0], turnsFor (mana! "{R}")]
  back "Grub, Notorious Auntie" "R" "Legendary Creature — Goblin Warrior" 2/1 [.menace,
    attacks (mayBlightTo 1 (.createCopy .you 1 .it
      [.addAbility (whenever (.begins .endStep .each) (.sacrificeThose me))] (tapped := true) (attacking := true))),
    turnsFor (mana! "{B}")]
defcard 106 "Gutsplitter Gang" "{3}{B}" "Creature — Goblin Berserker" 6/6 [
  atYour .main1 (mayBlightTo 2 .skip (.loseLife .you 3))]
defcard 107 "Heirloom Auntie" "{2}{B}" "Creature — Goblin Warlock" 4/4 [entersWith 2 .m1m1,
  whenever (.dies (.mine &&& .other)) (surveil 1 >> .removeCounters me .m1m1 1)]
defcard 108 "Iron-Shield Elf" "{1}{B}" "Creature — Elf Warrior" 3/1 [
  act [.discard 1 .any] (gain me [.has .indestructible] >> .tap me)]
defcard 109 "Moonglove Extractor" "{2}{B}" "Creature — Elf Warlock" 2/1 [
  attacks (.draw .you 1 >> .loseLife .you 1)]
defcard 110 "Moonshadow" "{B}" "Creature — Elemental" 7/7 [.menace, entersWith 6 .m1m1,
  whenever (.oneOrMore (.putIntoGraveyard (.permanentCard &&& .owned &&& .nontoken) none))
    (.removeCounters me .m1m1 1) (given := shrunken)]
defcard 111 "Mornsong Aria" "{1}{B}{B}" "Legendary Enchantment" [
  static (.player .each .cantDraw), static (.player .each .cantGainLife),
  whenever (.begins .draw .each) (.loseLife .event 3 >> .search .event .any 1 .hand)]
defcard 112 "Mudbutton Cursetosser" "{B}" "Creature — Goblin Warlock" 2/1 [
  beholdOr .goblin (mana! "{2}"), selfHas [.quality .cantBlock],
  dies (.destroy T) [tgt (.enemy &&& .powerLE 2)]]
defcard 113 "Nameless Inversion" "{1}{B}" "Kindred Instant — Shapeshifter" [changeling,
  spell (pump T 3 (-3) [.loseCreatureTypes]) [tgt .creature]]
defcard 114 "Nightmare Sower" "{3}{B}" "Creature — Faerie Assassin" 2/3 [.flying, .lifelink,
  whenever (.casts .you .any) (.putCounters T .m1m1 1) [upTo 1 .creature] (given := ~~~.yourTurn)]
defcard 115 "Perfect Intimidation" "{3}{B}" "Sorcery" [
  spellModes [mode (.as .target (.chooseObjects .you .hand .owned 2 2 >> .exile it)) [tgtOpponent],
    mode (.takeCounters T) [tgt .creature]] 1 2]
defcard 116 "Requiting Hex" "{B}" "Instant" [mayBlight 1,
  spell (.destroy T >> .whenC (.paid "blight") (.gainLife .you 2)) [tgt (.creature &&& .mvLE 2)]]
defcard 117 "Retched Wretch" "{2}{B}" "Creature — Goblin" 4/2 [
  dies (.toBattlefield (.ref .eventCard) (mods := [.loseAllAbilities])) (cond := .isA .event (.counter .m1m1))]
defcard 118 "Scarblade Scout" "{1}{B}" "Creature — Elf Scout" 2/2 [.lifelink, etb (.mill .you 2)]
defcard 119 "Scarblade's Malice" "{B}" "Instant" [
  spell (gain T [.has .deathtouch, .has .lifelink] >>
    .delayed (.dies (.is .target)) (Body.of (make 1 elf22)) (once := true) .endOfTurn) [tgt .mine]]
defcard 120 "Shimmercreep" "{4}{B}" "Creature — Elemental" 3/5 [.menace, etb (drain vivid)]
defcard 121 "Taster of Wares" "{2}{B}" "Creature — Goblin Warlock" 3/2 [
  etb (.chooseObjects .target .hand (.ownedBy .target)
      (countField (.tribe .goblin &&& .yours)) (countField (.tribe .goblin &&& .yours)) >>
    .reveal it >> .chooseObjects .you .hand (.is .it) 1 1 >> .exile it >>
    .mayPlay (.only it .instantOrSorcery) { zone := .exile, anyMana := true } .whileYouControlSource)
    [tgtOpponent]]
defcard 122 "Twilight Diviner" "{2}{B}" "Creature — Elf Cleric" 3/3 [etb (surveil 2),
  whenever (.oneOrMore (.enters (.mine &&& .other &&& .cameFrom .graveyard)))
    (.oneOf (.ref .eventOthers) >> .createCopy .you 1 .it) (perTurn := some 1)]
defcard 123 "Unbury" "{1}{B}" "Instant" [
  spellModes [mode (.toHand T) [fromYard .creature],
    mode (.toHand T) [{ fromYard .creature with lo := 2, hi := 2, sharingType := true }]]]

end MTG.Cards.ECL
