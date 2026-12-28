import MTG.Cards.Registry
import MTG.Cards.TRK.Tokens

/-! # Star Trek: black cards -/

namespace MTG.Cards.TRK
open Filter Ability

defcard 91 "Armus, Skin of Evil" "{5}{B}{B}" "Legendary Creature — Ooze Horror" 6/6 [.menace,
  atYour .endStep (.discard (.target 0) 2) [tgtOpponent],
  .activated { cost := [.mana (mana! "{2}{B}"), .discardSelf], zone := .hand
               body := Body.of (pump T (-4) (-4)) [tgt .creature] }]
defcard 92 "Assault Drone" "{3}{B}" "Artifact Creature — Borg" 2/4 [teamGets machines 1 0]
defcard 93 "Automated Warfare System" "{2}{B}" "Artifact Creature — Construct" 2/2 [.flying,
  attacks (.mayPay .you [.sacrifice 1 (.other &&& (.creature ||| .artifact))] (.draw .you 1) .skip)]
defcard 94 "Bat'leth" "{2}{B}" "Artifact — Equipment" [
  etb (pump T (-2) (-2)) [tgt .enemy], attachedGets 2 0, .equip (mana! "{2}")]
defcard 95 "Battle-Scarred Survivalist" "{1}{B}" "Creature — Klingon Scout" 1/1 [.menace,
  whenever (.dies (.other &&& .creature)) (grow me) (perTurn := some 1)]
defcard 96 "Blastoneuron" "{3}{B}" "Creature — Jellyfish Leech" 2/2 [.flying,
  etb (.exile T >> .createCopy .you 1 (.target 0) >> .note 0 >> .modify it [.has .haste] .forever >>
    sacrificeLater (.ref (.noted 0))) [ECL.fromYard (.creature &&& .mvLE 3)],
  whenever (.oneOrMore (.goes .owned (some .graveyard) none)) (drain 1)]
defcard 97 "Cha'DIch Investigator" "{4}{B}" "Creature — Klingon Warrior" 4/4 [etb (make 1 klingon21)]
defcard 98 "Collation Trimatrix" "{B}" "Artifact Creature — Borg" 1/1 [
  act [.tapOthers 3 (.artifact &&& .creature)] (.draw .you 1 >> .loseLife .you 1)]
defcard 99 "Collective Drone" "{1}{B}" "Artifact Creature — Borg" 0/2 [
  staticIn everywhere (.defines [.setPT (some (countField machines)) none])]
defcard 100 "Commander Raffi Musiker" "{2}{B}" "Legendary Creature — Human Officer" 3/2 [
  wheneverModes (.enters .self) [mode (.exile T >> .gainLife .you 2) [tgtIn .graveyard .any 0 1],
    mode (Act.investigate 1 >> .loseLife .you 2)]]
defcard 101 "D'Ghor Bloodletter" "{2}{B}" "Creature — Klingon Assassin" 2/2 [
  wheneverModes (.enters .self) [mode (pump (field (.other &&& .creature)) (-1) (-1)),
    mode (.sacrifice .each 1 .creature)]]
defcard 102 "Death Is Irrelevant" "{6}{B}{B}" "Enchantment" [teamHas machines [.has .indestructible],
  atYour .endStep (Act.assimilateCard T) [tgtIn .graveyard .creature]]
defcard 103 "The Destruction of Praxis" "{3}{B}{B}" "Sorcery" [
  spell (pump (field .creature) (-newWorlds) (-newWorlds) >> .whenC (.cmp newWorlds .ge 6) (make 2 klingon21))]
defcard 104 "De-evolve" "{1}{B}" "Enchantment — Aura" [.enchant .creature,
  attachedGets (-4) 0 [.quality .cantBlock, .setSubtypes [.creature .salamander]],
  whenever (.begins .upkeep .each) (.exile (.ref .attached)) (cond := threshold)]
defcard 105 "Eject the Warp Core" "{1}{B}" "Instant" [.kwCost .kicker [.sacrifice 1 (.artifact ||| .creature)],
  spell (.ite .kicked (pump T (-6) (-6)) (pump T (-2) (-2))) [tgt .creature]]
defcard 106 "Elim Garak, Simple Tailor" "{2}{B}" "Legendary Creature — Cardassian Rogue" 3/3 [.menace, dilemma (drain 2)]
defcard 107 "Fugitive Listener" "{2}{B}" "Creature — El-Aurian Scout" 3/1 [etb (.discard .opponents 1)]
defcard 108 "Gabriel Lorca, Mirror Menace" "{4}{B}" "Legendary Creature — Human Rogue Officer" 5/4 [.menace,
  .triggered { event := .does .you .faceDilemma, zones := [.graveyard]
               body := Body.of (.mayPay .you [.mana (mana! "{B}")] (.toHand me) .skip) }]
defcard 109 "General Chang, Cold Warrior" "{B}" "Legendary Creature — Klingon Warrior Officer" 1/2 [
  act [.mana (mana! "{1}"), .sacrifice 1 .creature] (grow (field (.tribe .klingon &&& .yours)))]
defcard 110 "Georgiou, Terran Emperor" "{4}{B}{B}" "Legendary Creature — Human Rogue Noble" 4/6 [static (.player .you .survivesNoLife),
  atYour .endStep (.loseLife .you 3 >> .draw .you 1 >> .whenC (.cmp (.life .you) .le 0) (make 10 officer11))]
defcard 111 "A Good Day to Die" "{B}" "Instant" [
  spell (pump T 2 0 >> .delayed (.dies (.is (.target 0))) (Body.of (.draw .you 1)) true .endOfTurn) [tgt .creature]]
defcard 112 "Grand Nagus Zek" "{2}{B}" "Legendary Creature — Ferengi Noble" 1/1 [
  selfGets (countField (.subtype (.artifact .treasure) &&& .yours)) (countField (.subtype (.artifact .treasure) &&& .yours)),
  whenever (.dies (.other &&& .creature)) (make 1 treasure) (perTurn := some 1)]
defcard 113 "Gul Dukat, Colonial Prefect" "{4}{B}{B}{B}" "Legendary Creature — Cardassian Rogue" 6/6 [.menace,
  whenever (.begins .endStep .each)
    (.eachPlayer .opponents (.loseLife .current (.thisTurn .lifeLost .current)) >> .gainLife .you .thatMuch)]
defcard 114 "He's Dead, Jim" "{3}{B}" "Instant" [spell (.destroy T >> surveil 1) [tgt .creature]]
defcard 115 "Hive Mind Coprocessor" "{4}{B}" "Artifact Creature — Borg" 4/4 [
  machinesHit (.mayPay .you [.life 1] (.draw .you 1) .skip)]
defcard 116 "Impossible Choice" "{2}{B}" "Instant" [
  spellModes [mode (.destroy T >> .create (.controller (.target 0)) 2 officer11) [tgt .creature],
    mode (.draw .you 2 >> .loseLife .each 2)]]
defcard 117 "In the Pale Moonlight" "{3}{B}{B}" "Enchantment — Saga" [
  chapter [1] (.sacrifice .opponents 1 (.nontoken &&& .creature)), chapter [2] (Act.investigate 1),
  chapter [3] (.mayPay .you [.sacrifice 1 (.artifact ||| .creature)] (make 2 romulan22) .skip)]
defcard 118 "Kai Winn, Faithless Leader" "{1}{B}" "Legendary Creature — Bajoran Cleric" 3/1 [
  static (.replacement (.asEnters (.nameOf .nonland))),
  whenever (.either (.casts .opponents .chosenName) (.does .opponents .activate .chosenName)) (.loseLife .event 3)]
defcard 119 "Khan, Vengeful Heart" "{2}{B}{B}" "Legendary Creature — Human Warrior" 5/3 [
  etb (.mayPay .you [.sacrifice 1 (.other &&& (.creature ||| .artifact))] (.draw .you 2) .skip),
  staticIn [.exile] (.permission { zone := .exile })]
defcard 120 "Obsidian Order Operative" "{3}{B}" "Creature — Cardassian Officer Spy" 2/5 [dilemma (drain 1)]
defcard 121 "Organic Avulsion Unit" "{2}{B}" "Artifact Creature — Borg" 2/3 [
  act [.mana (mana! "{2}")] (gain (field machines) [.has .menace])]
defcard 122 "Overflow Submatrix" "{2}{B}" "Artifact Creature — Borg" 3/3 [
  static (.permission { zone := .graveyard, filter := .owned &&& .artifact &&& .creature, oncePerTurn := true
                        cond := .yourTurn, counters := [(.finality, 1)] })]
defcard 123 "Pattern Buffer Preservation" "{1}{B}" "Sorcery" [
  spell (.lookAt (.top .you 2) >> .note 0 >> .chooseObjects .you .library (.is (.noted 0)) 1 1 >> .toHand it >>
    .toGraveyard leftover), beamUp (mana! "{1}{B}")]
defcard 124 "Relentless Drednok" "{B}" "Artifact Creature — Robot" 1/1 [.lifelink,
  .activated { cost := [.mana (mana! "{2}{B}"), .exileSelf], zone := .graveyard
               body := Body.of (.draw .you 1 >> .loseLife .you 1) }]
defcard 125 "Resistance Is Futile" "{1}{B}" "Sorcery" [
  spellModes [mode (.destroy T) [tgt (.creature &&& ~~~.artifact)],
    mode (.toBattlefield T) [ECL.fromYard (.artifact &&& .creature &&& .mvLE 3)]]]
defcard 126 "Rogue Artificial Intelligence" "{4}{B}{B}" "Artifact Creature — Construct" 6/5 [
  wheneverModes (.enters .self) [mode (.gainLife .you 3), mode (surveil 2)], .cycling (mana! "{2}") .basicLand]
defcard 127 "Salt Vampire" "{1}{B}" "Creature — Vampire Shapeshifter" 2/2 [.lifelink,
  etb (lookAtHand >> .chooseObjects .you .hand (.nonland &&& .ownedBy (.target 0)) 0 1 >>
    .whenC (.cmp .thatMuch .ge 1) (.as (.target 0) (.exile it >> .draw .you 1))) [tgtOpponent]]
defcard 128 "Sela, Tal Shiar Paradox" "{3}{B}" "Legendary Creature — Romulan Human Rogue" 3/3 [
  attacks (.exile T) [tgtIn .graveyard .any 0 1],
  whenever (.oneOrMore (.goes .owned (some .graveyard) none)) (make 1 romulan22 true)]
defcard 129 "Storied Veteran" "{B}" "Creature — Klingon Advisor" 2/1 [selfHas [.quality .cantBlock],
  staticIn [.graveyard] (.permission { zone := .graveyard, tag := "from the graveyard" }),
  entersWith 1 .finality (cond := .paid "from the graveyard")]
defcard 130 "Stray from History" "{2}{B}" "Sorcery" [
  spellModes [mode (.toHand T) [tgtIn .graveyard (.owned &&& (.creature ||| spacecraft)) 1 2],
    mode (.revealHand (.target 0) >> .chooseObjects .you .hand (.nonland &&& .ownedBy (.target 0)) 1 1 >> .exile it)
      [tgtOpponent]]]
defcard 131 "Tal Shiar Operative" "{1}{B}" "Creature — Romulan Officer Spy" 2/2 [
  wheneverModes (.attacks .self) [mode (gain T [.has .deathtouch]) [tgt .mine], mode (surveil 1)]]
defcard 132 "Tell Me What You See" "{1}{B}" "Enchantment" [
  etb (.choose (.target 0) "you draw a card" (.draw .you 1)
    "they lose 4 life" (.loseLife (.target 0) 4 >> surveil 1)) [tgtOpponent],
  dilemma (.may (.toHand me))]
defcard 133 "Tenacious Drone" "{1}{B}" "Artifact Creature — Borg" 2/1 [dies (make 1 borg11)]
defcard 134 "Test of Loyalty" "{B}" "Sorcery" [
  spellModes [mode (.exile T >> .draw .you 1) [tgtIn .graveyard .any], mode (.toHand T) [ECL.fromYard .creature]]]
defcard 135 "U.S.S. Reliant, From Hell's Heart" "{2}{B}{B}" "Legendary Artifact — Spacecraft" ([
  whenever (.either (.enters .self) (.dealsDamage .self none (some .each) (some true)))
    (.toBattlefield T (counters := [(.finality, 1)])) [ECL.fromYard (.creature &&& .mvLE 4)]] ++ ship 10 4 3)
defcard 136 "Vengeance Mission" "{2}{B}" "Enchantment" [
  whenever (.dies .creature) (.putCounters me quest 1 >> .loseLife (.target 0) (.ite (quests 7) 2 1)) [tgtOpponent]]

end MTG.Cards.TRK
