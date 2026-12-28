import MTG.Cards.Registry
import MTG.Cards.FDN.ExtraWUB
import MTG.Cards.HOB.Tokens

/-! # The Hobbit: black cards -/

namespace MTG.Cards.HOB
open Filter Ability
open ECL (alsoPay fromYard)
open FDN (exileIfItDies)

defcard 60 "Along the Crooked Way" "{2}{B}" "Enchantment" [etb (.toHand T) [fromYard .creature],
  whenever (.goes (.creature &&& .owned) (some .graveyard) none) (goblins 1),
  act [.mana (mana! "{1}{B}")] (gain (field ((.tribe .goblin ||| .tribe .orc) &&& .yours)) [.has .menace])]
defcard 61 "Azog, Moria's Ruin" "{2}{B}" "Legendary Creature — Goblin Soldier" 1/3 [
  etb (.destroy T >> .as (.controller .target) (goblins (.stat .power .target)) >>
    .whenC (.isA .target .yours) (.draw .you 1)) [upTo 1 (.creature &&& .other)]]
defcard 62 "Bilbo's Deadly Slice" "{1}{B}{B}" "Instant" [spell (.destroy T) [tgt .creature]]
defcard 63 "Crude Bent Blade" "{2}{B}" "Artifact — Equipment" [etb (.sacrifice .target 1 .creature) [tgtOpponent],
  attachedGets 2 1, .equip (mana! "{2}")]
defcard 64 "Desolation Prowler" "{1}{B}" "Creature — Wolf" 2/2 [
  .activated { cost := [.life 2], perTurn := some 1, body := Body.of (pump me 2 2) }]
defcard 65 "Down, Down to Goblin-town" "{2}{B}" "Enchantment — Saga" [
  chapter [1] (.revealHand .target >> .discard .target 1 .nonland .youChoose) [tgtOpponent],
  chapter [2] (goblins 1), chapter [3, 4] (.loseLife .target 1 >> .gainLife .you 1) [tgtOpponent]]
defcard 66 "Dreaded Bat-Cloud" "{4}{B}" "Creature — Bat" 4/2 [costsLess 3 .creatureDiedThisTurn, .flying, .deathtouch]
defcard 67 "Front Porch Sentries" "{1}{B}" "Creature — Goblin Soldier" 2/2 [dies (pump T (-1) (-1)) [tgt .enemy]]
defcard 68 "Gathering of Darkness" "{3}{B}" "Sorcery" [spell (.toHand T >> goblins 3) [fromYard .creature 0]]
defcard 69 "Gnashing of Teeth" "{1}{B}{B}" "Sorcery" [spellModes [
  mode (pump T (-5) (-5) >> exileIfItDies T) [tgt .creature],
  mode (pump (field (.creature &&& .controlledBy .target)) (-1) (-1)) [tgtPlayer]]]
defcard 70 "Gollum, Riddle Master" "{1}{B}" "Legendary Creature — Halfling Horror" 3/1 [
  static (.replacement (.asEnters (.word ["odd", "even"]))),
  let n : Amount := .stat .manaValue .event
  let odd : Cond := .cmp (.half true n) .ne (.half false n)
  .triggered { event := .casts .opponents .any
               whenever := (.chosenWord "odd" &&& odd) ||| (.chosenWord "even" &&& ~~~odd)
               body := { modal := true, unchosenOnly := true
                         modes := [mode (grow me), mode (drain 2), mode (.draw .you 1)] } }]
defcard 71 "Gollum, Silent Slinker" "{3}{B}" "Legendary Creature — Halfling Horror" 4/3 [.menace]
  adventure "Meager Meal" "{B}" "Sorcery — Adventure" [
    spell (grow T >> .gainLife (.target 1) 2) [upTo 1 .creature, tgtPlayer]]
defcard 72 "Gollum the Abandoned" "{1}{B}" "Legendary Creature — Halfling Horror" 2/2 [selfHas [.quality .cantBlock],
  etb (.exile T >> .loseLife .opponents 2) [{ zone := .graveyard, filter := some (.ownedBy .opponents), lo := 0 }],
  .activated { cost := [.mana (mana! "{2}"), .sacrifice 1 (.artifact ||| .creature)], zone := .graveyard
               sorcerySpeed := true, body := Body.of (.toHand me) }]
defcard 73 "Great Fierce Bee" "{2}{B}" "Creature — Insect" 2/2 [.flying,
  whenever (.oneOrMore (.dies (.creature &&& .other))) (.scry 1)]
defcard 74 "Great Ugly-Looking Goblin" "{5}{B}" "Creature — Goblin Soldier" 4/4 [
  teamHas (.mine &&& .withP1P1) [.has .menace]]
  adventure "Clap! Snap!" "{1}{B}" "Sorcery — Adventure" [spell (goblins 2)]
defcard 75 "Head of the Hunt" "{2}{B}{B}" "Creature — Wolf" 4/3 [.flash,
  static (.replacement (.andThen (.goesElsewhere .enemy (some .battlefield) .graveyard .exile .top)
    (.whenYouDo (Body.of (make 1 wolf22)))))]
defcard 76 "Inside Information" "{X}{B}{B}" "Sorcery" [spell (.exileTop .target .x >>
  .mayPlay it { playIt with cost := .alternative [.life (.stat .manaValue .self)] } .endOfTurn) [tgtOpponent]]
defcard 77 "The Master of Lake-town" "{1}{B}{B}" "Legendary Creature — Human Advisor" 3/2 [.deathtouch,
  whenever (.losesLife .each) (.mill .event .eventAmount), dies (.draw .you fullYards)]
defcard 78 "Nighthowl Pursuer" "{B}" "Creature — Wolf" 1/1 [.menace, attacks (pump me 2 2) (given := ferocious)]
defcard 79 "Rage into the Valley" "{2}{B}" "Sorcery" [spell (.draw .you 1 >> .loseLife .you 1 >> goblins 2)]
defcard 80 "Ravening Warg" "{1}{B}" "Creature — Wolf" 2/2 [.deathtouch, attacks (.gainLife .you 2) (given := ferocious)]
defcard 81 "Reverent Howl" "{2}{B}" "Instant" [spellModes [
  mode (.draw .target 2 >> .loseLife .target 2) [tgtPlayer], mode (pump T 2 2 [.has .lifelink]) [tgt .creature]]]
defcard 82 "Rhovanion Rampager" "{2}{B}" "Creature — Wolf" 3/2 [
  attacks (.mayDo .you (.sacrifice .you 1 (.creature &&& .other)) (grow me (.stat .power .it)) .skip),
  dies (goblins (.stat .power .self))]
defcard 83 "The Sackville-Bagginses" "{1}{B}" "Legendary Creature — Halfling Citizen" 2/2 [
  etb (.mayDo .you (.sacrifice .you 1 ((.creature ||| .artifact) &&& .other)) (.draw .you 1 >> make 1 treasure) .skip),
  whenever (.sacrifices .you .token) (.loseLife .target 1) [tgtOpponent]]
defcard 84 "Stir Up Trouble" "{B}" "Sorcery" [
  alsoPay (.either (.sacrifice 1 (.artifact ||| .creature)) (.mana (mana! "{4}"))),
  spell (.destroy T) [tgt .creature]]
defcard 85 "Stony-Voiced Goblins" "{1}{B}" "Creature — Goblin Bard" 1/1 [etb (.discard .opponents 1)]
defcard 86 "Supper for Spiders" "{1}{B}" "Instant" [spell (.toBattlefield
  (.all .graveyard (.creature &&& .ownedBy .opponents &&& .arrivedThisTurn &&& .cameFrom .battlefield))
  (underYou := true) (mods := [.setTypes [.artifact], .setSubtypes [.artifact .food],
    .addAbility (act [.mana (mana! "{2}"), .tap, .sacrificeSelf] (.gainLife .you 3))]))]

end MTG.Cards.HOB
