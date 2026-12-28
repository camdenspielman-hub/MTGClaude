import MTG.Cards.Registry
import MTG.Cards.HOB.Tokens

/-! # The Hobbit: blue cards -/

namespace MTG.Cards.HOB
open Filter Ability

defcard 32 "Bilbo, Luckwearer" "{1}{U}" "Legendary Creature — Halfling Rogue" 1/1 [selfHas [.quality .cantBeBlocked],
  hitsPlayer loot]
  adventure "Burglar's Plot" "{4}{U}" "Sorcery — Adventure" [
    spell (.exchangeControl .target .target) [{ tgt .nonland 2 2 with sharingCardType := true }]]
defcard 33 "Bilbo, Thief in the Night" "{1}{U}" "Legendary Creature — Halfling Rogue" 2/2 [
  static (.spellCost .you (~~~.cameFrom .hand) (.less 1)),
  attacks (.castFree (.all .graveyard .owned) 1 { cost := .normal, filter := .artifact ||| .instantOrSorcery } >>
    .shield (.only it .instantOrSorcery) (.goesElsewhere .self (some .stack) .graveyard .exile .top) .forever)]
defcard 34 "Bilbo Baggins, Burglar" "{2}{U}" "Legendary Creature — Halfling Rogue" 2/1 [etb (.draw .you 1)]
  adventure "Take a Glance" "{U}" "Sorcery — Adventure" [spell (.scry 2)]
defcard 35 "Confusticate and Bebother" "{2}{U}" "Instant" [spellModes [
  mode (.mayPay (.controller .target) [.mana (mana! "{4}")] .skip (.counterSpell T)) [tgtSpell],
  mode (.draw .you 2 >> .discard .you 1)]]
defcard 36 "Elrond, Moon-Reader" "{2}{U}" "Legendary Creature — Elf Noble" 3/3 [
  whenever (.does .you .activate (.creature &&& .inZone .battlefield)) (.draw .you 1) (perTurn := some 1),
  act [.mana (mana! "{5}{U}{U}")] (exileForAWhile T) [upTo 2 (.nonland &&& .yours &&& .other)]]
defcard 37 "Elven Raft-Steerer" "{2}{U}" "Creature — Elf Pilot" 3/2 [
  wheneverModes (.enters (.land &&& .yours)) [mode (.tap T) [tgt .enemy], mode (.untap T) [tgt .mine]]]
defcard 38 "Elvenking's Harper" "{1}{U}" "Creature — Elf Bard" 2/2 [
  act [.mana (mana! "{4}{U}")] (gain T [.quality .cantBeBlocked]) [tgt .creature]]
defcard 39 "Enchanted River's Grasp" "{2}{U}" "Enchantment — Aura" [.enchant .creature,
  etb (.tap (.ref .attached) >> .takeCounters (.ref .attached)),
  attachedHas [.loseAllAbilities, .quality .staysTapped]]
defcard 40 "Fateful Discovery" "{3}{U}{U}" "Enchantment" [whenever (.enters (.artifact &&& .yours)) (.draw .you 1)]
defcard 41 "Gandalf, Wandering Wizard" "{4}{U}" "Legendary Creature — Avatar Wizard" 4/5 [.ward [.mana (mana! "{3}")],
  act [.mana (mana! "{6}")] (.toLibrary me .shuffled >> .draw (.owner .self) 3)]
defcard 42 "Great Gilded Boat" "{2}{U}" "Artifact — Vehicle" 4/4 [whenever youAttack Act.recruit, .crew 2]
defcard 43 "Lakeshore Apothecary" "{1}{U}" "Creature — Human Cleric" 1/2 [.vigilance,
  whenever (.draws .you) (grow me) (given := secondDraw)]
defcard 44 "Lake-town Mariners" "{4}{U}{U}" "Creature — Human Citizen" 6/5 [.vigilance, .ward [.mana (mana! "{2}")]]
  adventure "Gone Fishing" "{3}{U}" "Instant — Adventure" [
    spell (.exile T >> .toBattlefield it) [tgt ((.creature ||| .land) &&& .yours) 2 2]]
defcard 45 "Long Lake Nuisance" "{3}{U}" "Creature — Bird" 3/1 [.flying, etb Act.recruit]
defcard 46 "The Lord of the Eagles" "{7}{U}{U}" "Legendary Creature — Bird Noble" 8/8 [.flash,
  costsLess (.total .power (field (.mine &&& .flying))), .flying]
defcard 47 "Master's Councillors" "{1}{U}" "Creature — Human Advisor" 1/3 [.vigilance, selfGets (2 * fullYards) 0,
  whenever (.draws .you) (.mill .target 3) [tgtPlayer] (given := secondDraw)]
defcard 48 "Mirkwood Meditator" "{2}{U}" "Creature — Elf Druid" 2/4 [
  landfall (.may (gain me [.setPT (some 4) (some 2)]))]
defcard 49 "Most Decrepit Old Bird" "{U}" "Creature — Bird" 1/1 [.flying, selfGets 1 1 [] threshold]
  adventure "Speak Secrets" "{1}{U}" "Sorcery — Adventure" [
    spell (.mill .you 4 >> .oneOf (.only it .instantOrSorcery) >> .toHand it)]
defcard 50 "Old Fat Spider Can't See Me" "{2}{U}" "Enchantment — Saga" [
  chapter [1] (.modify T [.has .hexproof] .whileSourceRemains) [tgt .mine],
  chapter [2] (.replace (.damage (.is .target) (some .any) (some .each) none .prevent) .whileSourceRemains)
    [upTo 1 .creature],
  chapter [3, 4] (.draw .you 1)]
defcard 51 "Plunder the Trollshaws" "{1}{U}" "Instant" [spell (.draw .you (.ite castFromYard 2 1)),
  .flashback [.mana (mana! "{3}{U}")]]
defcard 52 "Ravenhill Flock" "{3}{U}" "Creature — Bird" 1/2 [.flying, whenever (.draws .you) (grow me)]
defcard 53 "Riddles in the Dark" "{2}{U}" "Instant" [spell (.piles 4)]
defcard 54 "Roll-Roll-Roll-Roll" "{2}{U}" "Enchantment — Saga" [
  chapter [1, 2, 3, 4] (exileForAWhile T) [upTo 1 ((.creature ||| .land) &&& .yours)]]
defcard 55 "Sound the Trumpets" "{1}{U}{U}" "Instant" [
  spell (.ite (.isA .target (.mvLE 2)) (.counterSpell T >> Act.recruit) (.counterSpell T)) [tgtSpell]]
defcard 56 "Thranduil's Decree" "{4}{U}{U}" "Instant" [
  spell (.ite (.isA .target .permanentCard)
    (.counterSpell T .exile >> .mayPlay it { zone := .exile, cost := .free } .forever) (.counterSpell T)) [tgtSpell]]
-- even drawing no cards counts as having done it (118.12)
defcard 57 "Uncover the Moon-Letters" "{3}{U}" "Enchantment" [
  whenever (.casts .you .noncreature) (.ite (.cmp .eventAmount .ge 1)
    (.mayDo .you (.draw .you .eventAmount) (.discard .you 2) .skip) (.may (.discard .you 2)))]
defcard 58 "Uneasy Partings" "{3}{U}" "Instant" [
  costsLess 1 (.isA .self (.targeting (.creature &&& .attacking &&& .nontoken))),
  spell (.toLibrary T .ownersChoice) [tgt .creature]]
defcard 59 "Wizard's Staff" "{1}{U}" "Artifact — Equipment" [attachedHas [.has .prowess],
  static (.extraTrigger none (.is .attached)), .equip (mana! "{1}") (.tribe .wizard), .equip (mana! "{3}")]

end MTG.Cards.HOB
