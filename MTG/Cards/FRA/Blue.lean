import MTG.Cards.Registry
import MTG.Cards.FDN.ExtraWUB
import MTG.Cards.FRA.Tokens

/-! # Reality Fracture: blue cards -/

namespace MTG.Cards.FRA
open Filter Ability

defcard 25 "Countersculpt" "{U}{U}" "Instant" [alsoPay (.either (.behold isJace) (.mana (mana! "{1}"))),
  spell (.counterSpell T >> Act.empowerJace 1) [tgtSpell]]
defcard 26 "Cruel Calculations" "{2}{U}" "Sorcery" [
  spell (.draw .you (.happened (.goes (.ownedBy (.target 0)) (some .library) (some .graveyard)))) [tgtPlayer]]
defcard 27 "Cryotheory Adept" "{1}{U}" "Creature — Human Wizard" 2/1 [.prowess,
  fromGrave (mana! "{3}{U}") (.tap T >> .putCounters T .stun 1) [tgt .creature] (sorcerySpeed := true)]
defcard 28 "Diviner of Victory" "{U}" "Creature — Dwarf Wizard" 1/1 [prepared, whenever scriesOrSurveils (pump me 1 1)]
  prepare "Unwind History" "{1}{U}" "Sorcery" [spell (.toHand T >> surveil 1) [tgt (.enemy &&& .mvLE 3)]]
defcard 29 "Divining Duelist" "{2}{U}" "Creature — Merfolk Wizard" 3/2 [.flash,
  wheneverModes (.enters .self) [mode (.tap T) [tgt .creature], mode (.untap T) [tgt .creature], mode loot]]
defcard 30 "Icy Reception" "{1}{U}" "Instant" [
  spellModes [mode (.mayPay (.controller (.target 0)) [.mana (mana! "{3}")] .skip (.counterSpell T))
      [tgtSpell (.creature ||| .legendary)],
    mode (pump T (-5) 0) [tgt .creature]]]
defcard 31 "Infinite Coursework" "{2}{U}" "Enchantment — Aura" [.enchant .creature,
  etb (.tap (.ref .attached) >> .undesignate (.ref .attached) "prepared"),
  attachedHas [.loseAllAbilities, .quality .staysTapped]]
defcard 32 "Jace's Machinations" "{2}{U}" "Instant" [
  spell (.playerGets .you (.loyaltyAnyTime (isJace &&& .yours)) .endOfTurn >> Act.empowerJace 8)]
defcard 33 "Mindseeker Oculus" "{2}{U}" "Creature — Homunculus" 2/1 [etb (Act.empowerJace 4)]
defcard 34 "Perfected Theory" "{U}" "Instant" [
  spellModes [mode (gain T [.setPT (some 1) (some 1)]) [tgt .creature],
    mode (gain T [.setPT (some 4) (some 5)]) [tgt .creature]]]
defcard 35 "Plan for All Outcomes" "{3}{U}" "Enchantment" [
  etb (.toLibrary T .ownersChoice) [upTo 1 (.nonland &&& .other)],
  whenever (.casts .you .noncreature) (Act.empowerJace 1) (given := .cmp (.happened (.casts .you .noncreature)) .eq 1)]
defcard 36 "Precise Redaction" "{1}{U}" "Instant" [spell (.counterSpell T) [tgtSpell (.color .white ||| .color .black)]]
defcard 37 "Protege's Awakening" "{3}{U}" "Sorcery" [spell (Act.empowerJace 6 >> .draw .you 1)]
defcard 38 "Seasoned Cryomancer" "{1}{U}{U}" "Creature — Human Wizard" 2/2 [
  etb (.draw .you 2 >> .discard .you 2 >> .note 1 >>
    .whenC (.cmp (.count (.only (.ref (.noted 1)) .nonland)) .ge 1)
      (.whenYouDo (Body.of (.tap T >> .putCounters T .stun 1)
        [upTo (.count (.only (.ref (.noted 1)) .nonland)) .creature]))),
  fromGrave (mana! "{3}{U}{U}") (.draw .you 2)]
defcard 39 "Semester Foreseer" "{3}{U}" "Creature — Human Wizard" 3/4 [prepared, etb (surveil 1)]
  prepare "Peer Review" "{2}{W/U}" "Sorcery" peerReview
defcard 40 "Sphinx of False Conclusions" "{2}{U}{U}" "Creature — Sphinx Illusion" 4/2 [.flash, .flying, attacks loot,
  dies (.createCopy .you 1 .event) (cond := .isA .event .nontoken)]
defcard 41 "Sphinx's Approach" "{1}{U}{U}" "Instant" [
  spell (.draw .you 2 >> .mayPay .you [.exileSelf, .exileFrom .graveyard 4 (.named "Sphinx's Approach")]
    (.search .you (.creature &&& .tribe .sphinx) 1 .battlefield) .skip),
  static .anyNumberInDeck]
defcard 42 "Surveillance Phantasm" "{1}{U}" "Creature — Bird Illusion" 2/3 [.defender, .flying, .vigilance,
  selfHas [.quality .attacksDespiteDefender] lookedAhead, act [.mana (mana! "{3}{U}")] (surveil 1)]
defcard 43 "The Theorist, Jace Beleren" "{2}{U}{U}" "Legendary Planeswalker — Jace" loyalty 3 [
  whenever (.begins .draw .opponents) (.draw .you 1), loyalty 1 (make 1 illusion11),
  loyalty (-2) (.toHand T) [eachOpp (.artifact ||| .creature)],
  loyalty (-6) (.draw .you 3 >> grow (field .mine) (.count (.all .hand .owned)))]
defcard 44 "Theorist's Proxy" "{1}{U}" "Creature — Illusion" 0/3 [.flash, etb (Act.empowerJace 3),
  act [.mana (mana! "{U}"), .sacrificeSelf] (.nextSpell .any [.quality .cantBeCountered] .endOfTurn)]
defcard 45 "Undulating Witness" "{4}{U}" "Creature — Serpent" 3/5 [.flying,
  act [.mana (mana! "{2}")] (pump me 1 (-1)), basicLandcycling2]
reprint 46 "Unsummon"
defcard 47 "Variable Chaser" "{2}{U}" "Creature — Human Wizard" 2/3 [.flying, .prowess, prepared]
  prepare "Arc of Fortune" "{2}{U}" "Sorcery" [spell (.eachMay .each (.discardHand .current >> .draw .current 7))]
defcard 211 "Arni, Humble Scribe" "{2}{U}" "Legendary Creature — Human Wizard" 3/2 [
  whenever (.enters (.mine &&& .nontoken &&& .other)) (.untap me), act [.tap] loot]
defcard 212 "Chandra, Chill of Compliance" "{1}{U}{U}" "Legendary Planeswalker — Chandra" loyalty 3 [
  loyalty 1 (surveilPick (.noncreature &&& .nonland)),
  loyalty 1 (.addMana (.exactly [.color .blue]) { onlyCast := some .noncreature }),
  act [.loyaltyMinusX] (.tap T >> .putCounters T .stun .x) [tgt (.artifact ||| .creature)],
  loyalty (-6) (.emblem .you [whenever (.casts .you .any) (.draw .you 1)])]
defcard 213 "Fblthp, Impossibly Lost" "{1}{U}" "Legendary Creature — Homunculus" 1/1 [
  whenever (.oneOrMore (.dealsDamage .any none (some .opponents) (some true)))
    (.draw .you 2 >> .whenC (.cmp (.count (.all .library .owned)) .eq 0) (.winGame .you) >> .toLibrary me .shuffled)
    (given := .yourTurn)]
defcard 214 "Geist of Saint Thalia" "{1}{U}" "Legendary Creature — Spirit Cleric" 1/2 [.flying,
  static (.spellCost .you .noncreature (.less 1))]
defcard 215 "Hapatra, the Desert Frost" "{3}{U}" "Legendary Creature — Human Wizard" 4/3 [
  etb (.tap T >> .putCounters T .stun 1) [eachOpp .creature], act [.mana (mana! "{2}{U}")] (.untap T) [tgt .creature]]
defcard 216 "Jace, Reality Sculptor" "{3}{U}{U}" "Legendary Planeswalker — Jace" loyalty 5 [
  loyalty 1 (Act.empowerJace (countField (landType .island &&& .yours))),
  loyalty (-3) (.delayed (.attacks (.attackingSide .you)) (Body.of (pump (.ref .event) (-5) 0))
    (once := false) .untilYourNextTurn),
  .activated { cost := [.loyalty 0], cond := .cmp (.total .loyalty (field (isJace &&& .yours))) .ge 25
               body := Body.of (.eachPlayer .opponents
                 (.exile (.top .current (.count (.all .library (.ownedBy .current)) - 1)))) }]
defcard 217 "Lyra, Tolarian Archangel" "{1}{U}{U}" "Legendary Creature — Angel Wizard" 3/3 [.flying,
  whenever (.begins .endStep .each) (make 1 angel33) (cond := .cmp (.thisTurn .cardsDrawn .you) .ge 3),
  act [.mana (mana! "{3}{U}{U}")] (.delayed (.dealsDamage .self none (some .each) (some true))
    (Body.of (.draw .you 2)) (once := false) .endOfTurn)]
defcard 218 "Proft, Consulting Detective" "{1}{U}" "Legendary Creature — Human Detective" 2/2 [
  whenever scriesOrSurveils (.mayPay .you [.mana (mana! "{2}")] (grow me >> .draw .you 1) .skip)]
defcard 219 "Ruric Thar, Biomagus" "{4}{U}{U}" "Legendary Creature — Ogre Crab Wizard" 4/6 [.flying, .prowess, .prowess,
  whenever (.becomesTarget .self .opponents) (.draw .you 1)]
defcard 220 "Samut, Tyrant of Naktamun" "{1}{U}" "Legendary Creature — Human Wizard" 2/1 [
  static (.modifyIn .stack (.spell &&& .instantOrSorcery &&& .yours) [.has .splitSecond])]
defcard 221 "Tetsuko Umezawa, Fugitive" "{1}{U}" "Legendary Creature — Human Rogue" 1/3 [
  teamHas (.mine &&& (.powerLE 1 ||| .stat .toughness .le 1)) [.quality .cantBeBlocked]]
defcard 222 "Traxos, Academy Guardian" "{3}{U}" "Legendary Artifact Creature — Dragon Construct" 1/5 [
  costsLess 2 (.cmp (.happened (.casts .you .noncreature)) .ge 1), .flying, .vigilance, .prowess]
defcard 223 "Way of the Cryomancer" "{2}{U}" "Legendary Enchantment" [etb (Act.empowerJace 5),
  walkersCan (-3) (.delayed (.casts .you .instantOrSorcery) (Body.of (.copySpell .event 1)) (d := .endOfTurn))]
defcard 224 "Way of the Mind Sculptor" "{4}{U}" "Legendary Enchantment" [etb (Act.empowerJace 5),
  whenever (.does .you .useLoyalty) (.draw .you 1) (cond := .cmp .eventAmount .ge 2)]
defcard 225 "Yargle, Goliath of Otaria" "{4}{U}" "Legendary Creature — Frog Spirit" 3/9
defcard 226 "Yuriko, Hope from the Shadows" "{U}" "Legendary Creature — Human Ninja" 1/1 [.flash,
  wheneverModes (.enters .self) [mode (pump T (-(countYard .any)) 0) [tgt .creature], mode (surveil 2)]]

end MTG.Cards.FRA
