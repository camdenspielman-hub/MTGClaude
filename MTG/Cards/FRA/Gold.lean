import MTG.Cards.Registry
import MTG.Cards.FRA.Tokens

/-! # Reality Fracture: multicolored cards -/

namespace MTG.Cards.FRA
open Filter Ability

defcard 121 "Aerid Konstrari" "{1}{R}{G}{G}" "Legendary Creature — Elder Sphinx" 5/4 [.flying,
  whenever (.either (.enters .self) (.dies .self)) (make 1 heartwood),
  act [.mana (mana! "{6}")] (make 1 heartwood >> pump me (countField (.artifact &&& .yours)) 0)]
defcard 122 "Avatar of Burgeoning Echoes" "{G}{U}" "Creature — Avatar" 2/3 [landfall (Act.empowerJace 2),
  walkersCan (-10) (grow T (countField (.land &&& .yours))) [tgt .creature]]
defcard 123 "Blessed Ghoul" "{W/B}" "Creature — Zombie Cleric" 1/1 [.lifelink, regrows (mana! "{2}{W/B}")]
defcard 124 "Bloombrute" "{2}{G}{W}" "Creature — Plant Elemental" 4/4 [
  whenever (.gainsLife .you) (.draw .you 1) (perTurn := some 1),
  act [.mana (mana! "{4}{G}{W}")] (gain T [.has .trample, .has .lifelink]) [tgt .creature]]
defcard 125 "Charge the Sanctum" "{2}{R/W}" "Instant" [
  spellModes [mode (pump (field .mine) 2 0), mode (pump T 2 0 [.has .firstStrike] >> grow T) [tgt .creature]]]
defcard 126 "Clash of Elements" "{1}{U}{R}" "Instant" [
  spell (.mayDo (.owner (.target 0)) (.toLibrary T .top) (damageEach (.owner (.target 0)) 2) (.toLibrary T .bottom))
    [tgt .nonland]]
defcard 127 "Craftwork Crusher" "{3}{R}{R}{G}{G}" "Artifact Creature — Boar Construct" 7/5 [.trample,
  .triggered { event := .enters .self, body := {
    modal := true, lo := 2, hi := 2
    modes := [mode (damageTo T 4) [tgt cp], mode (make 1 cadet), mode (.draw .you 1)] } }]
defcard 128 "Denzilore Fatehold" "{1}{W}{U}{U}" "Legendary Creature — Elder Sphinx" 3/4 [.flash, .flying,
  whenever scriesOrSurveils (grow (field .mine))]
defcard 129 "Desperate Futurescribe" "{2}{W}{U}" "Creature — Kor Scout" 3/4 [.flying,
  atYour .beginCombat (.ite lookedAhead (grow T) (pump T 1 1)) [tgt (.mine &&& .other)]]
defcard 130 "Emergency Phytomedic" "{G/W}" "Creature — Dryad Cleric" 1/1 [prepared]
  prepare "Seed Suture" "{G/W}" "Sorcery" seedSuture
defcard 131 "Entrust the Spark" "{3}{G}{U}" "Sorcery" [
  spell (.mayPay .you [.sacrifice 1 .planeswalker] (.search .you .planeswalker 1 .battlefield) .skip)]
defcard 132 "Fatehold Charm" "{W}{U}" "Instant" [
  spellModes [mode (.draw .you 1 >> Act.empowerJace 2), mode (.toHand T) [{ tgt (.creature ||| .spell) with orSpell := true }],
    mode (pump (field .mine) 1 2)]]
defcard 133 "Fatehold Chronologist" "{1}{W/U}" "Creature — Bird Wizard" 1/2 [.flying, prepared]
  prepare "Peer Review" "{2}{W/U}" "Sorcery" peerReview
defcard 134 "Ferocity of the Hunt" "{1}{B/G}" "Enchantment — Aura" [.flash, .enchant .creature,
  attachedGets 1 0 [.has .deathtouch], whenever (.dies (.is .attached)) (.toBattlefield (.ref .eventCard) (tapped := true))]
defcard 135 "Frostbite Pyromental" "{U}{R}{R}" "Creature — Elemental" 4/4 [.trample, .haste,
  hitsPlayer (.draw .you 2), whenever (.begins .endStep .each) (.sacrificeThose me)]
defcard 136 "Grim Repriser" "{B}{R}" "Creature — Zombie Bard" 2/2 [.prowess, returnsIf stung (mana! "{B}{R}")]
defcard 137 "Ingris Stingerquill" "{B}{R}{R}" "Legendary Creature — Elder Sphinx" 1/4 [.flying,
  whenever (.attacks .mine) (.damage .event none (some .opponents) 1),
  act [.mana (mana! "{4}")] (make 1 cadet >> gain (field .mine) [.has .haste])]
defcard 138 "Konstrari Charm" "{R}{G}" "Instant" [
  spellModes [mode (damageTo T 6) [tgt (.creature &&& .flying)], mode (grow T 2 >> gain T [.has .trample]) [tgt .creature],
    mode (.addMana (.exactly [.colorless, .colorless, .colorless]))]]
defcard 139 "Konstrari Improviser" "{1}{R/G}" "Creature — Human Artificer" 2/2 [prepared]
  prepare "Soul Tether" "{2}{R/G}" "Sorcery" soulTether
defcard 140 "Kwia Vigorbloom" "{3}{G}{W}{W}" "Legendary Creature — Elder Sphinx" 6/6 [.flying, .vigilance, .lifelink,
  .ward [.mana (mana! "{2}")], whenever (.gainsLife .you) (make 1 lotus) (perTurn := some 1)]
defcard 141 "Mind Meanderer" "{3}{G}{U}{U}" "Creature — Bird Fish Illusion" 4/4 [.flying,
  selfHas [.has .vigilance] (youControl isJace), etb (.fight .self (.target 0)) [upTo 1 .enemy]]
defcard 142 "Null Summoner" "{2}{U}{B}" "Creature — Human Warlock" 4/2 [
  etb (.revealHand (.target 0) >> .chooseObjects .you .hand (.nonland &&& .ownedBy (.target 0)) 1 1 >> .exile it)
    [tgtOpponent] (cond := .isA .self (.wasCastBy .you)),
  static (.permission { zone := .exile, filter := .exiledWith .self, anyMana := true }) threshold]
defcard 143 "Paradox Shaper" "{1}{U/B}" "Creature — Octopus Wizard" 1/3 [reprepares,
  act [.mana (mana! "{2}")] (.toLibrary T .bottom) [fromYard .any]]
  prepare "Omit Variables" "{U/B}" "Sorcery" omitVariables
defcard 144 "Primal Witchstalker" "{1}{B}{G}" "Creature — Wolf" 2/1 [.menace,
  etb (.mill .you 4 >> .whenC (.cmp .thatMuch .ge 1)
    (.whenYouDo (Body.of (.toBattlefield T (tapped := true)) [fromYard .land])))]
defcard 145 "Proctor of Potential" "{W}{U}" "Creature — Human Cleric" 3/1 [
  whenever (.enters (.self ||| .mine)) (surveil 1), returnsIf lookedAhead (mana! "{W}{U}")]
defcard 146 "Prudent Fateseer" "{1}{W/U}{W/U}" "Creature — Dwarf Wizard" 1/4 [prepared,
  whenever scriesOrSurveils (pump (field .mine) 1 0) (perTurn := some 1)]
  prepare "Peer Review" "{2}{W/U}" "Sorcery" peerReview
defcard 147 "Recursive Recruitment" "{2}{U}{B}" "Sorcery" [
  spell (make 2 cadet >> .whenC (.isA .self (.cameFrom .graveyard)) (grow it (.per 3 (countYard .any)))),
  flashback [.mana (mana! "{6}{U}{B}")]]
defcard 148 "Solarium Sentry" "{G}{W}" "Creature — Cat Soldier" 3/3 [
  whenever (.casts .opponents (.mvLE 2)) (.gainLife .you 2)]
defcard 149 "Solitary Cell" "{R}{W}" "Artifact" [etb (.exileUntilLeaves T) [tgt (.nonland &&& .theirs &&& .mvLE 3)],
  act [.mana (mana! "{1}"), .tap, .discard 1 .legendary] (.draw .you 1)]
defcard 150 "Stingerquill Charm" "{B}{R}" "Instant" [
  spellModes [mode (damageAny 3) [anyTarget], mode (gain T [.has .firstStrike, .has .deathtouch]) [tgt .creature],
    mode (make 1 cadet >> gain it [.has .haste])]]
defcard 151 "Stingerquill Voxmancer" "{B/R}" "Creature — Goblin Sorcerer" 1/2 [reprepares]
  prepare "Vicious Verse" "{B/R}" "Sorcery" viciousVerse
defcard 152 "Stinging Vitriol" "{B}{R}" "Sorcery" [
  spell (damageEach (.target 0) 2 >> .revealHand (.target 0) >> .discard (.target 0) 1 .nonland .youChoose) [tgtOpponent]]
defcard 153 "Tam's Resistance" "{1}{G/U}" "Sorcery" [
  spell (grow T >> gain T [.has .vigilance] >> Act.empowerJace 4) [upTo 1 .creature]]
defcard 154 "Tenured Tethermage" "{1}{R}{G}" "Creature — Human Artificer" 1/1 [
  etb (.mayPay .you [.sacrifice 1 .land] (make 2 heartwood (tapped := true)) .skip),
  act [.tapOthers 2 .artifact] (grow me 2)]
defcard 155 "Theorix Charm" "{U}{B}" "Instant" [
  spellModes [mode (.mayPay (.controller (.target 0)) [.mana (mana! "{2}")] .skip (.counterSpell T)) [tgtSpell .noncreature],
    mode (pump T (-2) (-2)) [tgt .creature], mode (.mill .you 3 >> .draw .you 1)]]
defcard 156 "Theorix Metamage" "{2}{U/B}" "Creature — Shade Wizard" 2/3 [prepared, selfGets 1 0 [.has .flying] threshold]
  prepare "Omit Variables" "{U/B}" "Sorcery" omitVariables
defcard 157 "Twinned Vision" "{1}{U/R}" "Instant" [spell (.draw .you (.ite .wasCastFromHand 1 2)),
  .flashback [.mana (mana! "{1}{U/R}{U/R}"), .discard 1 .any]]
defcard 158 "Twisted Fates" "{2}{W}{W}{B}" "Sorcery" [
  spell (.destroy T >> grow (field (.creature &&& .controlledBy (.target 1)))) [tgt .nonland, tgtPlayer]]
defcard 159 "Uldaros Theorix" "{3}{U}{B}{B}" "Legendary Creature — Elder Sphinx" 5/5 [.flying,
  let kinds := [CardType.artifact, .battle, .creature, .enchantment, .instant, .kindred, .planeswalker, .sorcery]
  etb (.exile ((List.range 8).foldl (fun s i => .union s (.ref (.target i))) (.ref (.target 0))) >>
      .copyCards it 1 >> .castWithin it 6)
    (kinds.map fun t => { fromYard (.nonland &&& .type t) with lo := 0, distinct := true })
    (cond := .isA .self (.wasCastBy .you))]
defcard 160 "Vigorbloom Charm" "{G}{W}" "Instant" [
  spellModes [mode (gain T [.has .hexproof, .has .indestructible]) [tgt .yours], mode (.draw .you 1 >> .gainLife .you 3),
    mode (grow T >> .fight (.target 0) (.target 1)) [tgt .mine, tgt .enemy]]]
defcard 161 "Vigorbloom Vanguard" "{1}{G/W}" "Creature — Troll Druid" 2/2 [prepared,
  teamHas (.mine &&& .withP1P1) [.has .vigilance]]
  prepare "Seed Suture" "{G/W}" "Sorcery" seedSuture
defcard 162 "Vindictive Triumph" "{W}{B}{B}" "Instant" [
  spell (.ite (.isA (.target 0) (.mvLE 3))
    (.exile T >> .toBattlefield it (underYou := true) (tapped := true) >>
      .delayed (.begins .endStep .each) (Body.of (.exile it)))
    (.exile T)) [tgt cp]]
defcard 163 "Warrior's Blades" "{2}{R}{W}" "Artifact — Equipment" [
  etb (damageAny 3 >> .gainLife .you 3) [anyTarget], attachedGets 2 1, equip (mana! "{3}"),
  static (.abilityCost .each .self (some .equip) (.less (.counters .p1p1 .eventTargets)))]
defcard 164 "Whiplash Wordsmith" "{3}{B/R}" "Creature — Vampire Sorcerer" 3/3 [prepared,
  selfHas [.has .flying, .has .haste] stung]
  prepare "Vicious Verse" "{B/R}" "Sorcery" viciousVerse
defcard 165 "Woodwork Prodigy" "{2}{R/G}" "Creature — Cat Druid" 3/3 [reprepares]
  prepare "Soul Tether" "{2}{R/G}" "Sorcery" soulTether
defcard 270 "Edgar, Ancient Bloodlord" "{W}{B}" "Legendary Creature — Vampire Noble" 2/3 [
  whenever (.dies (cp &&& .yours &&& .other)) (.gainLife .you 1),
  act [.mana (mana! "{2}"), .sacrifice 1 (cp &&& .other)] (grow me >> gain me [.has .menace])]
defcard 271 "Hapatra, the Desert Fang" "{2}{B}{B}{G}" "Legendary Creature — Human Cleric" 3/3 [
  etb (.putCounters T .m1m1 (.greatest .manaValue (.all .graveyard .owned))) [eachOpp .creature]]
defcard 272 "Karn, Gilded Guardian" "{2/W}{2/U}{2/B}{2/R}{2/G}" "Legendary Artifact Creature — Golem" 5/5 [
  .vigilance, .trample, etb (.draw .you (.colorsOf (field (.artifact &&& .yours &&& .other))))]
defcard 273 "Kiora of Salt and Sand" "{1}{G}{U}" "Legendary Creature — Merfolk Noble" 2/4 [
  whenever (.playerAttacks .you .any 1) (.untap T >> gain T [.quality .cantBeBlocked]) [tgt (.creature &&& .attacking)]
    (cond := .cmp (.happened (.does .you .useLoyalty)) .ge 1),
  walkersCan (-8) (make 1 leviathan88)]
defcard 274 "Mabel, Valley Hero" "{1}{R}{W}" "Legendary Creature — Mouse Soldier" 1/2 [
  whenever (.enters (.self ||| .mine)) (grow T) [tgt (.creature &&& .arrivedThisTurn)]]
defcard 275 "Saheeli, Jewel of Avishkar" "{2}{U}{R}" "Legendary Creature — Human Artificer" 2/4 [
  teamHas (.tribe .thopter &&& .yours) [.has .haste], whenever (.casts .you .noncreature) (make 1 thopter11)]
defcard 276 "Tam, the Possibility" "{1}{G}{U}" "Legendary Creature — Gorgon Wizard" 2/4 [
  static (.spellCost .you .planeswalker (.less 1)),
  act [.mana (mana! "{W}{U}{B}{R}{G}"), .tap] (.times
    (kindsAmong (PlaneswalkerType.table.map (.subtype <| .planeswalker ·.2)) fun f => countField (walkers &&& f)) .proliferate)]
defcard 277 "Vraska, Soul of Stone" "{U}{R}{W}" "Legendary Creature — Gorgon Wizard" 3/3 [
  teamHas (.artifact &&& .mine) [.has .vigilance], whenever (.casts .you .noncreature) (make 1 sculpture)]
defcard 278 "Vraska, the Cutting Glare" "{B}{B}{G}" "Legendary Creature — Gorgon Assassin" 4/4 [.deathtouch,
  etb (.destroy T >> .create (.controller (.target 0)) 1 treasure) [tgt .theirs] (cond := youControl .land 6)]

end MTG.Cards.FRA
