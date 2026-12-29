import MTG.Cards.Registry
import MTG.Cards.MSH.Tokens

/-! # Marvel Super Heroes: white cards -/

namespace MTG.Cards.MSH
open Filter Ability

defcard 1 "Agent 13, Sharon Carter" "{2}{W}" "Legendary Creature — Human Spy Hero" 3/2 [
  whenever (.attacksAlone .mine) Act.investigate]
defcard 2 "Agent Maria Hill" "{W}" "Legendary Creature — Human Spy Hero" 2/1 [
  whenever (.does .each .teamwork .self) (grow me >> .draw .you 1)]
defcard 3 "Agent of Atlas" "{1}{W}" "Creature — Human Spy Hero" 2/2 [.prowess]
defcard 4 "Agent Phil Coulson" "{1}{W}" "Legendary Creature — Human Spy Hero" 2/2 [.vigilance,
  act [.tap] (grow (field (hero &&& .yours &&& .other)))]
defcard 5 "Agents of S.H.I.E.L.D." "{2}{W}" "Creature — Human Spy Hero" 2/4 [
  whenever (.attacksAlone .mine) (pump (.ref .event) 1 1)]
defcard 6 "Avengers Assemble!" "{4}{W}" "Enchantment" [.flash, teamGets (hero &&& .yours) 2 2,
  whenever (.begins .endStep .each) (.draw .you 1)
    (cond := .cmp (.attackedWith .you .hero) .ge 1 ||| .cmp (.happened (.enters (hero &&& .yours))) .ge 1)]
defcard 7 "Borough Backup" "{4}{W}" "Sorcery" [spell (make 2 hero32), basicLandcycling]
defcard 8 "Brave Brawler" "{1}{W}" "Creature — Human Warrior Hero" 2/1 [.lifelink,
  powers (mana! "{4}{W}") (grow me 2)]
defcard 9 "Captain America, Super-Soldier" "{1}{W}{W}" "Legendary Creature — Human Soldier Hero" 3/2 [
  .firstStrike, entersWith 1 .shield,
  let shielded : Cond := .isA .self (.counter .shield)
  static (.player .you .hexproof) shielded,
  let shielded : Cond := .isA .self (.counter .shield)
  teamHas (hero &&& .yours &&& .other) [.has .hexproof] shielded]
defcard 10 "Captain America, Wings of Freedom" "{2}{W}" "Legendary Creature — Human Soldier Hero" 3/1 [
  .flying, .firstStrike, ward1,
  let x := .stat .toughness .self
  attacks (pump (field (hero &&& .yours &&& .other)) x x)]
defcard 11 "Captain Marvel, Earth's Protector" "{3}{W}{W}" "Legendary Creature — Human Kree Hero" 5/4 [
  .flash, .flying, .lifelink,
  powers (mana! "{5}{W}{W}") (grow me >> .putCounters me (.keyword .indestructible) 1)]
defcard 12 "Captain Mar-Vell, Space-Born" "{4}{W}" "Legendary Creature — Kree Soldier Hero" 4/4 [
  .flying, .vigilance,
  static (.player .you (.flashFor .any)) (.cmp (.thisTurn .spellsCast .opponents) .ge 1)]
defcard 13 "Colleen Wing, Street Samurai" "{1}{W}" "Legendary Creature — Human Samurai Hero" 2/2 [
  whenever castsAtMine (grow me >> .scry 1)]
defcard 14 "Crowd of True Believers" "{W}" "Creature — Human Citizen" 1/2 [
  act [.tap] (pump T 1 0 >> .gainLife .you 1) [tgt (.mine &&& aloneInCombat)]]
defcard 15 "Helicarrier Strike" "{W}" "Instant" [teamwork 2,
  spell (damageTo T (.ite team 4 2)) [tgt (.creature &&& (.attacking ||| .blocking))]]
defcard 16 "Hero in Training" "{2}{W}" "Creature — Human Hero" 2/2 [
  etb (.draw .you 1 >> .whenC (youControl (hero &&& .other)) (.gainLife .you 2))]
defcard 17 "Invisible Woman, Sue Storm" "{4}{W}" "Legendary Creature — Human Hero" 2/5 [.lifelink,
  whenever (.oneOrMore (.countersPut .you (some .p1p1) (hero &&& .yours &&& .other))) (.may (make 1 wall04))]
defcard 18 "Jennifer Walters" "{1}{W}" "Legendary Creature — Human Advisor Hero" 2/3 [
  static (.player .opponents (.cantCast .any)) .yourTurn, turns (mana! "{3}{G}{W}{W}")]
  other "The Sensational She-Hulk" "{3}{G}{W}{W}" "Legendary Creature — Gamma Hero" 6/6 [
    .reach, .trample, static (.player .opponents (.cantCast .any)) .yourTurn,
    whenever (.isDealtDamage (some .mine) none none) (.onceEachTurn (.may (damageAny .eventAmount))) [anyTarget]]
defcard 19 "Kree Commandos" "{2}{W}" "Creature — Kree Soldier Villain" 2/1 [.flying, .vigilance, .prowess]
defcard 20 "Luke Cage, Power Man" "{3}{W}" "Legendary Creature — Human Hero" 2/5 [
  whenever (.attacksAlone .self) (pump me 2 0 [.has .indestructible])]
defcard 21 "The Mind Stone" "{1}{W}" "Legendary Artifact — Infinity Stone" [.indestructible,
  tapFor [.color .white], act [.mana (mana! "{5}{W}"), .tap] Act.harness,
  Ability.whenHarnessed [
    atYour .endStep (.exile T >> .toBattlefield it) [upTo 1 (.nonland &&& .yours &&& .other)]]]
defcard 22 "Mockingbird, Ace Agent" "{3}{W}" "Legendary Creature — Human Spy Hero" 2/2 [.doubleStrike,
  whenever castsAtMine (grow me)]
defcard 23 "Monica Rambeau" "{2}{W}" "Legendary Creature — Human Hero" 3/3 [
  .flying, .prowess, turns (mana! "{2}{R}{W}{W}")]
  other "Photon, Living Light" "{2}{R}{W}{W}" "Legendary Creature — Elemental Hero" 4/4 [
    .flying, .hexproof, .prowess,
    whenever (.casts .you .noncreature) (grow (field (.mine &&& .other)))]
defcard 24 "Murdock's Crusade" "{1}{W}" "Sorcery" [teamwork 4,
  teamModes [mode (.exile T) [tgt (.creature &&& .stat .toughness .ge 4)],
    mode (.exile T) [tgt (.enchantment &&& .stat .manaValue .ge 4)]]]
defcard 25 "Nick Fury, Agent of S.H.I.E.L.D." "{W}" "Legendary Creature — Human Spy Hero" 2/1 [
  powers (mana! "{W}{U}{B}{R}{G}") (grow me 2 >>
    .dig 7 (hero ||| equipment ||| vehicle) 1 .battlefield >> .note 0 >>
    .whenC (.isA (.noted 0) .any) (.may (.transform (.ref (.noted 0)))))]
defcard 26 "Night Nurse, Healer of Heroes" "{1}{W}" "Legendary Creature — Human Doctor Hero" 2/1 [
  .flash, .lifelink, etb (.toHand T) [tgtIn .graveyard (.permanentCard &&& .owned &&& .arrivedThisTurn)]]
defcard 27 "Okoye, Dora Milaje Leader" "{3}{W}" "Legendary Creature — Human Warrior Hero" 3/2 [
  etb (make 2 soldier11), teamHas (.mine &&& .token &&& .attacking) [.has .firstStrike]]
defcard 28 "Origin of the Avengers" "{1}{W}" "Enchantment — Saga" [
  chapter [1] (.scry 2),
  chapter [2] (.mayDo .you (.chooseObjects .you .hand (hero &&& .creature &&& .owned &&& .mvLE 3) 0 1 >>
    .toBattlefield it) .skip (.draw .you 1)),
  chapter [3] (grow (field .mine))]
defcard 29 "Panther Pounce" "{W}" "Instant" [
  spell (.as .target Act.investigate >> pump T2 1 0 [.has .flying] >> .untap T2) [tgtPlayer, tgt .creature]]
defcard 30 "Patriot, Shield Wielder" "{1}{W}" "Legendary Creature — Human Hero" 2/2 [
  act [.mana (mana! "{2}"), .tap] (pump T 2 0 [.has .hexproof]) [tgt (.mine &&& .other)]]
defcard 31 "Political Triumph" "{W}" "Enchantment — Plan" [
  whenever (.enters .mine) (.scry 1 >> plan), planThen 4 (.draw .you 1 >> grow (field .mine))]
defcard 32 "Quake, Agent of S.H.I.E.L.D." "{2}{W}" "Legendary Creature — Inhuman Spy Hero" 3/3 [
  whenever (.casts .you .noncreature) (.tap T) [tgt (.creature ||| .land)]]
defcard 33 "Raft Security Officer" "{1}{W}" "Creature — Human Soldier" 1/3 [
  act [.mana (mana! "{2}"), .tap] (.tap T) [tgt .creature],
  static (.abilityCost .each .self none (.less 1) (about := .targeting (.creature &&& .powerLE 3)))]
defcard 34 "Red Guardian, Super-Soldier" "{2}{W}" "Legendary Creature — Human Soldier Villain" 2/2 [
  .flash, etb (.destroy T) [tgt (.enemy &&& .dealtDamageThisTurn)]]
defcard 35 "The Sentry, Golden Guardian" "{3}{W}" "Legendary Creature — Human Hero" 5/5 [
  .flying, .vigilance, .indestructible, etb (.create .target 1 theVoid) [tgtOpponent]]
defcard 36 "S.H.I.E.L.D. Spy Kit" "{W}" "Artifact — Equipment" [attachedGets 1 1,
  whenever (.attacksAlone (.is .attached)) (.untap (.ref .event) >> .scry 1), .equip (mana! "{1}")]
defcard 37 "Super Villain Lockup" "{1}{W}" "Enchantment" [.flash,
  etb (.exileUntilLeaves T) [tgt (.enemy &&& .tapped)]]
defcard 38 "Super-Soldier Serum" "{1}{W}" "Enchantment — Aura" [.enchant .creature,
  attachedGets 2 2 [.has .firstStrike, .has .vigilance, .addSupertypes [.legendary],
    .addSubtypes [.creature .soldier]],
  whenever (.either (.attacks (.is .attached)) (.blocks (.is .attached))) (.attach .target .event)
    [tgt (equipment &&& .yours) 0 anyNumber]]
defcard 39 "Take Up the Shield" "{1}{W}" "Instant" [
  spell (grow T >> gain T [.has .lifelink, .has .indestructible]) [tgt .creature]]
defcard 40 "Wakandan Drone Flock" "{3}{W}" "Artifact Creature — Robot" 3/3 [.flying, etb (.scry 2)]
defcard 41 "Web Up" "{2}{W}" "Enchantment" [etb (.exileUntilLeaves T) [tgt (.nonland &&& .theirs)]]
defcard 42 "White Widow, Free Agent" "{3}{W}" "Legendary Creature — Human Hero Villain" 2/3 [
  wheneverModes (.enters .self) [mode (grow T) [upTo 2 .creature],
    mode (.toHand T) [tgtIn .graveyard ((.artifact ||| .enchantment) &&& .owned)]]]

end MTG.Cards.MSH
