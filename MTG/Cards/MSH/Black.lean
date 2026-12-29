import MTG.Cards.Registry
import MTG.Cards.MSH.Tokens

/-! # Marvel Super Heroes: black cards -/

namespace MTG.Cards.MSH
open Filter Ability

/-- the arrival of another Villain on your side -/
def villainArrives : Trigger := .enters (villain &&& .yours &&& .other)

defcard 85 "Agents of HYDRA" "{1}{B}" "Creature — Human Spy Villain" 1/1 [dies (make 1 villain21)]
defcard 86 "Arnim Zola, Bio-Fanatic" "{2}{B}" "Legendary Artifact Creature — Scientist Villain" 2/3 [
  .activated { cost := [.mana (mana! "{3}"), .tap], body := Body.of (make 1 villain21 true), cond := twoDead }]
defcard 87 "Baron Helmut Zemo" "{B}{B}{B}" "Legendary Creature — Human Noble Villain" 3/3 [
  whenever (.casts .you (.color .black &&& .cameFrom .hand)) (Act.connive .self),
  Ability.boast { cost := [.exileTotal .graveyard (.color .black) (.symbols .black (.ref .current)) 15]
                  body := Body.of (.copyCards (.ref .paid) 1 >> .castFree it 3) }]
defcard 88 "Baron Strucker, HYDRA Overlord" "{2}{B}" "Legendary Creature — Human Villain" 2/2 [
  static (.spellCost .you villain (.less 1)),
  -- conniving counts as done even if it moved no card and put no counter anywhere
  whenever villainArrives (.onceEachTurn (.may (Act.connive .event >> .consider me)))]
defcard 89 "Black Widow, Super Spy" "{1}{B}" "Legendary Creature — Human Spy Hero" 2/1 [.menace,
  hitsPlayer (.turnOver .event (.cmp (.count (.only it .nonland)) .ge 1) (exile := true) >> .note 0 >>
    .mayDo .you (grow me) .skip
      (.mayPlay (.only (.ref (.noted 0)) .nonland) { zone := .exile, anyMana := true } .endOfTurn))]
defcard 90 "Construct a Cosmic Cube" "{2}{B}" "Enchantment — Plan" [
  onSecondDraw (make 1 villain21 >> plan), planWhenDone 7 (.controlNextTurn .target) [tgtOpponent]]
defcard 91 "Crossbones, Malicious Mercenary" "{3}{B}" "Legendary Creature — Human Mercenary Villain" 3/3 [
  .deathtouch, whenever villainArrives (grow me >> damageEach .opponents 2) (perTurn := some 1)]
defcard 92 "Cruel Alliance" "{2}{B}" "Sorcery" [teamwork 2,
  spell (.exile T >> .whenC team (.gainLife .you 3)) [tgt (.creature &&& (.mvLE 3 ||| onlyIf teamTargets))]]
defcard 93 "Dark Deed" "{1}{B}" "Instant" [spell (pump T (-4) (-4)) [tgt .creature]]
defcard 94 "Decoy Ploy" "{1}{B}" "Instant" [
  spellModes [mode (.toHand T) [tgtIn .graveyard (villain &&& .owned)],
    mode (.toHand T) [tgtIn .graveyard (hero &&& .owned)]] 1 2]
defcard 95 "Doctor Doom" "{4}{B}{B}" "Legendary Creature — Human Scientist Villain" 3/3 [
  etb (make 2 doombot),
  selfHas [.has .indestructible] (youControl (.artifact &&& .creature ||| planCard)),
  atYour .endStep (.draw .you 1 >> .loseLife .you 1)]
defcard 96 "Doom Reigns Supreme" "{1}{B}" "Enchantment — Plan" [
  whenever (.enters (villain &&& .yours)) (drain 1 >> plan),
  planWhenDone 5 (.exileTop .target 5 >> .castFree it 2) [tgtOpponent]]
defcard 97 "Elektra, Daughter of the Hand" "{2}{B}{B}" "Legendary Creature — Human Ninja Villain" 3/3 [
  .kwCost .sneak [.mana (mana! "{1}{B}{B}")], etb (.destroy T) [tgt (.enemy &&& .powerLE 3)]]
defcard 98 "Grim Reaper, Lethal Legionnaire" "{3}{B}" "Legendary Creature — Human Villain" 3/4 [
  attacks (.mayPay .you [.mana (mana! "{3}{B}")] (.whenYouDo (Body.of
    (.putOnto T { tapped := true, attacking := true, counters := [(.finality, 1)] })
    [tgtIn .graveyard (.creature &&& .owned)])) .skip)]
defcard 99 "Hour of Defeat" "{3}{B}" "Instant" [spell (.destroy T >> surveil 1) [tgt .creature]]
defcard 100 "HYDRA Infiltration" "{3}{B}" "Enchantment" [etb (.discard .target 2) [tgtOpponent],
  whenever (.attacksAlone .mine) (.loseLife .target 1 >> .gainLife .you 1) [tgtOpponent]]
defcard 101 "HYDRA Troopers" "{2}{B}" "Creature — Human Soldier Villain" 3/2 [
  etb (.ite twoDead (make 1 villain21 true) (.mill .you 2))]
defcard 102 "Kingpin's Enforcers" "{2}{B}" "Creature — Human Villain" 2/3 [.lifelink,
  act [.mana (mana! "{2}{B}"), .sacrifice 1 (.artifact ||| .creature)] (.draw .you 1)]
defcard 103 "Klaw, Sonic Subjugator" "{2}{B}" "Legendary Creature — Human Rogue Villain" 2/2 [
  let n := countYard .creature + 1
  etb (.chooseObjects .target .hand (.ownedBy .target) n n >> .reveal it >> .note 0 >>
    .discard .target 1 (.is (.noted 0)) .youChoose) [tgtPlayer]]
defcard 104 "Madame Masque" "{4}{B}" "Legendary Creature — Human Villain" 3/2 [
  etb (Act.connive .self), onSecondDraw (make 1 villain21)]
defcard 105 "The Masters of Evil" "{5}{B}" "Legendary Creature — Human Villain" 5/6 [
  teamGets (villain &&& .yours &&& .other) 2 1,
  .activated { cost := [.mana (mana! "{1}{B}"), .discardSelf], zone := .hand
               body := Body.of (.search .you planCard 1 .hand) }]
defcard 106 "M.O.D.O.K." "{3}{B}{B}" "Legendary Artifact Creature — Villain" 2/2 [.flying, .lifelink,
  .activated { cost := [.life 3], body := Body.of (Act.connive .self), yourTurnOnly := true },
  teamGets .enemy (-1) (-1)]
defcard 107 "Moonstone, Harsh Mistress" "{3}{B}" "Legendary Creature — Human Doctor Villain" 2/4 [.flying,
  whenever (.discards .you .any) (.mayDo .you (.exile (.all .graveyard (.is .eventCard)))
    (.mayPlay it playIt .endOfYourNextTurn) .skip)]
defcard 108 "Ninja of the Hand" "{2}{B}" "Creature — Human Ninja Villain" 2/2 [.deathtouch,
  powers (mana! "{4}{B}") (.discard .opponents 1 >> grow me)]
defcard 109 "Project Deathlok Soldier" "{B}" "Artifact Creature — Zombie Soldier" 1/2 [
  .activated { cost := [.mana (mana! "{2}{B}")], body := Body.of (.toHand me), zone := .graveyard }]
defcard 110 "Red Room Recruit" "{1}{B}" "Creature — Human Spy Villain" 1/2 [etb (Act.connive .self)]
defcard 111 "Robot Domination" "{3}{B}" "Enchantment — Plan" [
  -- what matters is that they are creature cards in the graveyard, not what they were before
  whenever (.oneOrMore (.putIntoGraveyard (.owned &&& .nontoken) none))
    (.draw .you 1 >> .loseLife .you 1 >> plan)
    (given := .cmp (.count (.only (.ref .eventOthers) .creature)) .ge 1),
  planThen 3 (make 3 robot22)]
defcard 112 "Ronin, Shadow Stalker" "{2}{B}" "Legendary Creature — Human Rogue Hero" 3/3 [
  .activated { cost := [.life 2], perTurn := some 1
               body := Body.of (.addMana (.anyOneColor 2) { onlyCast := some equipment, orKeyword := some .equip }) },
  actSorcery [.tap, .sacrifice 1 (equipment &&& .attachedTo .self)] (pump T (-4) (-4)) [tgt .creature]]
defcard 113 "Roxxon Brutes" "{4}{B}" "Creature — Human Berserker Villain" 4/4 [.menace,
  onSecondDraw (grow T) [tgt .creature], basicLandcycling]
defcard 114 "Stolen Stark Tech" "{1}{B}" "Artifact — Equipment" [.flash,
  etb (.attach .self .target >> gain T [.has .indestructible]) [tgt .mine],
  attachedGets 1 0, .equip (mana! "{1}")]
defcard 115 "Super-Skrull" "{1}{B}{B}{B}" "Legendary Creature — Skrull Shapeshifter Villain" 4/5 [.flying,
  act [.mana (mana! "{2}{W}")] (make 1 wall04), act [.mana (mana! "{3}{G}")] (pump me 4 4),
  act [.mana (mana! "{4}{R}")] (damageTo T 4) [tgt .creature],
  act [.mana (mana! "{5}{U}")] (.draw .target 4) [tgtPlayer]]
defcard 116 "Swordsman, Sharp Scoundrel" "{1}{B}" "Legendary Creature — Human Hero Villain" 2/2 [
  whenever villainArrives (.attach .target (.target 1)) [upTo 1 (equipment &&& .yours), tgt .mine],
  whenever (.attacks (.mine &&& .equipped)) (Act.connive .event)]
defcard 117 "Thunderbolts Conspiracy" "{3}{B}" "Enchantment" [.flash,
  whenever (.dies (villain &&& .yours)) (.toBattlefield (.ref .eventCard) (counters := [(.finality, 1)])
    (mods := [.addSubtypes [.creature .hero]]))]
defcard 118 "Too Evil to Stay Dead" "{2}{B}" "Sorcery" [teamwork 4,
  spell (.toBattlefield T) [tgtIn .graveyard (.creature &&& .owned &&& (.mvLE 4 ||| onlyIf teamTargets))]]
defcard 119 "Unliving Legionnaire" "{3}{B}" "Creature — Vampire Villain" 3/2 [.flying,
  powers (mana! "{5}{B}{B}") (.toHand T >> grow me 2) [tgtIn .graveyard (.creature &&& .owned) 0 1]]
defcard 120 "Visions of Villainy" "{2}{B}" "Instant" [costsLess 1 (youControl villain),
  spell (.draw .you 2 >> .loseLife .you 2)]
defcard 121 "Whiplash, Vengeful Engineer" "{B}" "Legendary Creature — Human Artificer Villain" 2/2 [entersTapped,
  attacks (drain (countField (equipment &&& .attachedTo .self))) (cond := .isA .self .equipped)]
defcard 122 "Widow's Bite" "{1}{B}" "Instant" [teamwork 3,
  teamModes [mode (gain T [.has .deathtouch]) [tgt .creature], mode (pump T (-2) (-2)) [tgt .creature]]]
defcard 123 "Yellowjacket, Heartless Marauder" "{1}{B}" "Legendary Creature — Human Rogue Villain" 1/2 [
  .flying, whenever villainArrives (pump me 1 0 [.has .lifelink])]

end MTG.Cards.MSH
