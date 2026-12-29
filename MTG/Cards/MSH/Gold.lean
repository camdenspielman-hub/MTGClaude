import MTG.Cards.Registry
import MTG.Cards.MSH.Tokens

/-! # Marvel Super Heroes: multicolored cards -/

namespace MTG.Cards.MSH
open Filter Ability

defcard 198 "Abomination, Terrifying Titan" "{3}{R/G}" "Legendary Creature — Gamma Villain" 4/4 [.trample,
  powers (mana! "{5}{R/G}{R/G}") (grow me >> .fight .self .target) [upTo 1 .enemy]]
defcard 199 "Absorbing Man" "{1}{G}{U}" "Legendary Creature — Human Villain" 4/4 [.vigilance,
  atYour .main1 (.becomeCopy me .target [.name "Absorbing Man", .addSupertypes [.legendary], .addTypes [.creature],
      .addSubtypes [.creature .human, .creature .villain], .setPT (some 4) (some 4), .has .vigilance]
      .untilYourNextTurn)
    [upTo 1 (.artifact ||| .enchantment &&& ~~~(.subtype (.enchantment .aura)) ||| .land)]]
defcard 200 "Alien Invasion" "{1}{R}{R}{G}" "Enchantment" [
  atYour .beginCombat (make 1 alien11 >> grow it (.counters (.named "invasion") .self) >>
    .putCounters me (.named "invasion") 1)]
defcard 201 "Ant-Man, Colony Commander" "{1}{G}{U}" "Legendary Creature — Human Rogue Hero" 2/2 [
  attacks (.mayPay .you [.mana (mana! "{1}")] (.whenYouDo (Body.of (grow T) [tgt .creature])) .skip),
  whenever (.countersPut .you (some .p1p1) .creature) (make 1 insect11) (perTurn := some 1)]
defcard 202 "Ares, God of War" "{1}{B}{R}" "Legendary Creature — God Warrior Villain" 4/3 [
  selfHas [.quality .mustAttack], whenever (.dies (.mine &&& .attacking)) (.toHand (.ref .eventCard))]
defcard 203 "Armor Wars" "{2}{U}{R}" "Enchantment — Saga" [
  chapter [1] (.may (.draw .you (countField (.artifact &&& .yours)) >> .draw .opponents 1)),
  chapter [2] (.rule (.spellCost .you .artifact (.less 1)) .endOfTurn),
  chapter [3] (damageEach .target (.greatest .manaValue (field (.artifact &&& .yours)))) [tgtOpponent]]
defcard 204 "The Astonishing Ant-Man" "{G}{U}" "Legendary Creature — Human Scientist Hero" 1/1 [
  whenever (.draws .you) (grow me),
  act [.mana (mana! "{2}{G}"), .tap, .removeXCounters .p1p1] (make .x insect11)]
defcard 205 "Avengers: Under Siege" "{2}{B}{R}" "Enchantment — Saga" [
  chapter [1] (make 2 villain21),
  chapter [2] (.damage .self (some (field (.creature &&& ~~~villain))) (some .opponents) 2),
  chapter [3] (make (countField (villain &&& .yours)) treasure)]
defcard 206 "Beast, Erudite Aerialist" "{3}{G/U}" "Legendary Creature — Mutant Scientist Hero" 3/3 [
  selfHas [.has .flying] (.isA .self (.among (.past (.countersPut .you (some .p1p1) .any)))), hitsPlayer (.draw .you 1)]
defcard 207 "Black Panther, Vanguard" "{2}{G}{W}" "Legendary Creature — Human Warrior Hero" 4/4 [
  wheneverModes (.enters (hero &&& .yours &&& .nontoken &&& .other)) [mode (make 1 soldier11),
    mode (pump (field .mine) 1 1)]]
defcard 208 "Black Widow, Double Agent" "{1}{W}{B}" "Legendary Creature — Human Hero Villain" 3/2 [.deathtouch,
  whenever (.attacksAlone .mine) (gain (.ref .event) [.has .firstStrike, .has .menace])]
defcard 209 "Bullseye, Death Dealer" "{2}{B/R}" "Legendary Creature — Human Assassin Villain" 2/3 [
  etb (.mayPay .you [scrapOrDiscard .nonland] (.whenYouDo (Body.of (damageAny 2) [anyTarget])) .skip),
  act [.mana (mana! "{3}"), .tap, scrapOrDiscard .nonland] (damageAny 2) [anyTarget]]
defcard 210 "Captain America, Living Legend" "{1}{W}{U}" "Legendary Creature — Human Soldier Hero" 3/4 [
  .vigilance, whenever (.taps .mine) (.untap (.ref .event))
    (cond := .cmp (.happened (.taps (.is .event))) .eq 1) (given := .yourTurn)]
defcard 211 "Cloak and Dagger, Entwined" "{1}{W}{B}" "Legendary Creature — Human Hero" 2/2 [
  .deathtouch, .lifelink,
  etb (.revealHand .target >>
      .may (.oneOf (.union (.all .hand (.nonland &&& .ownedBy .target)) T2) >> .exileUntilLeaves it))
    [tgtOpponent, upTo 1 (.creature &&& .controlledBy .target)]]
defcard 212 "The Coming of Galactus" "{2}{B}{B}{G}" "Enchantment — Saga" [
  chapter [1] (.destroy T) [upTo 1 .nonland], chapter [2, 3] (.loseLife .opponents 2),
  chapter [4] (make 1 galactus)]
defcard 213 "Daredevil, Man Without Fear" "{2}{R}{W}" "Legendary Creature — Human Hero" 3/4 [.vigilance, .haste,
  static (.player .you .lookAtTop),
  whenever (.playerAttacks .you .creature 1) (.mayDo .you (.exileTop .you 1) (.note 0 >>
    .whenC (.isA .it hero) (pump me 2 1) >> .mayPlay (.ref (.noted 0)) playIt .endOfTurn) .skip)]
defcard 214 "Ghost, Spectral Saboteur" "{2}{U/B}" "Legendary Creature — Human Rogue Villain" 2/2 [.flash,
  selfHas [.quality .cantBeBlocked]]
defcard 215 "Hulk, Gamma Goliath" "{3}{R}{G}" "Legendary Creature — Gamma Berserker Hero" 6/5 [
  .reach, .trample, static (.abilityCost .you (.mine &&& .other) (some .powerUp) (.less 3)),
  powers (mana! "{6}{R}{G}") (grow me 5)]
defcard 216 "Iron Man, Master of Machines" "{2}{U}{R}" "Legendary Artifact Creature — Human Hero" 1/4 [
  .flying, .vigilance, selfGets (countField (.artifact &&& .yours &&& .other)) 0,
  attacks (.draw .you 1) (cond := .cmp (.happened (.enters (.artifact &&& .yours))) .ge 1)]
defcard 217 "Kang, Temporal Tyrant" "{2}{U}{B}" "Legendary Creature — Human Villain" 3/4 [
  attacks (Act.connive .self), onSecondDraw (drain 1)]
defcard 218 "Killmonger, Scourge of Wakanda" "{2}{B}{G}" "Legendary Creature — Human Mercenary Villain" 3/3 [
  etb (.mayDo .you (.sacrifice .you 1 (.creature &&& .other))
    (.whenYouDo (Body.of (.destroy T) [tgt (.nonland &&& .theirs)])) .skip),
  selfGets 2 1 (cond := twoDead)]
defcard 219 "King T'Challa" "{1}{W}{U}" "Legendary Creature — Human Noble Hero" 3/2 [.flash,
  whenever (.draws .each) (.draw .you 1) (given := .cmp (.thisTurn .cardsDrawn .event) .eq 2),
  turns (mana! "{4}{W}{U}")]
  other "Black Panther, Hope Enduring" "{4}{W}{U}" "Legendary Creature — Human Warrior Hero" 3/3 [
    .flash, .doubleStrike, static (.replacement (.damage .any (some .self) none none .prevent)),
    hitsPlayer (.draw .you 1)]
defcard 220 "The Kingpin of Crime" "{1}{W}{B}" "Legendary Creature — Human Villain" 1/5 [.kw .extort,
  whenever (.playerAttacks .you .creature 1) (.mayPay .you [.life 2]
    (.rule (.modify (.mine &&& .stat .toughnessMinusPower .ge 1) [.quality (.assignsWith .toughness)]) .endOfTurn)
    .skip)]
defcard 221 "Madame Hydra" "{2}{B}{R}" "Legendary Creature — Human Villain" 2/3 [
  whenever (.casts .you villain) (make 1 villain21)]
defcard 222 "The Mighty Thor, Jane Foster" "{1}{W}{U}" "Legendary Creature — Human God Hero" 3/3 [.flying,
  attacks (.exile T >> .toBattlefield it (tapped := true)) [upTo 1 (.nontoken &&& (.artifact ||| .creature))],
  whenever (.enters (equipment &&& .yours)) (.draw .you 1)]
defcard 223 "Moon Girl and Devil Dinosaur" "{1}{G}{U}" "Legendary Creature — Human Dinosaur Hero" 2/2 [
  onSecondDraw (gain me [.setPT (some 6) (some 6), .has .trample]),
  whenever (.enters (.artifact &&& .yours)) (.draw .you 1) (perTurn := some 1)]
defcard 224 "The Ruinous Wrecking Crew" "{X}{B}{R}" "Legendary Creature — Human Villain" 2/2 [entersWith .x,
  .triggered { event := .enters .self, body := { lo := 0, hi := .x, modal := true, modes := [
    mode (.discard .you 1 >> .draw .you 1), mode (.loseLife .target 2) [tgtOpponent],
    mode (.destroy T) [tgt .token], mode (.sacrifice .each 1 .creature)] } }]
defcard 225 "Scientist Supreme of A.I.M." "{U}{B}" "Legendary Creature — Human Scientist Villain" 2/2 [
  .activated { cost := [.life 2], yourTurnOnly := true, perTurn := some 1
               body := Body.of (.copySpell .target 1)
                 [tgtIn .stack (.ability &&& .yours &&& .fromSource .artifact)] }]
defcard 226 "The Serpent Society" "{1}{B}{G}" "Legendary Creature — Human Snake Villain" 3/4 [
  .deathtouch, .ward [.getCounters .poison 5],
  whenever (.dies (.mine &&& .other &&& .keyword .deathtouch))
    (.sacrifice .opponents 1 (.creature &&& .nontoken))]
defcard 227 "Speedball, New Warrior" "{2}{U/R}" "Legendary Creature — Human Hero" 2/2 [
  whenever (.casts .each (.targeting .self)) (pump me 2 2 >> .changeTarget .event .new)]
defcard 228 "Spider-Man, To the Rescue" "{2}{G/W}" "Legendary Creature — Spider Human Hero" 3/2 [
  .flash, .reach, .vigilance,
  etb (.mayDo .you (.tap me) (.whenYouDo (Body.of (gain T [.has .indestructible])
    [tgt (.mine &&& .other &&& ~~~.attacking)])) .skip)]
defcard 229 "Spider-Woman, Secret Agent" "{3}{W/U}" "Legendary Creature — Spider Human Spy Hero" 1/4 [.flash,
  etb (.tap T >> .modify T [.quality .cantUntap] .whileYouControlSource) [tgt .enemy]]
defcard 230 "Storm, Windrider" "{1}{G}{W}{W}" "Legendary Creature — Mutant Hero" 4/4 [.flying,
  static (.cantAttackYou (.creature &&& .flying)), teamHas .mine [.quality (.cantBeBlockedBy .flying)],
  whenever (.casts .you (.targeting (.inZone .battlefield &&& .creature)))
    (gain (.only (.ref .eventTargets) .creature) [.has .flying])]
defcard 231 "The Super Hero Civil War" "{3}{R}{W}" "Enchantment — Saga" [
  chapter [1] (.modify T [.control .you] .whileSourceRemains)
    [{ upTo 2 .creature with totalAtMost := some (.manaValue, 6) }],
  chapter [2] (pump (field .mine) 1 1 [.has .vigilance]),
  chapter [3] (.fight .target (.target 1)) [tgt .mine, { upTo 1 .creature with distinct := true }]]
defcard 232 "Taskmaster, Mercenary Mimic" "{2}{U}{B}" "Legendary Creature — Human Mercenary Villain" 3/5 [
  atYour .main1 (.becomeCopy me .target [.name "Taskmaster, Mercenary Mimic", .addSupertypes [.legendary],
      .setTypes [.creature], .setSubtypes [.creature .human, .creature .mercenary, .creature .villain]]
    .untilYourNextTurn) [{ upTo 1 .creature with alsoIn := [.graveyard] }]]
defcard 233 "Thanos, the Mad Titan" "{R}{W}{B}" "Legendary Creature — Eternal Villain" 4/4 [
  .deathtouch, .lifelink,
  let mv : Amount := .stat .manaValue .current
  let destroyIf (c : Cond) : Effect :=
    .eachObject (field (.creature &&& .other)) (.whenC c (.consider (.ref .current))) >> .destroy it
  powers (mana! "{C}{W}{U}{B}{R}{G}") (grow me 2 >> .choose .you
    "odd" (destroyIf (.cmp (2 * .half false mv) .ne mv)) "even" (destroyIf (.cmp (2 * .half false mv) .eq mv)))]
defcard 234 "Thor Odinson" "{3}{R}{W}" "Legendary Creature — God Warrior Hero" 4/4 [
  .flying, .vigilance, .prowess, .prowess]
defcard 235 "Titania, Rugged Rumbler" "{2}{B/G}" "Legendary Creature — Human Villain" 5/5 [
  ECL.alsoPay (.either (.discard 1 .any) (.mana (mana! "{2}"))),
  .ward [.either (.discard 1 .any) (.mana (mana! "{2}"))]]
defcard 236 "U.S.Agent, John Walker" "{3}{W/B}" "Legendary Creature — Human Soldier Hero" 3/2 [
  etb (make 1 sturdyShield >> .attach .it .self)]
defcard 237 "Vision Quest" "{X}{U}{R}" "Sorcery" [
  let f : Filter := .artifact &&& .creature &&& .mvLE .x
  let yard : Sel := .all .graveyard (f &&& .owned)
  let enter : Effect := .toBattlefield it (counters := [(.p1p1, .x)]) >>
    .whenC (.cmp .x .ge 4) (gain it [.has .haste])
  -- a player who looks only in the library may find nothing, but whatever is in the graveyard can be found
  spell (.choose .you "library, or both"
      (.find .you f 1 >> .note 0 >> .may (.oneOf (.union (.ref (.noted 0)) yard) >> enter) >> .shuffle .you)
    "graveyard only" (.oneOf yard >> enter))]
defcard 238 "War Machine, Legacy of Iron" "{2}{R/W}" "Legendary Artifact Creature — Human Hero" 1/3 [.flying,
  atYour .beginCombat (pump T (.stat .power .self) 0) [tgt (.mine &&& .other)]]
defcard 239 "Winter Soldier, Icy Assassin" "{W}{B}" "Legendary Creature — Human Assassin Villain" 2/2 [
  .vigilance, .menace, selfGets (2 * countField (equipment &&& .attachedTo .self)) 0,
  .activated { cost := [.mana (mana! "{3}{W}{B}")], zone := .graveyard
               body := Body.of (.toBattlefield me (counters := [(.finality, 1)]) >> .note 0 >>
                 .may (.oneOf (field (equipment &&& .yours)) >> .attach .it (.noted 0))) }]
defcard 240 "Wolverine, Fierce Fighter" "{2}{R}{G}" "Legendary Creature — Mutant Berserker Hero" 3/5 [
  .haste, etb (.fight .self .target) [upTo 1 (.creature &&& .other)],
  static (.replacement (.damage .any (some .self) none none .healFirst))]
defcard 241 "Worlds Within Worlds" "{5}{G}{U}" "Sorcery" [
  spell (.exile (field .creature) >> .note 0 >>
    .eachPlayer .each (.chooseObjects .current .hand (.creature &&& .ownedBy .current) 0 anyNumber) >>
    .toBattlefield it >> .toHand (.ref (.noted 0)) >> .exile me)]

end MTG.Cards.MSH
