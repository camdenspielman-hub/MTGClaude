import MTG.Cards.Registry
import MTG.Cards.SOS.Tokens

/-! # Secrets of Strixhaven: multicolored cards -/

namespace MTG.Cards.SOS
open Filter Ability
open ECL (alsoPay fromYard rummage)

/-- Instants and sorceries that you cast gain an ability. -/
def spellsHave (a : Ability) (f : Filter := .any) : Ability :=
  static (.modifyIn .stack (.spell &&& .instantOrSorcery &&& .yours &&& f) [.addAbility a])

defcard 170 "Abigale, Poet Laureate" "{1}{W}{B}" "Legendary Creature — Bird Bard" 2/3 [.flying,
  whenever (.casts .you .creature) prepareMe]
  prepare "Heroic Stanza" "{1}{W/B}" "Sorcery" [spell (grow T) [tgt .creature]]
defcard 171 "Abstract Paintmage" "{U}{U/R}{R}" "Creature — Djinn Sorcerer" 2/2 [
  atYour .main1 (.addMana (.exactly [.color .blue, .color .red]) forSpells)]
defcard 172 "Applied Geometry" "{2}{G}{U}" "Sorcery" [
  spell (.createCopy .you 1 .target
      [.addTypes [.creature], .addSubtypes [.creature .fractal], .setPT (some 0) (some 0)] >> grow it 6)
    [tgt (.yours &&& ~~~(.subtype (.enchantment .aura)))]]
defcard 173 "Ark of Hunger" "{2}{R}{W}" "Artifact" [
  whenever yardShrinks (damageEach .opponents 1 >> .gainLife .you 1), act [.tap] millPlayable]
defcard 174 "Aziza, Mage Tower Captain" "{R}{W}" "Legendary Creature — Djinn Sorcerer" 2/2 [
  whenever (.casts .you .instantOrSorcery) (.mayPay .you [.tapOthers 3 .creature] (.copySpell .event 1) .skip)]
defcard 175 "Berta, Wise Extrapolator" "{2}{G}{U}" "Legendary Creature — Frog Druid" 1/4 [.kw .increment,
  whenever (.countersPut .each (some .p1p1) .self) (.addMana (.anyOneColor 1)),
  act [.mana (mana! "{X}"), .tap] (makeFractal .x)]
defcard 176 "Blech, Loafing Pest" "{1}{B}{G}" "Legendary Creature — Pest" 3/4 [
  whenever (.gainsLife .you)
    (grow (field (.yours &&& oneOf [.tribe .pest, .tribe .bat, .tribe .insect, .tribe .snake, .tribe .spider])))]
defcard 177 "Bogwater Lumaret" "{B}{G}" "Creature — Spirit Frog" 2/2 [
  whenever (.enters (.self ||| .mine)) (.gainLife .you 1)]
defcard 178 "Borrowed Knowledge" "{2}{R}{W}" "Sorcery" [
  spellModes [mode (.discardHand .you >> .draw .you (.count (.all .hand (.ownedBy .target)))) [tgtOpponent],
    mode (.discardHand .you >> .draw .you .thatMuch)]]
defcard 179 "Cauldron of Essence" "{1}{B}{G}" "Artifact" [whenever (.dies .mine) (drain 1),
  actSorcery [.mana (mana! "{1}{B}{G}"), .tap, .sacrifice 1 .creature] (.toBattlefield T) [fromYard .creature]]
defcard 180 "Colorstorm Stallion" "{1}{U}{R}" "Creature — Elemental Horse" 3/3 [.ward [.mana (mana! "{1}")], .haste,
  opus (pump me 1 1 >> .whenC fiveSpent (.createCopy .you 1 .self))]
defcard 181 "Colossus of the Blood Age" "{4}{R}{W}" "Artifact Creature — Construct" 6/6 [
  etb (damageEach .opponents 3 >> .gainLife .you 3), dies (discardAnyThenDraw .you 1)]
defcard 182 "Conciliator's Duelist" "{W}{W}{B}{B}" "Creature — Kor Warlock" 4/3 [
  etb (.draw .you 1 >> .loseLife .each 1), repartee blink [upTo 1 .creature]]
defcard 183 "Cuboid Colony" "{G}{U}" "Creature — Insect" 1/1 [.flash, .flying, .trample, .kw .increment]
defcard 184 "Dina's Guidance" "{1}{B}{G}" "Instant" [
  spell (.find .you .creature 1 >> .reveal it >> .choose .you "hand" (.toHand it) "graveyard" (.toGraveyard it) >>
    .shuffle .you)]
defcard 185 "Elemental Mascot" "{1}{U}{R}" "Creature — Elemental Bird" 1/4 [.flying, .vigilance,
  opus (pump me 1 0 >> .whenC fiveSpent exilePlayable)]
defcard 186 "Embrace the Paradox" "{3}{G}{U}" "Instant" [
  spell (.draw .you 3 >> .chooseObjects .you .hand (.owned &&& .land) 0 1 >> .toBattlefield it (tapped := true))]
defcard 187 "Essenceknit Scholar" "{B}{B/G}{G}" "Creature — Dryad Warlock" 3/1 [etb (make 1 pest11),
  atYour .endStep (.draw .you 1) (cond := .cmp (.happened (.dies .mine)) .ge 1)]
defcard 188 "Fix What's Broken" "{2}{W}{B}" "Sorcery" [alsoPay (.life .x),
  spell (.toBattlefield (.all .graveyard (.owned &&& (.artifact ||| .creature) &&& .stat .manaValue .eq .x)))]
defcard 189 "Fractal Mascot" "{4}{G}{U}" "Creature — Fractal Elk" 6/6 [.trample,
  etb (.tap T >> .putCounters T .stun 1) [tgt .enemy]]
defcard 190 "Fractal Tender" "{3}{G}{U}" "Creature — Elf Wizard" 3/3 [ward2, .kw .increment,
  whenever (.begins .endStep .each) (makeFractal 3) (cond := .cmp (.happened (.countersPut .you none .self)) .ge 1)]
defcard 191 "Geometer's Arthropod" "{G}{U}" "Creature — Fractal Crab" 1/4 [
  whenever (.casts .you .hasX) (lookTake (.xOf .event) 1 (.toLibrary it .bottomRandom))]
defcard 192 "Grapple with Death" "{1}{B}{G}" "Sorcery" [
  spell (.destroy T >> .gainLife .you 1) [tgt (.artifact ||| .creature)]]
defcard 193 "Growth Curve" "{G}{U}" "Sorcery" [spell (grow T >> .doubleCounters T (some .p1p1)) [tgt .mine]]
defcard 194 "Hardened Academic" "{R}{W}" "Creature — Bird Cleric" 2/1 [.flying, .haste,
  act [.discard 1 .any] (gain me [.has .lifelink]), whenever yardShrinks (grow T) [tgt .mine]]
defcard 195 "Imperious Inkmage" "{1}{W}{B}" "Creature — Orc Warlock" 3/3 [.vigilance, etb (surveil 2)]
defcard 196 "Inkling Mascot" "{W}{B}" "Creature — Inkling Cat" 2/2 [repartee (gain me [.has .flying] >> surveil 1)]
defcard 197 "Killian's Confidence" "{W}{B}" "Sorcery" [spell (pump T 1 1 >> .draw .you 1) [tgt .creature],
  .triggered { event := .perPlayer (.dealsDamage .mine none (some .each) (some true)), zones := [.graveyard]
               body := Body.of (.mayPay .you [.mana (mana! "{W/B}")] (.toHand me) .skip) }]
defcard 198 "Kirol, History Buff" "{R}{W}" "Legendary Creature — Vampire Cleric" 2/3 [whenever yardShrinks prepareMe]
  prepare "Pack a Punch" "{1}{R}{W}" "Sorcery" [
    spell (.mill .you 1 >> grow T 2 >> gain T [.has .trample]) [tgt .creature]]
defcard 199 "Lluwen, Exchange Student" "{2}{B}{G}" "Legendary Creature — Elf Druid" 3/4 [entersPrepared,
  actSorcery [.exileFrom .graveyard 1 .creature] prepareMe]
  prepare "Pest Friend" "{B/G}" "Sorcery" [spell (make 1 pest11)]
defcard 200 "Lorehold Charm" "{R}{W}" "Instant" [
  spellModes [mode (.sacrifice .opponents 1 (.artifact &&& .nontoken)),
    mode (.toBattlefield T) [fromYard ((.artifact ||| .creature) &&& .mvLE 2)],
    mode (pump (field .mine) 1 1 [.has .trample])]]
defcard 201 "Lorehold, the Historian" "{3}{R}{W}" "Legendary Creature — Elder Dragon" 5/5 [.flying, .haste,
  static (.modifyIn .hand (.owned &&& .instantOrSorcery) [.addAbility (.kwCost .miracle [.mana (mana! "{2}")])]),
  whenever (.begins .upkeep .opponents) rummage]
defcard 202 "Mind into Matter" "{X}{G}{U}" "Sorcery" [
  spell (.draw .you .x >> .chooseObjects .you .hand (.owned &&& .permanentCard &&& .mvLE .x) 0 1 >>
    .toBattlefield it (tapped := true))]
defcard 203 "Mind Roots" "{1}{B}{G}" "Sorcery" [
  spell (.discard .target 2 >> .note 0 >> .may (.oneOf (.only (.ref (.noted 0)) .land) >>
    .toBattlefield it (underYou := true) (tapped := true))) [tgtPlayer]]
defcard 204 "Molten Note" "{X}{R}{W}" "Sorcery" [
  spell (damageTo T .manaSpent >> .untap (field .mine)) [tgt .creature], .flashback [.mana (mana! "{6}{R}{W}")]]
defcard 205 "Moment of Reckoning" "{3}{W}{W}{B}{B}" "Sorcery" [
  .spell { lo := 0, hi := 4, modal := true, mayRepeat := true
           modes := [mode (.destroy T) [tgt .nonland],
             mode (.toBattlefield T) [fromYard (.nonland &&& .permanentCard)]] }]
defcard 206 "Nita, Forum Conciliator" "{1}{W}{B}" "Legendary Creature — Human Advisor" 2/3 [
  whenever (.casts .you (~~~.owned)) (grow (field .mine)),
  actSorcery [.mana (mana! "{2}"), .sacrifice 1 (.creature &&& .other)]
    (.exile T >> .mayPlay it { zone := .exile, anyMana := true, exileAfter := true } .endOfTurn)
    [tgtIn .graveyard (.instantOrSorcery &&& .ownedBy .opponents)]]
defcard 207 "Old-Growth Educator" "{2}{B}{G}" "Creature — Treefolk Druid" 4/4 [.reach, .vigilance,
  etb (.whenC gained (grow me 2))]
defcard 208 "Paradox Surveyor" "{G}{G/U}{U}" "Creature — Elf Druid" 3/3 [.reach, etb (.dig 5 (.land ||| .hasX) 1)]
defcard 209 "Pest Mascot" "{1}{B}{G}" "Creature — Pest Ape" 2/3 [.trample, whenever (.gainsLife .you) (grow me)]
defcard 210 "Practiced Scrollsmith" "{R}{R/W}{W}" "Creature — Dwarf Cleric" 3/2 [.firstStrike,
  etb (.exile T >> .mayPlay it { zone := .exile } .endOfYourNextTurn) [fromYard (.noncreature &&& .nonland)]]
defcard 211 "Prismari Charm" "{U}{R}" "Instant" [
  spellModes [mode (surveil 2 >> .draw .you 1),
    mode (.damage .self (some T) (some .target) 1) [{ anyTarget with hi := 2 }], mode (.toHand T) [tgt .nonland]]]
defcard 212 "Prismari, the Inspiration" "{5}{U}{R}" "Legendary Creature — Elder Dragon" 7/7 [.flying, .ward [.life 5],
  spellsHave (.kw .storm)]
defcard 213 "Proctor's Gaze" "{2}{G}{U}" "Instant" [
  spell (.toHand T >> .search .you .basicLand 1 .battlefield (tapped := true)) [upTo 1 .nonland]]
defcard 214 "Professor Dellian Fel" "{2}{B}{G}" "Legendary Planeswalker — Dellian" loyalty 5 [
  loyalty 2 (.gainLife .you 3), loyalty 0 (.draw .you 1 >> .loseLife .you 1),
  loyalty (-3) (.destroy T) [tgt .creature],
  loyalty (-6) (.emblem .you [whenever (.gainsLife .you) (.loseLife .target .eventAmount) [tgtOpponent]])]
defcard 215 "Pterafractyl" "{X}{G}{U}" "Creature — Dinosaur Fractal" 1/0 [.flying, entersWith .x, etb (.gainLife .you 2)]
defcard 216 "Pursue the Past" "{R}{W}" "Sorcery" [
  spell (.gainLife .you 2 >> .may (.discard .you 1) (.draw .you 2)), .flashback [.mana (mana! "{2}{R}{W}")]]
defcard 217 "Quandrix Charm" "{G}{U}" "Instant" [
  spellModes [mode (.mayPay (.controller .target) [.mana (mana! "{2}")] .skip (.counterSpell T)) [tgtSpell],
    mode (.destroy T) [tgt .enchantment], mode (.modify T [.setPT (some 5) (some 5)] .endOfTurn) [tgt .creature]]]
defcard 218 "Quandrix, the Proof" "{4}{G}{U}" "Legendary Creature — Elder Dragon" 6/6 [.flying, .trample, .kw .cascade,
  spellsHave (.kw .cascade) (.cameFrom .hand)]
defcard 219 "Rapturous Moment" "{4}{U}{R}" "Sorcery" [
  spell (.draw .you 3 >> .discard .you 2 >>
    .addMana (.exactly [.color .blue, .color .blue, .color .red, .color .red, .color .red]))]
defcard 220 "Render Speechless" "{2}{W}{B}" "Sorcery" [
  spell (.revealHand .target >> .discard .target 1 .nonland .youChoose >> grow T2 2) [tgtOpponent, upTo 1 .creature]]
defcard 221 "Resonating Lute" "{2}{U}{R}" "Artifact" [
  teamHas (.land &&& .yours) [.addAbility (act [.tap] (.addMana (.anyOneColor 2) forSpells))],
  .activated { cost := [.tap], body := Body.of (.draw .you 1), cond := .cmp (.count (.all .hand .owned)) .ge 7 }]
defcard 222 "Root Manipulation" "{3}{B}{G}" "Sorcery" [
  spell (pump (field .mine) 2 2 [.has .menace, .addAbility (attacks (.gainLife .you 1))])]
defcard 223 "Sanar, Unfinished Genius" "{U}{R}" "Legendary Creature — Goblin Sorcerer" 0/4 [entersPrepared,
  .activated { cost := [.tap], body := Body.of (make 1 treasure)
               cond := .cmp (.thisTurn .instantsAndSorceriesCast .you) .ge 1 }]
  prepare "Wild Idea" "{3}{U}{R}" "Sorcery" [spell (.search .you .instantOrSorcery 1 .hand)]
defcard 224 "Scolding Administrator" "{W}{B}" "Creature — Dwarf Cleric" 2/2 [.menace, repartee (grow me),
  dies (.putSameCounters T .event) [upTo 1 .creature] (cond := hadCounters)]
defcard 225 "Silverquill Charm" "{W}{B}" "Instant" [
  spellModes [mode (grow T 2) [tgt .creature], mode (.exile T) [tgt (.creature &&& .powerLE 2)], mode (drain 3)]]
defcard 226 "Silverquill, the Disputant" "{2}{W}{B}" "Legendary Creature — Elder Dragon" 4/4 [.flying, .vigilance,
  spellsHave (.kwN .casualty 1)]
defcard 227 "Snooping Page" "{1}{W}{B}" "Creature — Human Cleric" 2/3 [repartee (gain me [.quality .cantBeBlocked]),
  hitsPlayer (.draw .you 1 >> .loseLife .you 1)]
defcard 228 "Social Snub" "{1}{W}{B}" "Sorcery" [
  .triggered { event := .casts .you .self, zones := [.stack], whenever := youControl .creature
               body := Body.of (.may (.copySpell .self 1)) },
  spell (.sacrifice .each 1 .creature >> drain 1)]
defcard 229 "Spectacular Skywhale" "{2}{U}{R}" "Creature — Elemental Whale" 1/4 [.flying,
  opus (.ite fiveSpent (grow me 3) (pump me 3 0))]
defcard 230 "Spirit Mascot" "{R}{W}" "Creature — Spirit Ox" 2/2 [whenever yardShrinks (grow me)]
defcard 231 "Splatter Technique" "{1}{U}{U}{R}{R}" "Sorcery" [
  spellModes [mode (.draw .you 4), mode (damageTo (field (.creature ||| .planeswalker)) 4)]]
defcard 232 "Stadium Tidalmage" "{2}{U}{R}" "Creature — Djinn Sorcerer" 4/4 [
  whenever (.either (.enters .self) (.attacks .self)) (.may (.draw .you 1) (.discard .you 1))]
defcard 233 "Startled Relic Sloth" "{2}{R}{W}" "Creature — Sloth Beast" 4/4 [.trample, .lifelink,
  atYour .beginCombat (.exile T) [tgtIn .graveyard .any 0 1]]
defcard 234 "Stirring Honormancer" "{2}{W}{W/B}{B}" "Creature — Rhino Bard" 4/5 [
  etb (lookTake (countField .mine) 1 (.toGraveyard it))]
defcard 235 "Stress Dream" "{3}{U}{R}" "Instant" [
  spell (damageTo T 5 >> lookTake 2 1 (.toLibrary it .bottom)) [upTo 1 .creature]]
defcard 236 "Suspend Aggression" "{1}{R}{W}" "Instant" [
  spell (.exile (.union T (.top .you 1)) >>
    .eachObject it (.as (.owner .current) (.mayPlay (.ref .current) playIt .endOfYourNextTurn))) [tgt .nonland]]
defcard 237 "Tam, Observant Sequencer" "{2}{G}{U}" "Legendary Creature — Gorgon Wizard" 4/3 [landfall prepareMe]
  prepare "Deep Sight" "{G}{U}" "Sorcery" [spell (.draw .you 1 >> .gainLife .you 1)]
defcard 238 "Teacher's Pest" "{B}{G}" "Creature — Skeleton Pest" 1/1 [.menace, attacks (.gainLife .you 1),
  fromGrave [.mana (mana! "{B}{G}")] (.toBattlefield me (tapped := true))]
defcard 239 "Traumatic Critique" "{X}{U}{R}" "Instant" [
  spell (damageAny .x >> .draw .you 2 >> .discard .you 1) [anyTarget]]
defcard 240 "Vibrant Outburst" "{U}{R}" "Instant" [spell (damageAny 3 >> .tap T2) [anyTarget, upTo 1 .creature]]
defcard 241 "Vicious Rivalry" "{2}{B}{G}" "Sorcery" [alsoPay (.life .x),
  spell (.destroy (field ((.artifact ||| .creature) &&& .mvLE .x)))]
defcard 242 "Visionary's Dance" "{5}{U}{R}" "Sorcery" [spell (make 2 elemental33),
  .activated { cost := [.mana (mana! "{2}"), .discardSelf], zone := .hand
               body := Body.of (lookTake 2 1 (.toGraveyard it)) }]
defcard 243 "Wilt in the Heat" "{2}{R}{W}" "Instant" [costsLess 2 yardShrank,
  spell (damageTo T 5 >> .shield T (.goesElsewhere .self (some .battlefield) .graveyard .exile .top) .endOfTurn)
    [tgt .creature]]
defcard 244 "Witherbloom Charm" "{B}{G}" "Instant" [
  spellModes [mode (.may (.sacrifice .you 1) (.draw .you 2)), mode (.gainLife .you 5),
    mode (.destroy T) [tgt (.nonland &&& .mvLE 2)]]]
defcard 245 "Witherbloom, the Balancer" "{6}{B}{G}" "Legendary Creature — Elder Dragon" 5/5 [
  .affinity .creature, .flying, .deathtouch, spellsHave (.affinity .creature)]
defcard 246 "Zaffai and the Tempests" "{5}{U}{R}" "Legendary Creature — Human Bard Sorcerer" 5/7 [
  static (.permission { filter := .owned &&& .instantOrSorcery, cost := .free, oncePerTurn := true, cond := .yourTurn })]

end MTG.Cards.SOS
