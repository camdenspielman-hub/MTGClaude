import MTG.Cards.Registry
import MTG.Cards.TRK.Tokens

/-! # Star Trek: blue cards -/

namespace MTG.Cards.TRK
open Filter Ability

defcard 46 "Anthropological Mission" "{2}{U}" "Enchantment" [
  whenever (.casts .you .noncreature)
    (.putCounters me quest 1 >> .draw .you 1 >> .whenC (~~~quests 3) (.discard .you 1))]
defcard 47 "The Caretaker" "{5}{U}" "Legendary Creature — Elemental" 5/6 [.vigilance, .ward [.mana (mana! "{2}")],
  whenever (.begins .endStep .each) (.turnOver (.target 0) (.cmp (.count (.only it .nonland)) .ge 1) (exile := true) >>
    .castFree (.only it .nonland) 1) [tgtOpponent] (cond := facedDilemma)]
defcard 48 "Cetacean Ops" "{3}{U}" "Creature — Whale Officer" 3/3 [.ward [.mana (mana! "{1}")],
  whenever (.casts .you .noncreature) (grow me)]
defcard 49 "Cloak and Phaser" "{8}{U}" "Sorcery" [costsLess newWorlds,
  spell (make 2 romulan22 >> .draw .you 2 >> .discard .you 1)]
defcard 50 "Cloistered Telepath" "{1}{U}" "Creature — Talosian Advisor" 2/1 [.flash, etb loot]
defcard 51 "Consider the Prime Directive" "{2}{U}" "Instant" [
  spellModes [mode (.mayPay (.controller (.target 0)) [.mana (mana! "{3}")] .skip (.counterSpell T)) [tgtSpell],
    mode (stun T >> .draw .you 1) [upTo 1 .creature]]]
defcard 52 "Data, New Life" "{1}{U}" "Legendary Artifact Creature — Android Scientist" 0/1 [whenever (.draws .you) (grow me)]
defcard 53 "Deep Space Scan" "{4}{U}{U}" "Sorcery" [
  spell (.draw .you newWorlds >> .playerGets .you .noMaxHandSize .untilYourNextTurn)]
defcard 54 "Dominion Saboteur" "{4}{U}" "Creature — Shapeshifter" 3/3 [static (.replacement
  (.entersAsCopy (.artifact ||| .creature) [.removeSupertypes [.legendary]] [{ sameCounters := true }]))]
defcard 55 "Emergency Holographic Crew" "{3}{U}" "Artifact Creature — Illusion Officer" 3/4 [
  wheneverModes (.enters .self) [mode (.toHand T) [ECL.fromYard spacecraft], mode (surveil 2)]]
defcard 56 "Energize" "{1}{U}" "Sorcery" [spell (.toHand T) [tgt .enemy], beamUp (mana! "{3}{U}")]
defcard 57 "Ensign Pavel Chekov" "{3}{U}" "Legendary Creature — Human Pilot" 1/5 [
  etb (.exileTop .opponents newWorlds >> .note 0 >>
    .eachPlayer .opponents (.chooseObjects .you .exile (.land &&& .ownedBy .current &&& .is (.noted 0)) 1 1) >>
    .mayPlay it playIt .forever)]
defcard 58 "Enterprise NX-01" "{3}{U}" "Legendary Artifact — Spacecraft" ([
  etb (stun T) [tgt .enemy]] ++ ship 6 4 3 [.flying, .vigilance])
defcard 59 "Federation Probe" "{U}" "Artifact Creature — Construct" 1/1 [.flying,
  wheneverModes (.enters .self) [mode (pump T 1 1) [tgt .creature], mode (surveil 1)]]
defcard 60 "Guidance Failure" "{3}{U}" "Instant" [costsLess 1 (.isA .self (.targeting (.creature &&& .attacking))),
  spell (.toLibrary T .ownersChoice) [tgt (.creature ||| spacecraft)]]
defcard 61 "Gwyndala, the Progeny" "{1}{U}" "Legendary Creature — Vau-N'Akat Advisor" 1/1 [
  etb (make 1 neuroflux >> .attach .it .self),
  act [.mana (mana! "{2}")] (.becomeCopy (field (equipment &&& .token &&& .yours)) (.target 0) [] .endOfTurn)
    [tgt (equipment &&& .yours)]]
defcard 62 "Highly Illogical" "{1}{U}" "Instant" [.kicker (mana! "{1}{U}"),
  .spell { modal := true, altText := true
           modes := [{ mode (.counterSpell T) [tgtSpell (.mvLE 2)] with cond := ~~~.kicked },
             { mode (.counterSpell T) [tgtSpell] with cond := .kicked }] }]
defcard 63 "H.M.S. Bounty, Unlikely Timeship" "{4}{U}" "Legendary Artifact — Spacecraft" ([
  etb (.may (.search .you (.tribe .whale) 1 .hand))] ++ ship 8 3 4 [.flying, hitsPlayer (.draw .you 1 >>
    .whenC (youControl (.tribe .whale) &&& ~~~.playerHas .you "began an extra turn") (.extraTurn .you))])
defcard 64 "Hoshi Sato, Exolinguist" "{4}{U}" "Legendary Creature — Human Scientist" 3/3 [
  etb (.lookAt (.top .you federation) >> .note 0 >> .chooseObjects .you .library (.is (.noted 0)) 1 1 >> .toHand it >>
    .toLibrary leftover .bottomRandom)]
defcard 65 "Humpback Whales" "{4}{U}{U}" "Creature — Whale" 5/6 [.vigilance, .ward [.mana (mana! "{2}")],
  .cycling (mana! "{2}") .basicLand]
defcard 66 "Interstellar Effigy" "{4}{U}" "Artifact Creature — Construct" 4/3 [etb (.toHand T) [tgt .enemy]]
defcard 67 "Jett Reno, Problem Solver" "{1}{U}" "Legendary Creature — Human Artificer" 1/2 [
  whenever (.taps .self) (.ite (.cmp (.stat .power .self) .ge 4) (.draw .you 1) (surveil 1)), dilemma (grow me)]
defcard 68 "Kobayashi Maru Scenario" "{1}{U}{U}" "Enchantment" [
  .triggered { event := .begins .upkeep .you, body := {
    modal := true, unchosenOnly := true
    modes := [mode (.toHand T) [upTo 1 (.enemy &&& .mvLE 3)], mode (.draw .you 2), mode (make 2 officer11),
      mode (.loseGame .you)] } }]
defcard 69 "Lieutenant Commander Data" "{2}{U}" "Legendary Artifact Creature — Android Scientist" 2/2 [
  whenever (.casts .each .noncreature) (grow me),
  act [.mana (mana! "{1}"), .removeCountersAmong 3 .creature] (.draw .you 1)]
defcard 70 "Lt. Cmdr. Geordi La Forge" "{2}{U}" "Legendary Creature — Human Artificer" 3/2 [
  static (.replacement (.putCounters (.artifact &&& .yours &&& .inZone .battlefield) (some charge) (.times 2) .you))]
defcard 71 "Make It So" "{3}{U}" "Sorcery" [
  spellModes [mode (.untap T >> .draw (.target 1) 2) [tgt .yours, tgtPlayer], mode (make 1 officer11 >> .draw .you 2)]]
defcard 72 "Marooned" "{U}" "Enchantment — Aura" [.enchant (.artifact ||| .creature),
  etb (.mayPay .you [.mana (mana! "{3}")] (.tap (.ref .attached)) .skip),
  attachedHas [.quality .staysTapped, .quality (.cant .beamUp)]]
defcard 73 "Melkotian Adjudicator" "{2}{U}" "Creature — Melkotian Advisor" 2/1 [.flying, .vigilance, dilemma (grow me)]
defcard 74 "Mr. Spock, Science Officer" "{2}{U}{U}" "Legendary Creature — Vulcan Human Scientist" 2/4 [
  static (.replacement (.draw .you (.times 2)))]
defcard 75 "Nyota Uhura, Communications" "{2}{U}" "Legendary Creature — Human Officer" 2/4 [
  static (.replacement (.asEnters (.number 0 10))),
  whenever (.casts .opponents (.stat .manaValue .eq (.notedNumber .self))) (.draw .you 1)]
defcard 76 "Open Communications" "{U}" "Sorcery" [spell (.draw .you 1), beamUp (mana! "{2}{U}")]
defcard 77 "Romulan Bird-of-Prey" "{1}{U}" "Artifact — Spacecraft" ([
  selfHas [.has .hexproof] (~~~.isA .self .creature),
  whenever (.casts .you .noncreature) (.putCounters me charge 2) (cond := ~~~.isA .self .creature)] ++ ship 8 4 4)
defcard 78 "Rules of Acquisition" "{3}{U}{U}" "Sorcery" [
  spellModes [
    mode (.eachPlayer (.controller (.target 0)) (.modify T [.control .you] .forever >> .draw .current 3))
      [tgt (.nonland &&& .theirs)],
    mode (.modify T2 [.control (.target 0)] .forever >>
      .whenC (.isA (.target 1) (.controlledBy (.target 0))) (.draw .you 3)) [tgtOpponent, tgt (.nonland &&& .yours)]]]
defcard 79 "Scotty, Miracle Worker" "{1}{U}{U}" "Legendary Creature — Human Artificer" 2/3 [
  static (.modifyIn .graveyard .owned [.beamUpForManaCost]) (.yourTurn &&& (.step .main1 ||| .step .main2))]
defcard 80 "Seven of Nine, Unassimilated" "{1}{U}" "Legendary Artifact Creature — Human Officer" 0/4 [
  atYour .main1 (.draw .you 1 >> .whenC (~~~.cmp newWorlds .ge 5) (.discard .you 1)),
  .activated { cost := [.mana (mana! "{6}{U}")], cond := .cmp newWorlds .ge 7
               body := Body.of (.modify me [.setPT (some 7) (some 9)] .forever) }]
defcard 81 "Starfleet Spanner Jockey" "{1}{U}" "Creature — Human Artificer" 3/3 [.defender,
  selfHas [.quality .attacksDespiteDefender] (.cmp (.happened (.casts .you .noncreature)) .ge 1)]
defcard 82 "Subcommander T'Pol" "{2}{U}" "Legendary Creature — Vulcan Scientist" 3/1 [.flash,
  wheneverModes (.enters .self) [mode (.counterSpell T) [tgtIn .stack .ability],
    mode (stun T) [upTo 1 (.artifact ||| .creature)]]]
defcard 83 "Suurok-Class Science Vessel" "{2}{U}" "Artifact — Spacecraft" ([etb (.draw .you 1)] ++ ship 5 3 2)
defcard 84 "Suus Mahna Practitioner" "{2}{U}" "Creature — Vulcan Officer" 3/2 [
  act (lessWorlds 4 (mana! "{U}") ++ [.tap]) (.tap T) [tgt .creature]]
defcard 85 "Test of Priorities" "{1}{U}" "Instant" [
  spellModes [mode (surveil 2 >> .draw .you 1), mode (blink T) [tgt .mine]]]
defcard 86 "Those Old Scientists" "{2}{U}" "Enchantment — Saga" [
  chapter [1] (.draw .you 2 >> .discard .you 2),
  chapter [2] (.toHand T) [ECL.fromYard (.artifact ||| .instantOrSorcery) 0],
  chapter [3] (.toLibrary T .shuffled) [tgtIn .graveyard .any 0 2]]
defcard 87 "V'Ger, the Intruder" "{6}{U}" "Legendary Artifact Creature — Construct" 5/7 [.flying,
  wheneverModes (.either (.enters .self) (.attacks .self)) [mode (lookAtHand >> .draw .you 1) [tgtOpponent],
    mode (.modify (field .enemy) [.modPT (-1) 0] .untilYourNextTurn)]]
defcard 88 "Vulcan Mind-Meld" "{U}" "Sorcery" [
  spell (.consider (.top .you 1) >>
    .as (.target 0) (.lookAt it >> .exileFaceDown it (some .you) >>
      .mayPlay it { playIt with anyMana := true } .forever) >>
    .lookAt (.top (.target 0) 2) >> .exileFaceDown it (some .you) >>
    .mayPlay it { playIt with anyMana := true } .forever) [tgtOpponent]]
defcard 89 "Wesley Crusher, Starfleet Cadet" "{2}{U}{U}" "Legendary Creature — Human Officer" 2/2 [.flash,
  whenModes (.enters .self) [
    mode (.mayPay (.controller (.target 0)) [.mana (mana! "{2}")] .skip (.counterSpell T)) [tgtSpell .noncreature],
    mode (.toHand T) [tgt (.creature &&& .mvLE 2)], mode (gain T [.quality .cantBeBlocked]) [tgt .creature],
    mode (.draw (.target 0) 2 >> .discard (.target 0) 2) [tgtPlayer]] 2 2]
defcard 90 "Zefram Cochrane, Warp Pioneer" "{2}{U}" "Legendary Creature — Human Pilot" 2/3 [
  static (.player .you .lookAtTop),
  static (.permission { zone := .library, topOnly := true, filter := .artifact &&& .owned, oncePerTurn := true
                        cond := .yourTurn }),
  static (.replacement (.entersWithCounters (spacecraft &&& .yours) charge 2))]

end MTG.Cards.TRK
