import MTG.Cards.Registry
import MTG.Cards.TRK.Tokens

/-! # Star Trek: green cards -/

namespace MTG.Cards.TRK
open Filter Ability

/-- a tapped basic land or Planet from your library -/
def terraform : Effect := .search .you (.basicLand ||| planet) 1 .battlefield (tapped := true)

defcard 182 "Adversary by Algorithm" "{2}{G}" "Sorcery" [spell (make 1 illusion33), beamUp (mana! "{3}{G}")]
defcard 183 "Amok Time" "{2}{G}" "Enchantment — Saga" [
  chapter [1] (.fight (.target 0) (.target 1)) [tgt .mine, upTo 1 .enemy], chapter [2] (.gainLife .you 3),
  chapter [3] (.toHand T) [ECL.fromYard .creature]]
defcard 184 "Astute Terraformer" "{1}{G}" "Creature — Vulcan Scientist" 2/2 [
  .activated { cost := lessWorlds 6, body := Body.of (pump me 2 2), perTurn := some 1 }]
defcard 185 "Branching Timeline" "{6}{G}{G}" "Sorcery" [
  spell (.reveal (.top .you newWorlds) >> .note 0 >> .toBattlefield (.only it .permanentCard) (tapped := true) >>
    .toLibrary leftover .bottomRandom)]
defcard 186 "Captain Jonathan Archer" "{2}{G}" "Legendary Creature — Human Officer" 3/3 [etb (make 1 porthos),
  actSorcery [.mana (mana! "{G}"), .tap] (pump T federation federation) [tgt .mine]]
defcard 187 "Captain Kathryn Janeway" "{3}{G}" "Legendary Creature — Human Officer" 2/3 [
  static (.player .you (.extraLands 1)), whenever (.enters (.self ||| .mine)) (Act.explore .event)]
defcard 188 "Captain Pike, Fullness of Time" "{1}{G}{G}" "Legendary Creature — Human Officer Scout" 0/0 [
  staticIn everywhere (.defines [.setPT (some newWorlds) (some newWorlds)]), static (.player .you .lookAtTop),
  static (.permission { zone := .library, topOnly := true, filter := .owned, lands := true, spells := false })]
defcard 189 "Cold-Blooded Crew" "{4}{G}{G}" "Creature — Gorn Warrior" 4/4 [etb (grow T 2) [tgt .creature],
  selfHas [.quality (.cantBeBlockedBy (.creature &&& .powerLE 2))], .cycling (mana! "{2}") .basicLand]
defcard 190 "Common Goal" "{1}{G}" "Sorcery" [
  spell (.damage (.target 0) (some T2) none (.stat .power .current)) [tgt .mine 1 2, tgt .enemy]]
defcard 191 "Culber and Stamets, Star-Crossed" "{3}{G}" "Legendary Creature — Human Doctor Artificer" 3/4 [
  wheneverModes (.enters .self) [mode (grow T) [tgt .creature], mode (.addMana (.anyOneColor 2))]]
defcard 192 "Dathon and Picard at El-Adrel" "{2}{G}" "Instant" [
  spellModes [mode (pump T 3 3 [.has .trample]) [tgt .creature],
    mode (.sacrifice .opponents 1 (.nontoken &&& (.artifact ||| .enchantment)))]]
defcard 193 "David and Carol Marcus, Creators" "{2}{G}" "Legendary Creature — Human Scientist" 1/3 [
  etb (make 1 newPlanet true)]
defcard 194 "Dominion Assault Force" "{3}{G}" "Creature — Jem'Hadar Warrior" 4/4 [.vigilance,
  wheneverModes (.enters .self) [mode (.exile T) [tgtIn .graveyard .any], mode (surveil 1)]]
defcard 195 "Dominion Supervisor" "{2}{G}" "Creature — Vorta Doctor" 3/1 [etb (grow T) [tgt .creature],
  teamHas (.mine &&& .anyCounter) [.has .trample]]
defcard 196 "Dr. Joseph M'Benga" "{2}{G}{G}" "Legendary Creature — Human Doctor" 3/3 [
  teamHas (.other &&& .mine &&& .anyCounter) [.has .hexproof],
  static (.replacement (.putCounters (.mine &&& .inZone .battlefield) none (.times 2) .you))]
defcard 197 "Dr. Leonard \"Bones\" McCoy" "{1}{G}{G}" "Legendary Creature — Human Doctor" 3/2 [.flash,
  wheneverModes (.enters .self) [mode (.toHand T) [ECL.fromYard (.permanentCard &&& ~~~.tribe .doctor)],
    mode (.delayed (.dies (.is (.target 0))) (Body.of (.consider (.ref .eventCard) >> .note 0 >>
      .delayed (.begins .endStep .each)
        (Body.of (.toBattlefield (.ref (.noted 0)) (counters := [(.p1p1, 1)]))))) true .endOfTurn)
      [upTo 1 (.other &&& .creature)]]]
defcard 198 "Final Frontier" "{2}{G}" "Sorcery" [spell terraform, beamUp (mana! "{1}{G}")]
defcard 199 "First Contact" "{1}{G}" "Instant" [
  spell (.mill .you 4 >> ECL.fromAmong .permanentCard (.toHand it) >> .whenC .firstSpellOfGame (.gainLife .you 2))]
defcard 200 "Genesis Device" "{2}{G}" "Legendary Artifact" [etb terraform,
  actSorcery [.mana (mana! "{3}{G}{G}"), .tap, .sacrificeSelf]
    (.chooseObjects .you .battlefield (.land &&& .yours) 0 anyNumber >> .sacrificeThose it >>
      .search .you .land .thatMuch .battlefield (tapped := true))]
defcard 201 "Holo-Engineer" "{2}{G}{G}" "Creature — Human Artificer" 3/3 [etb (make 1 illusion33),
  static (.replacement (.tokensAre .any illusion33))]
defcard 202 "Hologram Stalker" "{4}{G}{G}" "Creature — Hirogen Warrior" 2/2 [etb (.toHand T) [ECL.fromYard .permanentCard],
  whenever (.goes .owned (some .graveyard) none) (make 1 illusion33) (perTurn := some 1)]
defcard 203 "I'm a Doctor, Not a . . ." "{G}" "Instant" [
  spell (grow T >> .untap T >> pump T 1 1 [.setSubtypes [.creature .doctor]]) [tgt .mine]]
defcard 204 "Jadzia Dax, Living Legacy" "{1}{G}" "Legendary Creature — Trill Scientist" 0/1 [
  atYour .main1 (grow me >> .addMana (.many (.allCounters .self) (.color .green))),
  .activated { cost := [.mana (mana! "{2}{G}"), .discardSelf], zone := .hand, body := Body.of (grow T 2) [tgt .creature] }]
defcard 205 "Jake Sisko, War Correspondent" "{1}{G}" "Legendary Creature — Human Citizen" 2/2 [
  landfall (.gainLife .you 1 >> .whenC (.cmp .timesResolved .eq 2) (Act.investigate 1))]
defcard 206 "MACO Strike Team" "{G}" "Creature — Human Soldier" 2/1 [
  -- a creature card in your graveyard isn't a creature you control
  whenever (.becomesTarget .mine .opponents) (make 1 officer11 true) (given := .isA .event (.inZone .battlefield))]
defcard 207 "Moopsy" "{G}" "Creature — Beast" 1/1 [.deathtouch, act [.mana (mana! "{2}")] (gain me [.has .reach])]
defcard 208 "Mugato" "{3}{G}{G}" "Creature — Ape Beast" 6/6 [.reach, .vigilance, .deathtouch]
defcard 209 "Neelix, Moral Support" "{1}{G}" "Legendary Creature — Talaxian Advisor" 1/1 [etb (make 1 food),
  whenever (.gainsLife .you) (grow me)]
defcard 210 "Photosynthetic Physician" "{4}{G}" "Creature — Plant Doctor" 5/5 [.reach,
  .activated { cost := [.mana (mana! "{G}"), .exileSelf], zone := .graveyard, sorcerySpeed := true
               body := Body.of (make 1 officer11) }]
defcard 211 "Rok-Tahk, Budding Scientist" "{4}{G}{G}" "Legendary Creature — Brikar Scientist" 5/5 [
  teamHas .mine [.addAbility (tapFor [.color .green, .color .green])], etb (make 1 murf)]
defcard 212 "Saru, Unthreatened" "{2}{G}" "Legendary Creature — Kelpien Officer" 3/2 [.flash,
  etb (gain T [.has .hexproof]) [tgt (.other &&& .mine)]]
defcard 213 "Saurian Explorer" "{3}{G}" "Creature — Dinosaur Scout" 4/3 [landfall (pump me 2 2),
  actSorcery [.mana (mana! "{6}")] (make 1 newPlanet true)]
defcard 214 "Species 8472" "{4}{G}{G}" "Creature — Insect Beast" 7/5 [etb (.gainLife .you newWorlds),
  selfHas [.quality (.cantBeBlockedBy (.artifact &&& .creature)),
    .quality (.cantBeTargetedBy (.ability &&& .theirs &&& .fromSource .artifact))]]
defcard 215 "Stable Wormhole" "{2}{G}" "Enchantment" [whenever (.playerAttacks .you .any 1) (make 1 newPlanet true)]
defcard 216 "Support Mission" "{2}{G}" "Enchantment" [
  whenever (.enters .mine) (.putCounters me quest 1 >> grow (.ref .event) (.ite (quests 5) 2 1))]
defcard 217 "Sylvia Tilly, Joy of Discovery" "{2}{G}" "Legendary Creature — Human Scientist Artificer" 2/2 [etb (surveil 2),
  atYour .beginCombat (.mayPay .you [.mana (mana! "{1}"), .exileFrom .graveyard 1 .any]
    (.whenYouDo (Body.of (grow T) [tgt .creature])) .skip)]
defcard 218 "Syndicate Liquidators" "{4}{G}" "Creature — Orion Pirate" 4/4 [.trample, landfall (grow T 2) [tgt .mine]]
defcard 219 "Temporal Conqueror" "{2}{G}" "Creature — Na'kuhl Warrior" 2/3 [
  etb (.mill .you 3 >> .chooseObjects .you .graveyard (.land &&& .owned) 1 1 >>
    .ite (.cmp .thatMuch .ge 1) (.toHand it) (make 1 treasure))]
defcard 220 "Test of Courage" "{G}" "Instant" [
  spellModes [mode (.exile T >> .gainLife .you 2) [tgtIn .graveyard .any],
    mode (.destroy T) [tgt ((.artifact ||| .enchantment) &&& .mvLE 3)]]]
defcard 221 "U.S.S. Discovery, at Black Alert" "{3}{G}{G}" "Legendary Artifact — Spacecraft" ([
  whenever (.either (.enters .self) (.attacks .self)) (Act.discover 5)] ++ ship 6 5 5)
defcard 222 "U.S.S. Voyager, Lone Wanderer" "{3}{G}" "Legendary Artifact — Spacecraft" ([
  etb (twoLands (tapped := true))] ++ ship 8 3 3 [.flying, .vigilance])
defcard 223 "Warp Speed" "{2}{G}" "Enchantment" [static (.replacement (.entersUntapped (.land &&& .yours))),
  etb (.search .you (.basicLand ||| planet) 1 .hand), act (lessWorlds 7 (mana! "{U}{U}") ++ [.sacrificeSelf]) (.draw .you 2)]
defcard 224 "Xenobotanist" "{1}{G}" "Creature — Vulcan Scientist" 1/3 [tapForAny]
defcard 225 "Xindi Surveyors" "{2}{G}" "Creature — Xindi Scientist" 3/2 [landfall (grow me)]

end MTG.Cards.TRK
