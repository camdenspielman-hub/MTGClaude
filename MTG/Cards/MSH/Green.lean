import MTG.Cards.Registry
import MTG.Cards.FDN.Green
import MTG.Cards.MSH.Tokens

/-! # Marvel Super Heroes: green cards -/

namespace MTG.Cards.MSH
open Filter Ability

defcard 161 "Ant-Man's Army" "{2}{G}" "Creature — Insect" 3/2 [
  etb (.choose .you "Food" (make 1 food) "Treasure" (make 1 treasure))]
defcard 162 "Call Damage Control" "{1}{G}" "Sorcery" [
  -- both cards are returned at the same time, so the first of two modes only notes its target (and that it
  -- has been carried out); one card can also be the target of both
  let back (f : Filter) : Mode := mode (.consider (.union (.ref (.noted 0)) T) >> .note 0 >>
    .ite (.isA .self (.withTargets 2) &&& ~~~(.isA (.noted 1) .any)) (.consider me >> .note 1)
      (.toHand (.ref (.noted 0)))) [tgtIn .graveyard (f &&& .owned)]
  spellModes [back .artifact, back .creature, back .enchantment, back .land] 0 2]
defcard 163 "Claim the Kingdom" "{1}{G}" "Enchantment — Plan" [landfall (grow T >> plan) [tgt .mine],
  planWhenDone 4 (.putCounters T (.keyword .indestructible) 1) [tgt .mine]]
defcard 164 "Doc Samson, Super Psychiatrist" "{4}{G}" "Legendary Creature — Gamma Doctor Hero" 3/6 [
  static (.replacement (.putCounters .yours none (.plus 1) .you)),
  act [.tap] (.addMana (.anyOneColor (.stat .power .self)))]
defcard 165 "Earth's Mightiest Heroes" "{4}{G}{G}" "Sorcery" [teamwork 5,
  spell (.dig 8 .creature (.ite team anyNumber 1) .battlefield .graveyard (reveal := true))]
defcard 166 "Epic Fight" "{2}{G}" "Sorcery" [
  spellModes [mode (pump T (.stat .power .target) (.stat .toughness .target)) [tgt .creature],
    mode (.fight .target (.target 1)) [tgt .mine, tgt .enemy]] 1 2]
reprint 167 "Giant Growth"
defcard 168 "Go Nuts!" "{G}" "Sorcery" [teamwork 3,
  teamModes [mode (grow T) [tgt .creature], mode (.fight .target (.target 1)) [tgt .mine, tgt .enemy]]]
defcard 169 "Guerrilla Gorilla" "{1}{G}" "Creature — Ape Soldier Hero" 2/2 [.reach,
  actSorcery [.sacrificeSelf] (.destroy T) [tgt (.noncreature &&& (.artifact ||| .enchantment))]]
defcard 170 "Hellcat, Undying Vigilante" "{G}{G}" "Legendary Creature — Human Hero" 2/2 [.haste,
  dies (.toBattlefield (.ref .eventCard) (counters := [(.p1p1, 1)]) >>
    .modify it [.loseAllAbilities, .has .haste] .forever)]
defcard 171 "Hercules, Prince of Power" "{2}{G}" "Legendary Creature — Demigod Warrior Hero" 3/3 [
  powers (mana! "{4}{G}") (grow me >> gain me [.has .vigilance, .has .indestructible, .has .haste])]
defcard 172 "Heroic Feast" "{2}{G}" "Enchantment" [etb (make 1 food),
  whenever (.gainsLife .you) (grow T) [upTo .eventAmount .mine]]
defcard 173 "Hulkling, Burgeoning Bruiser" "{2}{G}" "Legendary Creature — Kree Skrull Hero" 2/3 [.vigilance,
  whenever (.enters (.mine &&& .other)) (grow me) (cond := .cmp (.stat .power .event) .gt (.stat .power .self) |||
    .cmp (.stat .toughness .event) .gt (.stat .toughness .self))]
defcard 174 "Ka-Zar of the Savage Land" "{4}{G}" "Legendary Creature — Human Barbarian Hero" 3/2 [
  static (.player .you .lookAtTop),
  static (.permission { zone := .library, topOnly := true, filter := .land &&& .owned, lands := true, spells := false }),
  etb (make 1 zabu)]
defcard 175 "Knight of Wundagore" "{1}{G}" "Creature — Cat Knight Villain" 2/1 [.trample,
  whenever (.countersPut .you (some .p1p1) (.creature &&& .other)) (grow me) (perTurn := some 1)]
defcard 176 "Mister Hyde, Monster Within" "{2}{G}" "Legendary Creature — Human Villain" 2/2 [
  wheneverModes (.begins .upkeep .you) [mode (grow me),
    mode (.removeAmong (field .mine) 1 1 >> .whenC (.isA .it .any) (.draw .you 1))]]
defcard 177 "Mole Man, Moloid Master" "{2}{G}" "Legendary Creature — Human Villain" 1/1 [
  static (.permission { zone := .graveyard, filter := .land &&& .owned, lands := true, spells := false }),
  landfall (make 1 moloid)]
defcard 178 "Pet Avengers" "{3}{G}" "Creature — Dragon Cat Dog Bird Frog Hero" 4/4 [.reach,
  powers (mana! "{6}{G}") (grow me >> make 1 hero32)]
defcard 179 "Powerful Broker" "{2}{G}" "Creature — Human Villain" 3/3 [
  actSorcery [.tap] (.addEachCounter T (some .target)) [{ filter := some .any, players := some .each }]]
defcard 180 "Punishing Punch" "{2}{G}" "Instant" [costsLess 2 twoDead,
  spell (.damage .target (some T2) none (2 * .stat .power .target)) [tgt .mine, tgt .enemy]]
defcard 181 "Rapid Rescue" "{G}" "Instant" [
  spell (.mill .you 2 >> ECL.fromAmong .permanentCard (.toHand it) >> .gainLife .you 2)]
defcard 182 "Reptil, Dinomorpher" "{G}" "Legendary Creature — Human Hero" 1/2 [
  let becomes (p t : Amount) (ks : List KeywordKind) : Effect := gain me
    ([.setSubtypes [.creature .dinosaur, .creature .hero], .setPT (some p) (some t)] ++ ks.map .has)
  act [.mana (mana! "{3}")] (becomes 3 5 [.reach, .vigilance]),
  let becomes (p t : Amount) (ks : List KeywordKind) : Effect := gain me
    ([.setSubtypes [.creature .dinosaur, .creature .hero], .setPT (some p) (some t)] ++ ks.map .has)
  act [.mana (mana! "{6}")] (becomes 6 6 [.trample])]
defcard 183 "Restorative Technique" "{2}{G}" "Sorcery" [
  spell (.gainLife .target 2 >> .search .target .basicLand 1 .battlefield (tapped := true) >> grow T2)
    [tgtPlayer, upTo 1 .creature]]
defcard 184 "Rick Jones, Destined Sidekick" "{G}" "Legendary Creature — Human Advisor" 0/3 [
  act [.mana (mana! "{3}"), .tap] (.mill .you 4 >> ECL.fromAmong (hero ||| .enchantment) (.toHand it))]
defcard 185 "Savage Land Dinosaur" "{4}{G}{G}" "Creature — Dinosaur" 7/6 [.trample, basicLandcycling]
defcard 186 "Serpent Specialist" "{G}" "Creature — Human Snake Villain" 1/1 [.deathtouch,
  powers (mana! "{3}{G}") (grow me 2)]
defcard 187 "Shang-Chi, Master of Kung Fu" "{1}{G}" "Legendary Creature — Human Warrior Hero" 2/2 [
  teamHas .mine [.quality .readyToActivate],
  act [.tap] (.addMana (.anyOneColor 2) { onlyCast := some (~~~.any), orActivate := some .creature })]
defcard 188 "She-Hulk, Jade Defender" "{3}{G}" "Legendary Creature — Gamma Hero" 4/4 [.reach, .trample,
  powers (mana! "{4}{G}{G}") (.destroy T >> grow me) [upTo 1 (.artifact ||| .enchantment)]]
defcard 189 "Super Strength" "{4}{G}" "Enchantment — Aura" [.enchant .creature,
  attachedGets 4 4 [.has .trample, .addAbility ward1]]
defcard 190 "The Thing, Ben Grimm" "{5}{G}" "Legendary Creature — Human Hero" 7/7 [.trample,
  whenever (.perPlayer (.dealsDamage (hero &&& .yours) none (some .each) none)) (grow me 2)]
defcard 191 "Tigra, Feline Fury" "{1}{G}" "Legendary Creature — Cat Human Hero" 2/1 [.flash, .trample,
  whenever (.gainsLife .you) (grow me)]
defcard 192 "Training Regimen" "{3}{G}" "Enchantment" [teamHas (.mine &&& .withP1P1) [.has .trample],
  atYour .beginCombat (grow T) [tgt .mine]]
defcard 193 "The Unbeatable Squirrel Girl" "{1}{G}{G}{G}" "Legendary Creature — Squirrel Human Hero" 4/4 [
  whenever (.either (.enters .self) (.attacks .self)) (make 1 squirrel11),
  act [.mana (mana! "{1}{G}{G}{G}")] (make (countField (.tribe .squirrel &&& .yours)) squirrel11)]
defcard 194 "Undercover Skrull" "{1}{G}" "Creature — Skrull Shapeshifter Villain" 1/1 [
  selfGets 2 2 [.allCreatureTypes] twoDead, tapForAny]
defcard 195 "Wakandan Royal Guard" "{4}{G}" "Creature — Human Soldier Hero" 4/4 [.vigilance,
  etb (grow T (.ite (.isA .target (hero &&& .other)) 2 1)) [tgt .creature]]
defcard 196 "White Tiger, Ava Ayala" "{1}{G}" "Legendary Creature — Human Hero" 2/2 [
  powers (mana! "{5}{G}") (grow me >> make 1 tigerGod)]
defcard 197 "World War Hulk" "{3}{G}{G}" "Enchantment — Saga" [
  chapter [1] (.nextSpellFree (.creature &&& (.color .red ||| .color .green)) .endOfTurn),
  chapter [2] (grow T 3) [tgt .mine],
  chapter [3] (pump T (.stat .power .target) (.stat .toughness .target) [.has .trample]) [tgt .mine]]

end MTG.Cards.MSH
