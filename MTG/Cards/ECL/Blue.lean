import MTG.Cards.FDN.Blue
import MTG.Cards.ECL.Tokens

/-! # Lorwyn Eclipsed: blue cards -/

namespace MTG.Cards.ECL

/-- "deals combat damage to a player or planeswalker" -/
def connects (f : Filter) : Trigger := .dealsDamage f (some .planeswalker) (some .each) (some true)

defcard 44 "Aquitect's Defenses" "{1}{U}" "Enchantment — Aura" [.flash, .enchant .mine,
  etb (gain (.ref .attached) [.has .hexproof]), attachedGets 1 2]
defcard 45 "Blossombind" "{1}{U}" "Enchantment — Aura" [.enchant .creature,
  etb (.tap (.ref .attached)), attachedHas [.quality .cantUntap, .quality .cantHaveCounters]]
defcard 46 "Champions of the Shoal" "{3}{U}" "Creature — Merfolk Soldier" 4/6 (champion .merfolk ++ [
  whenever (.either (.enters .self) (.taps .self)) (.tap T >> .putCounters T .stun 1) [upTo 1 .creature]])
defcard 47 "Disruptor of Currents" "{3}{U}{U}" "Creature — Merfolk Wizard" 3/3 [.flash, convoke,
  etb (.toHand T) [upTo 1 (.nonland &&& .other)]]
defcard 48 "Flitterwing Nuisance" "{U}" "Creature — Faerie Rogue" 2/2 [.flying, entersWith 1 .m1m1,
  act [.mana (mana! "{2}{U}"), removeCounter]
    (.delayed (connects .mine) (Body.of (.draw .you 1)) (once := false) .endOfTurn)]
defcard 49 "Glamer Gifter" "{1}{U}" "Creature — Faerie Wizard" 1/2 [.flash, .flying,
  etb (gain T [.setPT (some 4) (some 4), .allCreatureTypes]) [upTo 1 (.creature &&& .other)]]
defcard 50 "Glamermite" "{2}{U}" "Creature — Faerie Rogue" 2/2 [.flash, .flying,
  wheneverModes (.enters .self) [mode (.tap T) [tgt .creature], mode (.untap T) [tgt .creature]]]
defcard 51 "Glen Elendra Guardian" "{2}{U}" "Creature — Faerie Wizard" 3/4 [.flash, .flying,
  entersWith 1 .m1m1,
  act [.mana (mana! "{1}{U}"), removeCounter]
    (.counterSpell T >> .as (.controller (.target 0)) (.draw .you 1)) [tgtSpell .noncreature]]
defcard 52 "Glen Elendra's Answer" "{2}{U}{U}" "Instant" [cantBeCountered,
  spell (.counterSpell (.all .stack .theirs) >> make .thatMuch faerie11)]
defcard 53 "Gravelgill Scoundrel" "{1}{U}" "Creature — Merfolk Rogue" 1/3 [.vigilance,
  attacks (.mayPay .you [.tapOthers 1 (.creature &&& .other)] (gain me [.quality .cantBeBlocked]) .skip)]
defcard 54 "Harmonized Crescendo" "{4}{U}{U}" "Instant" [convoke,
  spell (.chooseValue .creatureType >> .draw .you (countField (.yours &&& .chosenType)))]
defcard 55 "Illusion Spinners" "{4}{U}" "Creature — Faerie Wizard" 4/3 [
  staticIn everywhere (.player .you (.flashFor .self)) (youControl (.tribe .faerie)), .flying,
  selfHas [.has .hexproof] (.isA .self (~~~.tapped))]
defcard 56 "Kulrath Mystic" "{2}{U}" "Creature — Elemental Wizard" 2/4 [
  whenever (.casts .you (.stat .manaValue .ge 4)) (pump me 2 0 [.has .vigilance])]
defcard 57 "Loch Mare" "{1}{U}" "Creature — Horse Serpent" 4/5 [entersWith 3 .m1m1,
  act [.mana (mana! "{1}{U}"), removeCounter] (.draw .you 1),
  act [.mana (mana! "{2}{U}"), removeCounter 2] (.tap T >> .putCounters T .stun 1) [tgt .creature]]
defcard 58 "Lofty Dreams" "{3}{U}{U}" "Enchantment — Aura" [convoke, .enchant .creature,
  etb (.draw .you 1), attachedGets 2 2 [.has .flying]]
defcard 59 "Mirrorform" "{4}{U}{U}" "Instant" [
  spell (.becomeCopy (field (.yours &&& .nonland)) .target [] .forever)
    [tgt (~~~.subtype (.enchantment .aura))]]
defcard 60 "Noggle the Mind" "{1}{U}" "Enchantment — Aura" [.flash, .enchant .creature,
  attachedHas [.loseAllAbilities, .setSubtypes [.creature .noggle], .setColors [], .setPT (some 1) (some 1)]]
defcard 61 "Oko, Lorwyn Liege" "{2}{U}" "Legendary Planeswalker — Oko" loyalty 3 [turnsFor (mana! "{G}"),
    loyalty 2 (.modify T [.allCreatureTypes] .forever) [upTo 1 .creature],
    loyalty 1 (.modify T [.modPT (-2) 0] .untilYourNextTurn) [tgt .creature]]
  back "Oko, Shadowmoor Scion" "G" "Legendary Planeswalker — Oko" loyalty 3 [turnsFor (mana! "{U}"),
    loyalty (-1) (.mill .you 3 >> .note 0 >>
      .chooseObjects .you .graveyard (.is (.noted 0) &&& .permanentCard) 0 1 >> .toHand it),
    loyalty (-3) (make 2 elk33),
    loyalty (-6) (.chooseValue .creatureType >>
      .emblem .you [teamGets (.mine &&& .chosenType) 3 3 [.has .vigilance, .has .hexproof]])]
defcard 62 "Omni-Changeling" "{3}{U}{U}" "Creature — Shapeshifter" 0/0 [changeling, convoke,
  static (.replacement (.entersAsCopy .creature [.addAbility changeling] []))]
defcard 63 "Pestered Wellguard" "{3}{U}" "Creature — Merfolk Soldier" 3/2 [
  whenever (.taps .self) (make 1 faerie11)]
defcard 64 "Rime Chill" "{6}{U}" "Instant" [costsLess vivid,
  spell (.tap T >> .putCounters T .stun 1 >> .draw .you 1) [upTo 2 .creature]]
defcard 65 "Rimefire Torque" "{1}{U}" "Artifact" [static (.replacement (.asEnters .creatureType)),
  whenever (.enters (.yours &&& .chosenType)) (.putCounters me (.named "charge") 1),
  act [.tap, .removeCounters (.named "charge") 3]
    (.delayed (.casts .you .instantOrSorcery) (Body.of (.copySpell .event 1)) (once := true) .endOfTurn)]
defcard 66 "Rimekin Recluse" "{2}{U}" "Creature — Elemental Wizard" 3/2 [
  etb (.toHand T) [upTo 1 (.creature &&& .other)]]
reprint 67 "Run Away Together"
defcard 68 "Shinestriker" "{4}{U}{U}" "Creature — Elemental" 3/3 [.flying, etb (.draw .you vivid)]
defcard 69 "Silvergill Mentor" "{1}{U}" "Creature — Merfolk Wizard" 2/1 [
  alsoPay (.either (.behold (.tribe .merfolk)) (.mana (mana! "{2}"))), etb (make 1 merfolk11)]
defcard 70 "Silvergill Peddler" "{2}{U}" "Creature — Merfolk Citizen" 2/3 [whenever (.taps .self) loot]
defcard 71 "Spell Snare" "{U}" "Instant" [spell (.counterSpell T) [tgtSpell (.stat .manaValue .eq 2)]]
defcard 72 "Stratosoarer" "{4}{U}" "Creature — Elemental" 3/5 [.flying,
  etb (gain T [.has .flying]) [tgt .creature], .cycling (mana! "{1}{U}") .basicLand]
defcard 73 "Summit Sentinel" "{1}{U}" "Creature — Elemental Soldier" 1/3 [dies (.draw .you 1)]
defcard 74 "Sunderflock" "{7}{U}{U}" "Creature — Elemental" 5/5 [
  costsLess (.greatest .manaValue (field (.tribe .elemental &&& .yours))), .flying,
  etb (.toHand (field (.creature &&& ~~~.tribe .elemental))) (cond := .wasCast)]
defcard 75 "Swat Away" "{2}{U}{U}" "Instant" [
  costsLess 2 (.cmp (countField (.creature &&& .attackingPlayer .you)) .ge 1),
  spell (.toLibrary T .ownersChoice) [{ filter := some (.creature ||| .spell), orSpell := true }]]
defcard 76 "Sygg, Wanderwine Wisdom" "{1}{U}" "Legendary Creature — Merfolk Wizard" 2/2 [
    selfHas [.quality .cantBeBlocked],
    arrives (gain T [.addAbility (whenever (connects .self) (.draw .you 1))]) [tgt .creature],
    turnsFor (mana! "{W}")]
  back "Sygg, Wanderbrine Shield" "W" "Legendary Creature — Merfolk Rogue" 2/2 [
    selfHas [.quality .cantBeBlocked],
    whenever (.transforms .self) (.modify T (Color.all.map fun k => .addAbility (.protection (.color k)))
      .untilYourNextTurn) [tgt .mine],
    turnsFor (mana! "{U}")]
defcard 77 "Tanufel Rimespeaker" "{3}{U}" "Creature — Elemental Wizard" 2/4 [
  whenever (.casts .you (.stat .manaValue .ge 4)) (.draw .you 1)]
defcard 78 "Temporal Cleansing" "{3}{U}" "Sorcery" [convoke,
  spell (.choose (.owner .target) "second from the top" (.toLibrary T (.nth 2)) "bottom" (.toLibrary T .bottom))
    [tgt .nonland]]
defcard 79 "Thirst for Identity" "{2}{U}" "Instant" [
  spell (.draw .you 3 >> .mayDo .you (.discard .you 1 .creature) .skip (.discard .you 2))]
defcard 80 "Unexpected Assistance" "{3}{U}{U}" "Instant" [convoke,
  spell (.draw .you 3 >> .discard .you 1)]
defcard 81 "Unwelcome Sprite" "{1}{U}" "Creature — Faerie Rogue" 2/1 [.flying,
  whenever (.casts .you .any) (surveil 2) (given := ~~~.yourTurn)]
defcard 82 "Wanderwine Distracter" "{3}{U}" "Creature — Merfolk Wizard" 4/3 [
  whenever (.taps .self) (pump T (-3) 0) [tgt .enemy]]
defcard 83 "Wanderwine Farewell" "{5}{U}{U}" "Kindred Sorcery — Merfolk" [convoke,
  spell (.toHand T >> .whenC (youControl (.tribe .merfolk)) (make .thatMuch merfolk11))
    [tgt .nonland 1 2]]
defcard 84 "Wild Unraveling" "{U}{U}" "Instant" [alsoPay (.either (.blight 2) (.mana (mana! "{1}"))),
  spell (.counterSpell T) [tgtSpell]]

end MTG.Cards.ECL
