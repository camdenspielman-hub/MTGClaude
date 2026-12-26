import MTG.Cards.FDN.Tokens

/-! # Foundations: black (main set) -/

namespace MTG.Cards.FDN

defcard 54 "Abyssal Harvester" "{1}{B}{B}" "Creature — Demon Warlock" 3/2 [
  act [.tap] (.exile T >> .createCopy .you 1 (.target 0) [.addSubtypes [.creature .nightmare]] >>
      .note 0 >> .exile (field (.token &&& .tribe .nightmare &&& .yours &&& ~~~(.is (.noted 0)))))
    [tgtIn .graveyard (.creature &&& .arrivedThisTurn)]]
defcard 55 "Arbiter of Woe" "{4}{B}{B}" "Creature — Demon" 5/4 [
  staticIn [.stack] (.additionalCost [.sacrifice 1 .creature]), .flying,
  etb (.discard .opponents 1 >> .loseLife .opponents 2 >> .draw .you 1 >> .gainLife .you 2)]
defcard 56 "Billowing Shriekmass" "{3}{B}" "Creature — Spirit" 2/3 [.flying, etb (.mill .you 3),
  selfGets 2 1 [] threshold]
defcard 57 "Blasphemous Edict" "{3}{B}{B}" "Sorcery" [
  staticIn [.hand] (.permission { cost := .alternative [.mana (mana! "{B}")]
                                  cond := .cmp (countField .creature) .ge 13 }),
  spell (.sacrifice .each 13 .creature)]
defcard 58 "Bloodthirsty Conqueror" "{3}{B}{B}" "Creature — Vampire Knight" 5/5 [.flying, .deathtouch,
  whenever (.losesLife .opponents) (.gainLife .you .eventAmount)]
defcard 59 "Crypt Feaster" "{3}{B}" "Creature — Zombie" 3/4 [.menace,
  attacks (pump me 2 0) (cond := threshold)]
defcard 60 "Gutless Plunderer" "{2}{B}" "Creature — Skeleton Pirate" 2/2 [.deathtouch,
  etb (.digKeepTop 3) (cond := .youAttackedThisTurn)]
defcard 61 "High-Society Hunter" "{3}{B}{B}" "Creature — Vampire Noble" 5/3 [.flying,
  attacks (.may (.sacrifice .you 1 (.creature &&& .other)) (grow me)),
  whenever (.dies (.creature &&& .nontoken &&& .other)) (.draw .you 1)]
defcard 62 "Hungry Ghoul" "{1}{B}" "Creature — Zombie" 2/2 [
  act [.mana (mana! "{1}"), .sacrifice 1 (.creature &&& .other)] (grow me)]
defcard 63 "Infernal Vessel" "{2}{B}" "Creature — Human Cleric" 2/1 [
  dies (.toBattlefield (.ref .eventCard) (counters := [(.p1p1, 2)])
      (mods := [.addSubtypes [.creature .demon]]))
    (cond := .isA .event (~~~(.tribe .demon)))]
defcard 64 "Infestation Sage" "{B}" "Creature — Elf Warlock" 1/1 [dies (make 1 insect11)]
defcard 65 "Midnight Snack" "{2}{B}" "Enchantment" [
  atYour .endStep (make 1 food) (cond := .youAttackedThisTurn),
  act [.mana (mana! "{2}{B}"), .sacrificeSelf] (.loseLife (.target 0) (.thisTurn .lifeGained .you))
    [tgtOpponent]]
defcard 66 "Nine-Lives Familiar" "{1}{B}{B}" "Creature — Cat" 1/1 [
  entersWith 8 (.named "revival") .wasCast,
  dies (.delayed (.begins .endStep .each) (Body.of (.toBattlefield (.ref .eventCard)
      (counters := [(.named "revival", .counters (.named "revival") .event - 1)]))))
    (cond := .cmp (.counters (.named "revival") .event) .ge 1)]
defcard 67 "Revenge of the Rats" "{2}{B}{B}" "Sorcery" [
  spell (make (countYard .creature) rat11 (tapped := true)), .flashback [.mana (mana! "{2}{B}{B}")]]
defcard 68 "Sanguine Syphoner" "{1}{B}" "Creature — Vampire Warlock" 1/3 [attacks (drain 1)]
defcard 69 "Seeker's Folly" "{2}{B}" "Sorcery" [
  spellModes [mode (.discard (.target 0) 2) [tgtOpponent], mode (pump (field .enemy) (-1) (-1))]]
defcard 70 "Soul-Shackled Zombie" "{3}{B}" "Creature — Zombie" 4/2 [
  etb (.exile T >> .whenC (.cmp (.count (.only it .creature)) .ge 1) (drain 2))
    [{ tgtIn .graveyard .any 0 2 with singleOwner := true }]]
defcard 71 "Stab" "{B}" "Instant" [spell (pump T (-2) (-2)) [tgt .creature]]
defcard 72 "Tinybones, Bauble Burglar" "{1}{B}" "Legendary Creature — Skeleton Rogue" 1/3 [
  whenever (.discards .opponents .any)
    (.exile (.ref .eventCard) >> .putCounters it (.named "stash") 1),
  static (.permission { zone := .exile, filter := ~~~.owned &&& .counter (.named "stash")
                        lands := true, anyMana := true }) .yourTurn,
  actSorcery [.mana (mana! "{3}{B}"), .tap] (.discard .opponents 1)]
defcard 73 "Tragic Banshee" "{4}{B}" "Creature — Spirit" 5/3 [
  etb (.ite .creatureDiedThisTurn (pump T (-13) (-13)) (pump T (-1) (-1))) [tgt .enemy]]
defcard 74 "Vampire Gourmand" "{1}{B}" "Creature — Vampire" 2/2 [
  attacks (.may (.sacrifice .you 1 (.creature &&& .other))
    (.draw .you 1 >> gain me [.quality .cantBeBlocked]))]
defcard 75 "Vampire Soulcaller" "{4}{B}" "Creature — Vampire Warlock" 3/2 [.flying,
  selfHas [.quality .cantBlock],
  etb (.toHand T) [tgtIn .graveyard (.creature &&& .owned)]]
defcard 76 "Vengeful Bloodwitch" "{1}{B}" "Creature — Vampire Warlock" 1/1 [
  whenever (.dies (.self ||| .mine)) (.loseLife (.target 0) 1 >> .gainLife .you 1) [tgtOpponent]]
defcard 77 "Zul Ashur, Lich Lord" "{1}{B}" "Legendary Creature — Zombie Warlock" 2/2 [.ward [.life 2],
  act [.tap] (.mayPlay T { zone := .graveyard } .endOfTurn)
    [tgtIn .graveyard (.creature &&& .tribe .zombie &&& .owned)]]
defcard 169 "Bake into a Pie" "{2}{B}{B}" "Instant" [spell (.destroy T >> make 1 food) [tgt .creature]]
defcard 170 "Burglar Rat" "{1}{B}" "Creature — Rat" 1/1 [etb (.discard .opponents 1)]
defcard 171 "Diregraf Ghoul" "{B}" "Creature — Zombie" 2/2 [entersTapped]
defcard 172 "Eaten Alive" "{B}" "Sorcery" [
  staticIn [.stack] (.additionalCost [.either (.sacrifice 1 .creature) (.mana (mana! "{3}{B}"))]),
  spell (.exile T) [tgt (.creature ||| .planeswalker)]]
defcard 173 "Exsanguinate" "{X}{B}{B}" "Sorcery" [
  spell (.loseLife .opponents .x >> .gainLife .you .thatMuch)]
defcard 174 "Fake Your Own Death" "{1}{B}" "Instant" [
  spell (pump T 2 0 [.addAbility
    (dies (.toBattlefield (.ref .eventCard) (tapped := true) >> make 1 treasure))]) [tgt .creature]]
defcard 175 "Hero's Downfall" "{1}{B}{B}" "Instant" [
  spell (.destroy T) [tgt (.creature ||| .planeswalker)]]
defcard 176 "Liliana, Dreadhorde General" "{4}{B}{B}" "Legendary Planeswalker — Liliana" loyalty 6 [
  whenever (.dies .mine) (.draw .you 1),
  loyalty 1 (make 1 zombie22),
  loyalty (-4) (.sacrifice .each 2 .creature),
  loyalty (-9) (.keepOneOfEachType .opponents)]
defcard 177 "Macabre Waltz" "{1}{B}" "Sorcery" [
  spell (.toHand T >> .discard .you 1) [tgtIn .graveyard (.creature &&& .owned) 0 2]]
defcard 178 "Marauding Blight-Priest" "{2}{B}" "Creature — Vampire Cleric" 3/2 [
  whenever (.gainsLife .you) (.loseLife .opponents 1)]
defcard 179 "Painful Quandary" "{3}{B}{B}" "Enchantment" [
  whenever (.casts .opponents .any) (.mayPay .event [.discard 1 .any] .skip (.loseLife .event 5))]
defcard 180 "Phyrexian Arena" "{1}{B}{B}" "Enchantment" [
  atYour .upkeep (.draw .you 1 >> .loseLife .you 1)]
defcard 181 "Pilfer" "{1}{B}" "Sorcery" [
  spell (.revealHand (.target 0) >> .discard (.target 0) 1 .nonland .youChoose) [tgtOpponent]]
defcard 182 "Reassembling Skeleton" "{1}{B}" "Creature — Skeleton Warrior" 1/1 [
  .activated { cost := [.mana (mana! "{1}{B}")], zone := .graveyard
               body := Body.of (.toBattlefield me (tapped := true)) }]
defcard 183 "Rise of the Dark Realms" "{7}{B}{B}" "Sorcery" [
  spell (.toBattlefield (.all .graveyard .creature) (underYou := true))]
defcard 184 "Rune-Scarred Demon" "{5}{B}{B}" "Creature — Demon" 6/6 [.flying,
  etb (.search .you .any 1 .hand)]
defcard 185 "Stromkirk Bloodthief" "{2}{B}" "Creature — Vampire Rogue" 2/2 [
  atYour .endStep (grow T) [tgt (.tribe .vampire &&& .yours)]
    (.cmp (.thisTurn .lifeLost .opponents) .ge 1)]
defcard 186 "Vampire Nighthawk" "{1}{B}{B}" "Creature — Vampire Shaman" 2/3 [
  .flying, .deathtouch, .lifelink]
defcard 187 "Zombify" "{3}{B}" "Sorcery" [
  spell (.toBattlefield T) [tgtIn .graveyard (.creature &&& .owned)]]

end MTG.Cards.FDN
