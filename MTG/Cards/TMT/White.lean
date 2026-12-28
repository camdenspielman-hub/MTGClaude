import MTG.Cards.FDN.White
import MTG.Cards.TMT.Tokens

/-! # Teenage Mutant Ninja Turtles: white cards -/

namespace MTG.Cards.TMT
open Filter Ability

defcard 1 "Action News Crew" "{1}{W}" "Creature — Human Citizen" 2/2 [.vigilance,
  .activated { cost := [.mana (mana! "{6}"), .discardSelf], zone := .hand
               body := Body.of (grow (field .mine) >> .draw .you 1) }]
defcard 2 "Agent Bishop, Man in Black" "{2}{W}" "Legendary Creature — Human Soldier" 1/2 [
  atYour .beginCombat (grow T) [upTo 2 .creature]]
defcard 3 "April O'Neil, Kunoichi Trainee" "{1}{W}" "Legendary Creature — Human Ninja" 2/2 [
  etb (.scry 2), selfHas [.quality (.cantBeBlockedBy (.powerGE 3))]]
defcard 4 "Dimensional Exile" "{1}{W}" "Enchantment — Aura" [.enchant (.basicLand &&& .yours),
  etb (.exileUntilLeaves T) [tgt .enemy]]
defcard 5 "East Wind Avatar" "{3}{W}" "Creature — Bird Spirit Avatar" 2/4 [.flying, .vigilance,
  alliance (pump me 1 0)]
defcard 6 "Featherbrained Filcher" "{W}" "Creature — Bird Mutant" 0/2 [.flying,
  whenever (.leaves .self) (make 1 food)]
defcard 7 "Grounded for Life" "{4}{W}" "Instant" [
  costsLess 3 (.isA .self (.targeting (.creature &&& .tapped))), spell (.destroy T) [tgt .creature]]
defcard 8 "Hamato Guardian Stance" "{W}" "Instant" [spell (pump T 1 3 [.has .flying] >> .scry 1) [tgt .creature]]
defcard 9 "High-Flying Ace" "{2}{W}" "Creature — Bird Mutant" 2/3 [.flying,
  actSorcery [.mana (mana! "{3}{W}")] (gain T [.has .flying]) [tgt (.creature &&& ~~~.flying)]]
defcard 10 "Jennika, Bad Apple Big Sister" "{4}{W}" "Legendary Creature — Mutant Ninja Turtle" 3/3 [
  etb (make 1 mutant22), .cycling (mana! "{2}") (ECL.landType .plains)]
defcard 11 "Koya, Death from Above" "{2}{W}" "Legendary Creature — Mutant Ninja Bird" 2/1 [.flying,
  etb (.exile T >> .note 0 >> .delayed (.begins .endStep .each)
    (Body.of (.mayPay .you [.mana (mana! "{3}{B}")] .skip (.toBattlefield (.ref (.noted 0))))))
    [upTo 1 (.creature &&& .other)]]
defcard 12 "The Last Ronin's Technique" "{3}{W}" "Instant" [sneak (mana! "{1}{W}"),
  spell (.ite sneaked (.create .you 3 spirit11 (tapped := true) (attacking := true)) (make 3 spirit11))]
defcard 13 "Leader's Talent" "{1}{W}" "Enchantment — Class" ([
    whenever (.playerAttacks .you .creature 1) (grow T) [tgt (.creature &&& .attacking)]] ++
  classLevel 2 [.mana (mana! "{2}{W}")] [
    whenever (.leaves .mine) (.gainLife .you 2) (cond := .isA .event .anyCounter)] ++
  classLevel 3 [.mana (mana! "{3}{W}")] [whenever (.casts .you .any) (grow (field .mine))])
defcard 14 "Leonardo, Big Brother" "{2}{W}" "Legendary Creature — Mutant Ninja Turtle" 1/3 [sneak (mana! "{W}"),
  selfGets (countField (.mine &&& .other)) 0]
defcard 15 "Leonardo, Cutting Edge" "{1}{W}" "Legendary Creature — Mutant Ninja Turtle" 1/1 [sneak (mana! "{W}"),
  .lifelink, whenever (.gainsLife .you) (grow me)]
defcard 16 "Leonardo, Leader in Blue" "{W}" "Legendary Creature — Mutant Ninja Turtle" 2/1 [
  sneak (mana! "{3}{W}{W}"), etb (pump (field .mine) 2 0) (cond := sneaked),
  act [.mana (mana! "{1}{W}")] (gain me [.has .firstStrike])]
defcard 17 "Leonardo, Sewer Samurai" "{3}{W}" "Legendary Creature — Mutant Ninja Turtle Samurai" 3/3 [
  sneak (mana! "{2}{W}{W}"), .doubleStrike,
  static (.permission { zone := .graveyard, filter := .creature &&& .owned &&& (.powerLE 1 ||| .stat .toughness .le 1)
                        counters := [(.finality, 1)] }) (cond := .yourTurn)]
defcard 18 "Leonardo's Technique" "{3}{W}" "Sorcery" [sneak (mana! "{1}{W}"),
  spell (.toBattlefield T) [tgtIn .graveyard (.owned &&& .creature &&& .mvLE 3) 1 2]]
defcard 19 "Lita, Little Orphan Amphibian" "{1}{W}" "Legendary Creature — Mutant Ninja Turtle" 2/1 [
  .triggered { event := .enters (.mine &&& .other)
               body := { modes := [mode (grow me), mode (make 1 food), mode (.scry 1)], modal := true, unchosenThisTurn := true } }]
reprint 20 "Make Your Move"
defcard 21 "Mighty Mutanimals" "{2}{W}{W}" "Creature — Mutant Rebel" 2/1 [
  etb (make 1 mutant22), alliance (grow T) [tgt .mine]]
defcard 22 "Prehistoric Pet" "{W}" "Creature — Dinosaur Ninja" 1/2 [
  selfHas [.quality (.cantBeBlockedBy (.stat .power .gt (.stat .power .self)))],
  .activated { cost := [.mana (mana! "{1}{W}"), .tap], yourTurnOnly := true
               body := Body.of (.toHand T) [tgt (.mine &&& .other)] }]
defcard 23 "Quintessential Katana" "{W}" "Artifact — Equipment" [
  attachedGets 1 1 [.addAbility (whenever (.dealsDamage .self (some .any) (some .each) (some true))
    (.untap me >> .gainLife .you 2))],
  whenever (.enters (.tribe .ninja &&& .yours)) (.may (.attach .self .event)), .equip (mana! "{2}")]
defcard 24 "Sally Pride, Lioness Leader" "{3}{W}{W}" "Legendary Creature — Cat Mutant Rebel" 2/4 [
  etb (make (countField (.mine &&& .nontoken)) mutant22), attacks (grow (field .mine))]
defcard 25 "Triceraton Commander" "{X}{X}{W}{W}" "Creature — Dinosaur Soldier" 2/2 [.flying,
  etb (make .x dinosaur22),
  attacks (pump (field (.tribe .dinosaur &&& .yours &&& .other)) 1 1 [.has .flying])]
defcard 26 "Turncoat Kunoichi" "{2}{W}" "Creature — Mutant Ninja Fox" 3/2 [sneak (mana! "{2}{W}{B}"),
  etb (.ite sneaked (.exile T) (.exileUntilLeaves T)) [tgt .enemy]]
defcard 27 "Turtles Forever" "{3}{W}" "Instant" [
  spell (.findAnywhere .you (.legendary &&& .creature) 4 >> .reveal it >> .note 0 >>
    .choosePlayer .opponents (.pick .current (.ref (.noted 0)) 2 2) >> .note 1 >> .toHand it >>
    .toLibrary (.only (.ref (.noted 0)) (~~~.among (.ref (.noted 1)))) .shuffled)]
defcard 28 "Uneasy Alliance" "{1}{W}" "Enchantment — Aura" [.enchant .creature,
  attachedHas [.quality .cantAttack, .quality .cantBlock],
  actSorcery [.mana (mana! "{5}"), .sacrificeSelf] (.exile (.ref .attached) >> make 1 ninja11)]

end MTG.Cards.TMT
