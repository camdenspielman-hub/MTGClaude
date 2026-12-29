import MTG.Cards.Registry
import MTG.Cards.FRA.Tokens
import MTG.Cards.SOS.Black

/-! # Reality Fracture: black cards -/

namespace MTG.Cards.FRA
open Filter Ability

defcard 48 "Apex Witchstalker" "{4}{B}{B}" "Creature — Wolf" 6/4 [.menace,
  whenever (.either (.enters .self) (.dies .self)) (.gainLife .you 2), basicLandcycling2]
defcard 49 "Bloodline Recollector" "{1}{B}" "Creature — Vampire Warlock" 2/2 [
  whenever (.begins .endStep .each) (.designate me "prepared") (cond := .cmp .creaturesDiedThisTurn .ge 3)]
  prepare "Ancestral Craving" "{B}" "Instant" [spell (.draw (.target 0) 3 >> .loseLife (.target 0) 3) [tgtPlayer]]
defcard 50 "Break Under Pressure" "{2}{B}" "Instant" [
  spell (.sacrifice (.target 0) 1 (cp &&& .stat .manaValue .eq
    (.greatest .manaValue (field (cp &&& .controlledBy (.target 0))))) >> .gainLife .you 2) [tgtOpponent]]
defcard 51 "Cast Away Doubt" "{2}{B}" "Sorcery" [spell (.draw .you 2 >> damageEach .each 2)]
defcard 52 "Dark Matter Manipulator" "{B}" "Creature — Human Warlock" 1/2 [
  etb (.mill .you 3), selfGets (2 * .per 7 (countYard .any)) 0]
defcard 53 "Darklight Phoenix" "{3}{B}" "Creature — Phoenix" 3/2 [.flying, .haste,
  .triggered { event := .begins .beginCombat .you, cond := .cmp .creaturesDiedThisTurn .ge 2
               body := Body.of (.toBattlefield me), zones := [.graveyard] }]
defcard 54 "Extended Absence" "{3}{B}" "Instant" [
  spell (.exile T >> damageEach .opponents 1 >> .gainLife .you 1) [tgt cp]]
defcard 55 "Extrapolate the Impossible" "{1}{B}" "Sorcery" [
  spell (.findAnywhere .you .any 2 [.outside] >> .reveal it >>
    .whenC (.cmp .thatMuch .eq 2) (.choosePlayer .opponents (.pick .current it 1 1) >> .toHand it))]
reprint 56 "Last Gasp"
defcard 57 "Lich's Relic" "{B}" "Artifact — Equipment" [
  etb (.mayPay .you [.mana (mana! "{2}")] (.whenYouDo (Body.of (.destroy T) [eachOpp cp])) .skip),
  attachedGets 2 1, .equip (mana! "{2}")]
defcard 58 "Multiply by Zero" "{1}{B}" "Instant" [spell (gain T [.setPT (some 0) (some 0)]) [tgt .creature]]
defcard 59 "Overwrite the Multiverse" "{4}{B}{B}" "Sorcery" [
  spell (.exile (field .creature) >> .note 0 >> Act.empowerJace (.count (.ref (.noted 0))))]
defcard 60 "Rampart Hunter" "{3}{B}" "Creature — Horror" 3/3 [.deathtouch,
  etb (pump T 2 2 [.has .deathtouch]) [tgt .creature]]
defcard 61 "Rank Rat" "{1}{B}" "Creature — Zombie Rat" 1/1 [etb (.discard .opponents 1)]
defcard 62 "Rewrite Regrets" "{3}{B}" "Sorcery" [
  spell (.toBattlefield T >> Act.empowerJace 2) [fromYard (cp &&& .mvLE 6)]]
defcard 63 "Rise of the Deathbringer" "{4}{B}" "Instant" [
  spellModes [mode (.draw .you (.greatest .power (field .mine)) >> .loseLife .you .thatMuch),
    mode (pump (field .creature) (-3) (-3))]]
defcard 64 "Sanctum Lurker" "{2}{B}" "Creature — Horror" 3/2 [etb (Act.empowerJace 1),
  teamHas walkers [.quality .survivesNoLoyalty], walkersCan 2 (damageEach .opponents 1 >> .gainLife .you 1)]
defcard 65 "Screeching Soulbreaker" "{2}{B}" "Creature — Siren Bard" 1/4 [.flying,
  attacks (damageEach .opponents 1 >> .gainLife .you 1)]
defcard 66 "Silence the Echo" "{1}{B}" "Sorcery" [alsoPay (.either (.sacrifice 1 cp) (.mana (mana! "{3}"))),
  spell (.destroy T) [tgt cp]]
defcard 67 "Solve for Disappointment" "{1}{B}" "Sorcery" [
  spell (.revealHand (.target 0) >> .discard (.target 0) 1 (.nonland &&& .permanentCard) .youChoose >> Act.empowerJace 1)
    [tgtOpponent]]
defcard 68 "Terminal Criticism" "{1}{B}" "Instant" [
  spell (.destroy T >> .gainLife .you 1) [tgt (cp &&& (.color .blue ||| .color .red))]]
defcard 69 "Theoretical Necromancer" "{2}{B}" "Creature — Vampire Warlock" 4/1 [
  fromGrave (mana! "{3}{B}") (.toHand T) [fromYard (.creature &&& .other)]]
defcard 70 "Void Extrapolator" "{1}{B}" "Creature — Aetherborn Warlock" 2/2 [prepared, selfGets 1 1 [] threshold]
  prepare "Omit Variables" "{U/B}" "Sorcery" omitVariables
defcard 71 "Vraska's Final Mercy" "{B}{B}" "Sorcery" [
  spellModes [mode (.loseLife .you 2 >> .destroy T) [tgt cp], mode (.loseLife .you 2 >> Act.empowerJace 6)]]
defcard 227 "Danitha, Spear of Agony" "{2}{B}" "Legendary Creature — Human Knight" 2/2 [.firstStrike,
  whenever (.casts .you (.targetingPlayer .opponents ||| .targeting (.enemy &&& .inZone .battlefield))) (grow me)]
defcard 228 "Gallia, Tragic Host" "{1}{B}" "Legendary Creature — Zombie Satyr" 2/1 [.menace,
  .activated { cost := [.mana (mana! "{4}{B}"), .exileFrom .graveyard 1 (.creature &&& .other)], zone := .graveyard
               body := Body.of (.toBattlefield me (tapped := true) (counters := [(.p1p1, 1)])) }]
defcard 229 "Garruk, Veiled Butcher" "{3}{B}{B}" "Legendary Planeswalker — Garruk" loyalty 5 [
  static (.replacement (.goesElsewhere .enemy (some .battlefield) .graveyard .exile .top)),
  loyalty 2 (.modify T [.modPT (-4) (-1)] .untilYourNextTurn) [upTo 1 .creature],
  loyalty (-2) (.sacrifice .each 1 .creature >> .whenC (.cmp (.count (.only it .yours)) .ge 1) (make 1 beast44)),
  loyalty (-3) (.discard .opponents 2 >> .note 0 >> .eachPlayer .opponents
    (.whenC (.cmp (.count (.only (.ref (.noted 0)) (.nonland &&& .ownedBy .current))) .lt 2) (.draw .you 1)))]
defcard 230 "Gideon the Oathless" "{2}{B}" "Legendary Creature — Human Mercenary" 3/3 [.ward [.discard 1 .any],
  whenever (.enters .enemy) (damageEach (.controller .event) 1),
  whenever (.does .opponents .useLoyalty) (damageEach .event 1)]
defcard 231 "Liliana the Repentant" "{1}{B}" "Legendary Creature — Human Warlock" 2/2 [
  whenever (.enters (cp &&& .yours &&& .other)) (.mill .you 2),
  .exhaust { cost := [.mana (mana! "{5}{B}")], sorcerySpeed := true
             body := Body.of (.toBattlefield T >> grow me) [fromYard cp] }]
defcard 232 "Loot, the Anomaly" "{2}{B}" "Legendary Creature — Beast Horror" -2/4 [
  selfHas [.quality (.assignsWith .absPower)] (.cmp (.stat .power .self) .lt 0),
  .activated { cost := [.sacrifice 1 (cp &&& .other)], cond := threshold, body := Body.of (pump me (-2) 0) }]
defcard 233 "Mabel, Bitter Recluse" "{B}" "Legendary Creature — Mouse Warlock" 1/1 [.deathtouch,
  etb (.removeAmong T 0 3) [tgt (cp &&& .other)]]
defcard 234 "Massacre Girl, Most Wanted" "{4}{B}" "Legendary Creature — Human Assassin" 4/4 [
  whenever (.dies (cp &&& .yours &&& .other)) (damageEach (.target 0) 1 >> .gainLife .you 1) [tgtOpponent],
  whenever (.isDealtDamage none (some .opponents) (some false)) (grow me)]
defcard 235 "Proft, Sinister Mastermind" "{2}{B}" "Legendary Creature — Human Rogue" 5/5 [
  static .castOnly threshold, .menace, fromHand (mana! "{B}") (pump T (-3) (-1)) [tgt .creature]]
defcard 236 "Teyo, Diamondblade Mage" "{3}{B}" "Legendary Creature — Human Warlock" 3/1 [.flash,
  etb (gain T [.has .deathtouch] >> .whenC (.isA (.target 0) .creature) (grow T) >>
    .whenC (.isA (.target 0) .planeswalker) (.putCounters T .loyalty 1)) [tgt .yours]]
defcard 237 "Tinybones, Pocket Nuisance" "{2}{B}" "Legendary Creature — Skeleton Rogue" 2/1 [
  etb (.discard .opponents 1), whenever (.perPlayer (.discards .each .any)) (damageEach .opponents 1)]
defcard 238 "Way of the Deathbringer" "{2}{B}" "Legendary Enchantment" [etb (Act.empowerJace 5),
  walkersCan (-2) (.mayPay .you [.sacrifice 1 .creature] (make 1 beast44) .skip)]
defcard 239 "Way of the Necromancer" "{1}{B}" "Legendary Enchantment" [etb (Act.empowerJace 2),
  whenever (.dies .mine) (.putCounters (field walkers) .loyalty 1)]
defcard 240 "Winter, Tormented Loner" "{2}{B}" "Legendary Creature — Human Warlock" 0/3 [
  etb (.mayPay .you [.sacrifice 1 cp] (.whenYouDo (Body.of (.sacrifice .opponents 1 .creature))) .skip),
  selfGets (countYard cp) 0]
defcard 241 "Yargle, Glutton of Urborg" "{4}{B}" "Legendary Creature — Frog Spirit" 9/3

end MTG.Cards.FRA
