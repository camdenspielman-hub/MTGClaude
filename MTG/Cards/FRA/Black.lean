import MTG.Cards.Registry
import MTG.Cards.FRA.Tokens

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
-- GAP 52 Dark Matter Manipulator
defcard 53 "Darklight Phoenix" "{3}{B}" "Creature — Phoenix" 3/2 [.flying, .haste,
  .triggered { event := .begins .beginCombat .you, cond := .cmp .creaturesDiedThisTurn .ge 2
               body := Body.of (.toBattlefield me), zones := [.graveyard] }]
defcard 54 "Extended Absence" "{3}{B}" "Instant" [
  spell (.exile T >> damageEach .opponents 1 >> .gainLife .you 1) [tgt cp]]
-- GAP 55 Extrapolate the Impossible
-- LATER reprint 56 "Last Gasp"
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
-- GAP 64 Sanctum Lurker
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
-- GAP 227 Danitha, Spear of Agony
defcard 228 "Gallia, Tragic Host" "{1}{B}" "Legendary Creature — Zombie Satyr" 2/1 [.menace,
  .activated { cost := [.mana (mana! "{4}{B}"), .exileFrom .graveyard 1 .creature], zone := .graveyard
               body := Body.of (.toBattlefield me (tapped := true) (counters := [(.p1p1, 1)])) }]
defcard 229 "Garruk, Veiled Butcher" "{3}{B}{B}" "Legendary Planeswalker — Garruk" loyalty 5 [
  static (.replacement (.goesElsewhere .enemy (some .battlefield) .graveyard .exile .top)),
  loyalty 2 (.modify T [.modPT (-4) (-1)] .untilYourNextTurn) [upTo 1 .creature],
  loyalty (-2) (.sacrifice .each 1 .creature >> .whenC (.cmp (.count (.only it .yours)) .ge 1) (make 1 beast44)),
  loyalty (-3) (.discard .opponents 2 >> .note 0 >> .eachPlayer .opponents
    (.whenC (.cmp (.count (.only (.ref (.noted 0)) (.nonland &&& .ownedBy .current))) .lt 2) (.draw .you 1)))]
-- GAP 230 Gideon the Oathless
defcard 231 "Liliana the Repentant" "{1}{B}" "Legendary Creature — Human Warlock" 2/2 [
  whenever (.enters (cp &&& .yours &&& .other)) (.mill .you 2),
  .exhaust { cost := [.mana (mana! "{5}{B}")], sorcerySpeed := true
             body := Body.of (.toBattlefield T >> grow me) [fromYard cp] }]
-- GAP 232 Loot, the Anomaly
-- GAP 233 Mabel, Bitter Recluse
-- GAP 234 Massacre Girl, Most Wanted
defcard 235 "Proft, Sinister Mastermind" "{2}{B}" "Legendary Creature — Human Rogue" 5/5 [
  static .castOnly threshold, .menace, fromHand (mana! "{B}") (pump T (-3) (-1)) [tgt .creature]]
defcard 236 "Teyo, Diamondblade Mage" "{3}{B}" "Legendary Creature — Human Warlock" 3/1 [.flash,
  etb (gain T [.has .deathtouch] >> .whenC (.isA (.target 0) .creature) (grow T) >>
    .whenC (.isA (.target 0) .planeswalker) (.putCounters T .loyalty 1)) [tgt .yours]]
-- GAP 237 Tinybones, Pocket Nuisance
defcard 238 "Way of the Deathbringer" "{2}{B}" "Legendary Enchantment" [etb (Act.empowerJace 5),
  walkersCan (-2) (.mayPay .you [.sacrifice 1 .creature] (make 1 beast44) .skip)]
defcard 239 "Way of the Necromancer" "{1}{B}" "Legendary Enchantment" [etb (Act.empowerJace 2),
  whenever (.dies .mine) (.putCounters (field walkers) .loyalty 1)]
defcard 240 "Winter, Tormented Loner" "{2}{B}" "Legendary Creature — Human Warlock" 0/3 [
  etb (.mayPay .you [.sacrifice 1 cp] (.whenYouDo (Body.of (.sacrifice .opponents 1 .creature))) .skip),
  selfGets (countYard cp) 0]
defcard 241 "Yargle, Glutton of Urborg" "{4}{B}" "Legendary Creature — Frog Spirit" 9/3

end MTG.Cards.FRA
