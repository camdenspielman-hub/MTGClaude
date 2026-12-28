import MTG.Cards.FDN.ExtraWUB
import MTG.Cards.ECL.Tokens

/-! # Lorwyn Eclipsed: red cards -/

namespace MTG.Cards.ECL

/-- "exile the top card of your library. Until the end of your next turn, you may play that card." -/
def exilePlayable (n : Amount := 1) : Effect := .exileTop .you n >> .mayPlay it playIt .endOfYourNextTurn

/-- "Spend this mana only to cast Elemental spells or activate abilities of Elemental sources." -/
def elementalOnly : ManaRider := { onlyCast := some (.tribe .elemental), orActivate := some (.tribe .elemental) }

defcard 124 "Ashling, Rekindled" "{1}{R}" "Legendary Creature — Elemental Sorcerer" 1/3 [
    arrives rummage, turnsFor (mana! "{U}")]
  back "Ashling, Rimebound" "U" "Legendary Creature — Elemental Wizard" 1/3 [
    whenever (.either (.transforms .self) (.begins .main1 .you))
      (.addMana (.anyOneColor 2) { onlyCast := some (.stat .manaValue .ge 4) }),
    turnsFor (mana! "{R}")]
defcard 125 "Boldwyr Aggressor" "{3}{R}{R}" "Creature — Giant Warrior" 2/5 [.doubleStrike,
  teamHas (.tribe .giant &&& .yours &&& .other) [.has .doubleStrike]]
defcard 126 "Boneclub Berserker" "{3}{R}" "Creature — Goblin Berserker" 2/4 [
  selfGets (2 * countField (.tribe .goblin &&& .yours &&& .other)) 0]
defcard 127 "Boulder Dash" "{1}{R}" "Sorcery" [
  spell (.damageParts .self [(some T, some (.target 0), 2), (some T2, some (.target 1), 1)]) [anyTarget, { anyTarget with distinct := true }]]
defcard 128 "Brambleback Brute" "{2}{R}" "Creature — Giant Warrior" 4/5 [entersWith 2 .m1m1,
  actSorcery [.mana (mana! "{1}{R}"), removeCounter] (gain T [.quality .cantBlock]) [tgt .creature]]
defcard 129 "Burning Curiosity" "{2}{R}" "Sorcery" [mayBlight 1,
  spell (exilePlayable (.ite (.paid "blight") 3 2))]
defcard 130 "Champion of the Path" "{3}{R}" "Creature — Elemental Sorcerer" 7/3 (champion .elemental ++ [
  whenever (.enters (.tribe .elemental &&& .yours &&& .other))
    (.damage .event none (some .opponents) (.stat .power .event))])
defcard 131 "Cinder Strike" "{R}" "Sorcery" [mayBlight 1,
  spell (damageTo T (.ite (.paid "blight") 4 2)) [tgt .creature]]
defcard 132 "Collective Inferno" "{3}{R}{R}" "Enchantment" [convoke,
  static (.replacement (.asEnters .creatureType)),
  static (.replacement (.damage (.yours &&& .chosenType) (some .any) (some .each) none (.change (.times 2))))]
defcard 133 "Elder Auntie" "{2}{R}" "Creature — Goblin Warlock" 2/2 [etb (make 1 goblin11)]
defcard 134 "End-Blaze Epiphany" "{X}{R}" "Instant" [
  spell (damageTo T .x >> .delayed (.dies (.is .target))
    (Body.of (FDN.impulse (.stat .power .event) .endOfYourNextTurn)) (once := true) .endOfTurn) [tgt .creature]]
defcard 135 "Enraged Flamecaster" "{2}{R}" "Creature — Elemental Sorcerer" 3/2 [.reach,
  whenever castsBig (damageEach .opponents 2)]
defcard 136 "Explosive Prodigy" "{1}{R}" "Creature — Elemental Sorcerer" 1/1 [
  etb (damageTo T vivid) [tgt .enemy]]
defcard 137 "Feed the Flames" "{3}{R}" "Instant" [
  spell (damageTo T 5 >> FDN.exileIfItDies T) [tgt .creature]]
defcard 138 "Flame-Chain Mauler" "{1}{R}" "Creature — Elemental Warrior" 2/2 [
  act [.mana (mana! "{1}{R}")] (pump me 1 0 [.has .menace])]
defcard 139 "Flamebraider" "{1}{R}" "Creature — Elemental Bard" 2/2 [
  act [.tap] (.addMana (.anyOneColor 1) elementalOnly >> .addMana (.anyOneColor 1) elementalOnly)]
defcard 140 "Flamekin Gildweaver" "{3}{R}" "Creature — Elemental Sorcerer" 4/3 [.trample, etb (make 1 treasure)]
defcard 141 "Giantfall" "{1}{R}" "Instant" [
  spellModes [mode (.damage .target (some T2) none (.stat .power .target)) [tgt .mine, tgt .enemy],
    mode (.destroy T) [tgt .artifact]]]
defcard 142 "Goatnap" "{2}{R}" "Sorcery" [
  spell (gain T [.control .you] >> .untap T >> gain T [.has .haste] >>
    .whenC (.isA .target (.tribe .goat)) (pump T 3 0)) [tgt .creature]]
defcard 143 "Goliath Daydreamer" "{2}{R}{R}" "Creature — Giant Wizard" 4/4 [
  whenever (.casts .you .instantOrSorcery) (.shield (.ref .event) (.exiledAsItResolves (.named "dream")) .forever)
    (given := .isA .event (.cameFrom .hand)),
  attacks (.castFree (.all .exile (.owned &&& .counter (.named "dream"))) 1)]
defcard 144 "Gristle Glutton" "{1}{R}" "Creature — Goblin Scout" 1/3 [
  act [.tap, .blight 1] (.discard .you 1 >> .whenC (.cmp .thatMuch .ge 1) (.draw .you 1))]
defcard 145 "Hexing Squelcher" "{1}{R}" "Creature — Goblin Sorcerer" 2/2 [cantBeCountered, .ward [.life 2],
  static (.modifyIn .stack (.spell &&& .yours) [.quality .cantBeCountered]),
  teamHas (.mine &&& .other) [.addAbility (.ward [.life 2])]]
defcard 146 "Impolite Entrance" "{R}" "Sorcery" [
  spell (gain T [.has .trample, .has .haste] >> .draw .you 1) [tgt .creature]]
defcard 147 "Kindle the Inner Flame" "{3}{R}" "Kindred Sorcery — Elemental" [
  spell (.createCopy .you 1 .target FDN.fleetingCopy) [tgt .mine],
  .flashback [.mana (mana! "{1}{R}"), .behold (.tribe .elemental) 3]]
defcard 148 "Kulrath Zealot" "{5}{R}" "Creature — Elemental Warrior" 6/5 [etb exilePlayable,
  .cycling (mana! "{1}{R}") .basicLand]
defcard 149 "Lasting Tarfire" "{1}{R}" "Enchantment" [
  whenever (.begins .endStep .each) (damageEach .opponents 2)
    (cond := .cmp (.thisTurn .countersOnCreatures .you) .ge 1)]
defcard 150 "Lavaleaper" "{3}{R}" "Creature — Elemental" 4/4 [teamHas .creature [.has .haste],
  whenever (.tapsForMana .each .basicLand) (.as .event (.addMana .typeProduced))]
defcard 151 "Meek Attack" "{2}{R}" "Enchantment" [
  act [.mana (mana! "{1}{R}")]
    (.chooseObjects .you .hand (.creature &&& .owned &&& .stat .powerAndToughness .le 5) 0 1 >>
      .toBattlefield it >> .note 0 >> .modify it [.has .haste] .forever >>
      .delayed (.begins .endStep .each) (Body.of (.sacrificeThose (.ref (.noted 0)))))]
defcard 152 "Reckless Ransacking" "{1}{R}" "Instant" [spell (pump T 3 2 >> make 1 treasure) [tgt .creature]]
defcard 153 "Scuzzback Scrounger" "{1}{R}" "Creature — Goblin Warrior" 3/2 [
  atYour .main1 (mayBlightTo 1 (make 1 treasure))]
defcard 154 "Sear" "{1}{R}" "Instant" [spell (damageTo T 4) [tgt (.creature ||| .planeswalker)]]
defcard 155 "Sizzling Changeling" "{2}{R}" "Creature — Shapeshifter" 3/2 [changeling, dies exilePlayable]
defcard 156 "Soul Immolation" "{3}{R}{R}" "Sorcery" [alsoPay (.blight .x),
  staticIn [.stack] (.xAtMost (.greatest .toughness (field .mine))),
  spell (.damage .self (some (field .enemy)) (some .opponents) .x)]
defcard 157 "Soulbright Seeker" "{R}" "Creature — Elemental Sorcerer" 2/1 [
  beholdOr .elemental (mana! "{2}"),
  act [.mana (mana! "{R}")] (gain T [.has .trample] >>
    .whenC (.cmp .timesResolved .eq 3) (.addMana (.many 4 (.color .red)))) [tgt .mine]]
defcard 158 "Sourbread Auntie" "{2}{R}{R}" "Creature — Goblin Warrior" 4/3 [
  etb (mayBlightTo 2 (make 2 goblin11))]
defcard 159 "Spinerock Tyrant" "{3}{R}{R}" "Creature — Dragon" 6/6 [.flying, .kw .wither,
  whenever (.casts .you (.instantOrSorcery &&& .withTargets 1))
    (.mayDo .you (.copySpell .event 1) (.modify (.union (.ref .event) it) [.has .wither] .forever) .skip)]
defcard 160 "Squawkroaster" "{3}{R}" "Creature — Elemental" 0/4 [.doubleStrike,
  staticIn everywhere (.defines [.setPT (some vivid) none])]
defcard 161 "Sting-Slinger" "{2}{R}" "Creature — Goblin Warrior" 3/3 [
  act [.mana (mana! "{1}{R}"), .tap, .blight 1] (damageEach .opponents 2)]
defcard 162 "Tweeze" "{2}{R}" "Instant" [
  spell (damageAny 3 >> rummage) [anyTarget]]
defcard 163 "Warren Torchmaster" "{1}{R}" "Creature — Goblin Warrior" 2/2 [
  atYour .beginCombat (mayBlightTo 1 (.whenYouDo (Body.of (gain T [.has .haste]) [tgt .creature])))]

end MTG.Cards.ECL
