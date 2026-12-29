import MTG.Cards.FDN.Tokens

/-! # Foundations: red (main set) -/

namespace MTG.Cards.FDN

/-- What copies that last for one turn have besides: haste, and a trigger that sacrifices them in the end step. -/
def fleetingCopy : List Mod :=
  [.has .haste, .addAbility (whenever (.begins .endStep .each) (.sacrificeThose me))]

/-- "a creature with power 4 or greater" -/
def bigCreature : Filter := .creature &&& .powerGE 4

/-- Exile your top card, with permission to play it this turn. -/
def impulse (n : Amount) (d : Duration) : Effect :=
  .exileTop .you n >> .chooseObjects .you .exile (.is .it) 1 1 >> .mayPlay it playIt d

defcard 78 "Battlesong Berserker" "{3}{R}" "Creature — Human Berserker" 3/4 [
  whenever (.playerAttacks .you .any 1) (pump T 1 0 [.has .menace]) [tgt .mine]]
defcard 79 "Boltwave" "{R}" "Sorcery" [spell (damageEach .opponents 3)]
defcard 80 "Bulk Up" "{1}{R}" "Instant" [
  spell (pump T (.stat .power (.target 0)) 0) [tgt .creature], .flashback [.mana (mana! "{4}{R}{R}")]]
defcard 81 "Chandra, Flameshaper" "{5}{R}{R}" "Legendary Planeswalker — Chandra" loyalty 6 [
  loyalty 2 (.addMana (.exactly (List.replicate 3 (.color .red))) >> impulse 3 .endOfTurn),
  loyalty 1 (.createCopy .you 1 (.target 0) fleetingCopy) [tgt .mine],
  loyalty (-4) (.damageDivided .self 0)
    [{ tgt (.creature ||| .planeswalker) 0 anyNumber with divide := some 8 }]]
defcard 82 "Courageous Goblin" "{1}{R}" "Creature — Goblin" 2/2 [
  attacks (pump me 1 0 [.has .menace]) (given := youControl bigCreature)]
defcard 83 "Crackling Cyclops" "{2}{R}" "Creature — Cyclops Wizard" 0/4 [
  whenever (.casts .you .noncreature) (pump me 3 0)]
defcard 84 "Dragon Trainer" "{3}{R}{R}" "Creature — Human" 1/1 [etb (make 1 dragon44)]
defcard 85 "Electroduplicate" "{2}{R}" "Sorcery" [
  spell (.createCopy .you 1 (.target 0) fleetingCopy) [tgt .mine],
  .flashback [.mana (mana! "{2}{R}{R}")]]
defcard 86 "Fiery Annihilation" "{2}{R}" "Instant" [
  spell (damageTo T 5 >> .exile T2 >>
      .shield T (.goesElsewhere .self (some .battlefield) .graveyard .exile .top) .endOfTurn)
    [tgt .creature, upTo 1 (.subtype (.artifact .equipment) &&& .attachedTo (.target 0))]]
defcard 87 "Goblin Boarders" "{2}{R}" "Creature — Goblin Pirate" 3/2 [
  entersWith 1 (cond := .youAttackedThisTurn)]
defcard 88 "Goblin Negotiation" "{X}{R}{R}" "Sorcery" [
  spell (damageTo T .x >> make .excess goblin11) [tgt .creature]]
defcard 89 "Gorehorn Raider" "{4}{R}" "Creature — Minotaur Pirate" 4/4 [
  etb (damageAny 2) [anyTarget] .youAttackedThisTurn]
defcard 90 "Incinerating Blast" "{4}{R}" "Sorcery" [
  spell (damageTo T 6 >> .may (.discard .you 1) (.draw .you 1)) [tgt .creature]]
defcard 91 "Kellan, Planar Trailblazer" "{R}" "Legendary Creature — Human Faerie Scout" 2/1 [
  act [.mana (mana! "{1}{R}")] (.whenC (.isA .self (.tribe .scout)) (.modify me
    [.setSubtypes [.creature .human, .creature .faerie, .creature .detective],
     .addAbility (hitsPlayer (impulse 1 .endOfTurn))] .forever)),
  act [.mana (mana! "{2}{R}")] (.whenC (.isA .self (.tribe .detective)) (.modify me
    [.setSubtypes [.creature .human, .creature .faerie, .creature .rogue], .setPT (some 3) (some 2),
     .has .doubleStrike] .forever))]
defcard 92 "Rite of the Dragoncaller" "{4}{R}{R}" "Enchantment" [
  whenever (.casts .you .instantOrSorcery) (make 1 dragon55)]
defcard 93 "Searslicer Goblin" "{1}{R}" "Creature — Goblin Warrior" 2/1 [
  atYour .endStep (make 1 goblin11) (cond := .youAttackedThisTurn)]
defcard 94 "Slumbering Cerberus" "{1}{R}" "Creature — Dog" 4/2 [
  selfHas [.quality .staysTapped],
  whenever (.begins .endStep .each) (.untap me) (cond := .creatureDiedThisTurn)]
defcard 95 "Sower of Chaos" "{3}{R}" "Creature — Devil" 4/3 [
  act [.mana (mana! "{2}{R}")] (gain T [.quality .cantBlock]) [tgt .creature]]
defcard 96 "Strongbox Raider" "{2}{R}{R}" "Creature — Orc Pirate" 5/2 [
  etb (impulse 2 .endOfYourNextTurn) (cond := .youAttackedThisTurn)]
defcard 97 "Twinflame Tyrant" "{3}{R}{R}" "Creature — Dragon" 3/5 [.flying,
  static (.replacement (.damage .yours (some .theirs) (some .opponents) none (.change (.times 2))))]
defcard 188 "Abrade" "{1}{R}" "Instant" [
  spellModes [mode (damageTo T 3) [tgt .creature], mode (.destroy T) [tgt .artifact]]]
defcard 189 "Axgard Cavalry" "{1}{R}" "Creature — Dwarf Berserker" 2/2 [
  act [.tap] (gain T [.has .haste]) [tgt .creature]]
defcard 190 "Brass's Bounty" "{6}{R}" "Sorcery" [
  spell (make (countField (.land &&& .yours)) treasure)]
defcard 191 "Brazen Scourge" "{1}{R}{R}" "Creature — Gremlin" 3/3 [.haste]
defcard 192 "Burst Lightning" "{R}" "Instant" [.kicker (mana! "{4}"),
  spell (damageAny (.ite .kicked 4 2)) [anyTarget]]
defcard 193 "Drakuseth, Maw of Flames" "{4}{R}{R}{R}" "Legendary Creature — Dragon" 7/7 [.flying,
  attacks (.damageParts .self [(some T, some (.target 0), 4), (some T2, some (.target 1), 3)])
    [anyTarget, { anyTarget with lo := 0, hi := 2, distinct := true }]]
defcard 194 "Etali, Primal Storm" "{4}{R}{R}" "Legendary Creature — Elder Dinosaur" 6/6 [
  attacks (.exileTop .each 1 >> .castFree it anyNumber)]
defcard 195 "Fanatical Firebrand" "{R}" "Creature — Goblin Pirate" 1/1 [.haste,
  act [.tap, .sacrificeSelf] (damageAny 1) [anyTarget]]
defcard 196 "Firebrand Archer" "{1}{R}" "Creature — Human Archer" 2/1 [
  whenever (.casts .you .noncreature) (damageEach .opponents 1)]
defcard 197 "Firespitter Whelp" "{2}{R}" "Creature — Dragon" 2/2 [.flying,
  whenever (.casts .you (.noncreature ||| .tribe .dragon)) (damageEach .opponents 1)]
defcard 198 "Flamewake Phoenix" "{1}{R}{R}" "Creature — Phoenix" 2/2 [.flying, .haste,
  selfHas [.quality .mustAttack],
  .triggered { event := .begins .beginCombat .you, cond := youControl bigCreature, zones := [.graveyard]
               body := Body.of (.mayPay .you [.mana (mana! "{R}")] (.toBattlefield me) .skip) }]
defcard 199 "Frenzied Goblin" "{R}" "Creature — Goblin Berserker" 1/1 [
  attacks (.mayPay .you [.mana (mana! "{R}")] (gain T [.quality .cantBlock]) .skip) [tgt .creature]]
defcard 200 "Goblin Surprise" "{2}{R}" "Instant" [
  spellModes [mode (pump (field .mine) 2 0), mode (make 2 goblin11)]]
defcard 201 "Heartfire Immolator" "{1}{R}" "Creature — Human Wizard" 2/2 [.prowess,
  act [.mana (mana! "{R}"), .sacrificeSelf] (damageTo T (.stat .power .self))
    [tgt (.creature ||| .planeswalker)]]
defcard 202 "Hidetsugu's Second Rite" "{3}{R}" "Instant" [
  spell (.whenC (.cmp (.life (.target 0)) .eq 10) (.damage .self none (some (.target 0)) 10))
    [tgtPlayer]]
defcard 203 "Involuntary Employment" "{3}{R}" "Sorcery" [
  spell (gain T [.control .you] >> .untap T >> gain T [.has .haste] >> make 1 treasure)
    [tgt .creature]]
defcard 204 "Krenko, Mob Boss" "{2}{R}{R}" "Legendary Creature — Goblin Warrior" 3/3 [
  act [.tap] (make (countField (.tribe .goblin &&& .yours)) goblin11)]
defcard 205 "Seismic Rupture" "{2}{R}" "Sorcery" [
  spell (damageTo (field (.creature &&& ~~~.flying)) 2)]
defcard 206 "Shivan Dragon" "{4}{R}{R}" "Creature — Dragon" 5/5 [.flying,
  act [.mana (mana! "{R}")] (pump me 1 0)]
defcard 207 "Slagstorm" "{1}{R}{R}" "Sorcery" [
  spellModes [mode (damageTo (field .creature) 3), mode (damageEach .each 3)]]
defcard 208 "Spitfire Lagac" "{3}{R}" "Creature — Lizard" 3/4 [landfall (damageEach .opponents 1)]
defcard 209 "Sure Strike" "{1}{R}" "Instant" [spell (pump T 3 0 [.has .firstStrike]) [tgt .creature]]
defcard 210 "Thrill of Possibility" "{1}{R}" "Instant" [
  staticIn [.stack] (.additionalCost [.discard 1 .any]), spell (.draw .you 2)]

end MTG.Cards.FDN
