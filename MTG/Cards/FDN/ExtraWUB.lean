import MTG.Cards.FDN.Red

/-! # Foundations: white, blue and black cards from #488 on -/

namespace MTG.Cards.FDN

/-- For the rest of the turn, the creature is exiled when it would die. -/
def exileIfItDies (s : Sel) : Effect :=
  .shield s (.goesElsewhere .self (some .battlefield) .graveyard .exile .top) .endOfTurn

def gate : Filter := .subtype (.land .gate)

defcard 488 "Adamant Will" "{1}{W}" "Instant" [
  spell (pump T 2 2 [.has .indestructible]) [tgt .creature]]
defcard 489 "Ancestor Dragon" "{4}{W}{W}" "Creature — Dragon" 5/6 [.flying,
  whenever (.playerAttacks .you .creature 1) (.gainLife .you .eventAmount)]
defcard 490 "Angelic Edict" "{4}{W}" "Sorcery" [spell (.exile T) [tgt (.creature ||| .enchantment)]]
defcard 491 "Bishop's Soldier" "{1}{W}" "Creature — Vampire Soldier" 2/2 [.lifelink]
defcard 492 "Deadly Riposte" "{1}{W}" "Instant" [
  spell (damageTo T 3 >> .gainLife .you 2) [tgt (.creature &&& .tapped)]]
defcard 493 "Elspeth's Smite" "{W}" "Instant" [
  spell (damageTo T 3 >> exileIfItDies T) [tgt (.creature &&& (.attacking ||| .blocking))]]
defcard 494 "Herald of Faith" "{3}{W}{W}" "Creature — Angel" 4/3 [.flying, attacks (.gainLife .you 2)]
defcard 495 "Ingenious Leonin" "{4}{W}" "Creature — Cat Soldier" 4/4 [
  act [.mana (mana! "{3}{W}")]
    (grow T >> .whenC (.isA (.target 0) (.tribe .cat)) (gain T [.has .firstStrike]))
    [tgt (.mine &&& .attacking &&& .other)]]
defcard 496 "Inspiring Overseer" "{2}{W}" "Creature — Angel Cleric" 2/1 [.flying,
  etb (.gainLife .you 1 >> .draw .you 1)]
defcard 497 "Jazal Goldmane" "{2}{W}{W}" "Legendary Creature — Cat Warrior" 4/4 [.firstStrike,
  act [.mana (mana! "{3}{W}{W}")] (pump (field (.mine &&& .attacking))
    (countField (.creature &&& .attacking)) (countField (.creature &&& .attacking)))]
defcard 498 "Leonin Skyhunter" "{W}{W}" "Creature — Cat Knight" 2/2 [.flying]
defcard 499 "Leonin Vanguard" "{W}" "Creature — Cat Soldier" 1/1 [
  atYour .beginCombat (pump me 1 1 >> .gainLife .you 1) (cond := youControl .creature 3)]
defcard 500 "Moment of Triumph" "{W}" "Instant" [
  spell (pump T 2 2 >> .gainLife .you 2) [tgt .creature]]
defcard 501 "Pacifism" "{1}{W}" "Enchantment — Aura" [.enchant .creature,
  attachedHas [.quality .cantAttack, .quality .cantBlock]]
defcard 502 "Prayer of Binding" "{3}{W}" "Enchantment" [.flash,
  etb (.exileUntilLeaves T >> .gainLife .you 2) [upTo 1 (.nonland &&& .theirs)]]
defcard 503 "Twinblade Paladin" "{3}{W}" "Creature — Human Knight" 3/3 [
  whenever (.gainsLife .you) (grow me),
  selfHas [.has .doubleStrike] (.cmp (.life .you) .ge 25)]
defcard 504 "Burrog Befuddler" "{1}{U}" "Creature — Frog Wizard" 2/1 [.flash,
  etb (pump T (-1) 0) [tgt .enemy]]
defcard 505 "Cancel" "{1}{U}{U}" "Instant" [spell (.counterSpell T) [tgtSpell]]
defcard 506 "Corsair Captain" "{2}{U}" "Creature — Human Pirate" 2/2 [etb (make 1 treasure),
  teamGets (.tribe .pirate &&& .yours &&& .other) 1 1]
defcard 507 "Eaten by Piranhas" "{1}{U}" "Enchantment — Aura" [.flash, .enchant .creature,
  attachedHas [.setTypes [.creature], .setSubtypes [.creature .skeleton], .setColors [.black],
    .loseAllAbilities, .setPT (some 1) (some 1)]]
defcard 508 "Exclusion Mage" "{2}{U}" "Creature — Human Wizard" 2/2 [etb (.toHand T) [tgt .enemy]]
defcard 509 "Into the Roil" "{1}{U}" "Instant" [.kicker (mana! "{1}{U}"),
  spell (.toHand T >> .whenC .kicked (.draw .you 1)) [tgt .nonland]]
defcard 510 "Kitesail Corsair" "{1}{U}" "Creature — Human Pirate" 2/1 [
  selfHas [.has .flying] (.isA .self .attacking)]
defcard 511 "Mystic Archaeologist" "{1}{U}" "Creature — Human Wizard" 2/1 [
  act [.mana (mana! "{3}{U}{U}")] (.draw .you 2)]
defcard 512 "Opt" "{U}" "Instant" [spell (.scry 1 >> .draw .you 1)]
defcard 513 "Quick Study" "{2}{U}" "Instant" [spell (.draw .you 2)]
defcard 514 "Starlight Snare" "{2}{U}" "Enchantment — Aura" [.enchant .creature,
  etb (.tap (.ref .attached)), attachedHas [.quality .staysTapped]]
defcard 515 "Storm Fleet Spy" "{2}{U}" "Creature — Human Pirate" 2/2 [
  etb (.draw .you 1) (cond := .youAttackedThisTurn)]
defcard 516 "Bloodtithe Collector" "{4}{B}" "Creature — Vampire Noble" 3/4 [.flying,
  etb (.discard .opponents 1) (cond := .cmp (.thisTurn .lifeLost .opponents) .ge 1)]
defcard 517 "Cemetery Recruitment" "{1}{B}" "Sorcery" [
  spell (.toHand T >> .whenC (.isA (.target 0) (.tribe .zombie)) (.draw .you 1))
    [tgtIn .graveyard (.creature &&& .owned)]]
defcard 518 "Crossway Troublemakers" "{5}{B}" "Creature — Vampire" 5/5 [
  teamHas (.tribe .vampire &&& .yours &&& .attacking) [.has .deathtouch, .has .lifelink],
  whenever (.dies (.tribe .vampire &&& .yours)) (.mayPay .you [.life 2] (.draw .you 1) .skip)]
defcard 519 "Crow of Dark Tidings" "{2}{B}" "Creature — Zombie Bird" 2/1 [.flying,
  whenever (.either (.enters .self) (.dies .self)) (.mill .you 2)]
defcard 520 "Deadly Plot" "{3}{B}" "Instant" [
  spellModes [mode (.destroy T) [tgt (.creature ||| .planeswalker)],
    mode (.toBattlefield T (tapped := true))
      [tgtIn .graveyard (.creature &&& .tribe .zombie &&& .owned)]]]
defcard 521 "Death Baron" "{1}{B}{B}" "Creature — Zombie Wizard" 2/2 [
  teamGets ((.tribe .skeleton ||| .tribe .zombie &&& .other) &&& .yours) 1 1 [.has .deathtouch]]
defcard 522 "Highborn Vampire" "{3}{B}" "Creature — Vampire Warrior" 4/3
defcard 523 "Maalfeld Twins" "{5}{B}" "Creature — Zombie" 4/4 [dies (make 2 zombie22)]
defcard 524 "Moment of Craving" "{1}{B}" "Instant" [
  spell (pump T (-2) (-2) >> .gainLife .you 2) [tgt .creature]]
defcard 525 "Offer Immortality" "{1}{B}" "Instant" [
  spell (gain T [.has .deathtouch, .has .indestructible]) [tgt .creature]]
defcard 526 "Skeleton Archer" "{3}{B}" "Creature — Skeleton Archer" 3/3 [etb (damageAny 1) [anyTarget]]
defcard 527 "Suspicious Shambler" "{3}{B}" "Creature — Zombie" 4/2 [
  .activated { cost := [.mana (mana! "{4}{B}{B}"), .exileSelf], zone := .graveyard
               sorcerySpeed := true, body := Body.of (make 2 zombie22) }]
defcard 528 "Undying Malice" "{B}" "Instant" [
  spell (gain T [.addAbility (dies
    (.toBattlefield (.ref .eventCard) (tapped := true) (counters := [(.p1p1, 1)])))]) [tgt .creature]]
defcard 529 "Untamed Hunger" "{2}{B}" "Enchantment — Aura" [.enchant .creature,
  attachedGets 2 1 [.has .menace]]
defcard 530 "Vampire Interloper" "{1}{B}" "Creature — Vampire Scout" 2/1 [.flying,
  selfHas [.quality .cantBlock]]
defcard 531 "Vampire Neonate" "{B}" "Creature — Vampire" 0/3 [
  act [.mana (mana! "{2}"), .tap] (drain 1)]
defcard 532 "Vampire Spawn" "{2}{B}" "Creature — Vampire" 2/3 [etb (drain 2)]
defcard 565 "Angelic Destiny" "{2}{W}{W}" "Enchantment — Aura" [.enchant .creature,
  attachedGets 4 4 [.has .flying, .has .firstStrike, .addSubtypes [.creature .angel]],
  whenever (.dies (.is .attached)) (.toHand (.ref .selfCard))]
defcard 566 "Archway Angel" "{5}{W}" "Creature — Angel" 3/4 [.flying,
  etb (.gainLife .you (2 * countField (gate &&& .yours)))]
defcard 567 "Ballyrush Banneret" "{1}{W}" "Creature — Kithkin Soldier" 2/1 [
  static (.spellCost .you (.tribe .kithkin ||| .tribe .soldier) (.less 1))]
defcard 568 "Charming Prince" "{1}{W}" "Creature — Human Noble" 2/2 [
  wheneverModes (.enters .self) [mode (.scry 2), mode (.gainLife .you 3),
    mode (.exile T >> .note 0 >> .delayed (.begins .endStep .each)
      (Body.of (.toBattlefield (.ref (.noted 0)) (underYou := true))))
      [tgt (.creature &&& .owned &&& .other)]]]
defcard 569 "Crusader of Odric" "{2}{W}" "Creature — Human Soldier" 0/0 [
  staticIn everywhere (.defines [.setPT (some (countField .mine)) (some (countField .mine))])]
defcard 570 "Dawnwing Marshal" "{1}{W}" "Creature — Cat Soldier" 2/2 [.flying,
  act [.mana (mana! "{4}{W}")] (pump (field .mine) 1 1)]
defcard 571 "Devout Decree" "{1}{W}" "Sorcery" [
  spell (.exile T >> .scry 1)
    [tgt ((.creature ||| .planeswalker) &&& (.color .black ||| .color .red))]]
defcard 572 "Disenchant" "{1}{W}" "Instant" [spell (.destroy T) [tgt (.artifact ||| .enchantment)]]
defcard 573 "Felidar Cub" "{1}{W}" "Creature — Cat Beast" 2/2 [
  act [.sacrificeSelf] (.destroy T) [tgt .enchantment]]
defcard 574 "Felidar Retreat" "{3}{W}" "Enchantment" [
  wheneverModes (.enters (.land &&& .yours))
    [mode (make 1 (tok "Cat Beast" [.white] [.cat, .beast] 2 2)),
     mode (grow (field .mine) >> gain it [.has .vigilance])]]
defcard 575 "Fumigate" "{3}{W}{W}" "Sorcery" [
  spell (.destroy (field .creature) >> .gainLife .you .thatMuch)]
defcard 576 "Knight of Grace" "{1}{W}" "Creature — Human Knight" 2/2 [.firstStrike,
  .hexproofFrom (.color .black), selfGets 1 0 [] (.cmp (countField (.color .black)) .ge 1)]
defcard 577 "Linden, the Steadfast Queen" "{W}{W}{W}" "Legendary Creature — Human Noble" 3/3 [
  .vigilance, whenever (.attacks (.mine &&& .color .white)) (.gainLife .you 1)]
defcard 578 "Mentor of the Meek" "{2}{W}" "Creature — Human Soldier" 2/2 [
  whenever (.enters (.mine &&& .other &&& .powerLE 2))
    (.mayPay .you [.mana (mana! "{1}")] (.draw .you 1) .skip)]
defcard 579 "Regal Caracal" "{3}{W}{W}" "Creature — Cat" 3/3 [
  teamGets (.tribe .cat &&& .yours &&& .other) 1 1 [.has .lifelink],
  etb (make 2 (tok "Cat" [.white] [.cat] 1 1 [.lifelink]))]
defcard 580 "Release the Dogs" "{3}{W}" "Sorcery" [spell (make 4 (tok "Dog" [.white] [.dog] 1 1))]
defcard 581 "Stasis Snare" "{1}{W}{W}" "Enchantment" [.flash, etb (.exileUntilLeaves T) [tgt .enemy]]
defcard 582 "Syr Alin, the Lion's Claw" "{3}{W}{W}" "Legendary Creature — Human Knight" 4/4 [
  .firstStrike, attacks (pump (field (.mine &&& .other)) 1 1)]
defcard 583 "Valorous Stance" "{1}{W}" "Instant" [
  spellModes [mode (gain T [.has .indestructible]) [tgt .creature],
    mode (.destroy T) [tgt (.creature &&& .stat .toughness .ge 4)]]]
defcard 584 "Zetalpa, Primal Dawn" "{6}{W}{W}" "Legendary Creature — Elder Dinosaur" 4/8 [
  .flying, .doubleStrike, .vigilance, .trample, .indestructible]
defcard 585 "Arcanis the Omnipotent" "{3}{U}{U}{U}" "Legendary Creature — Wizard" 3/4 [
  act [.tap] (.draw .you 3), act [.mana (mana! "{2}{U}{U}")] (.toHand me)]
defcard 586 "Chart a Course" "{1}{U}" "Sorcery" [
  spell (.draw .you 2 >> .ite .youAttackedThisTurn .skip (.discard .you 1))]
defcard 587 "Dictate of Kruphix" "{1}{U}{U}" "Enchantment" [.flash,
  whenever (.begins .draw .each) (.draw .event 1)]
defcard 588 "Dive Down" "{U}" "Instant" [spell (pump T 0 3 [.has .hexproof]) [tgt .mine]]
defcard 589 "Finale of Revelation" "{X}{U}{U}" "Sorcery" [
  spell (.ite (.cmp .x .ge 10)
      (.shuffleGraveyardIntoLibrary .you >> .draw .you .x >>
        .chooseObjects .you .battlefield .land 0 5 >> .untap it >>
        .playerGets .you .noMaxHandSize .forever)
      (.draw .you .x) >>
    .exile me)]
defcard 590 "Flashfreeze" "{1}{U}" "Instant" [
  spell (.counterSpell T) [tgtSpell (.color .red ||| .color .green)]]
defcard 591 "Fog Bank" "{1}{U}" "Creature — Wall" 0/2 [.defender, .flying,
  static (.replacement (.damage .any (some .self) none (some true) .prevent)),
  static (.replacement (.damage .self (some .any) (some .each) (some true) .prevent))]
defcard 592 "Gateway Sneak" "{2}{U}" "Creature — Vedalken Rogue" 1/3 [
  whenever (.enters (gate &&& .yours)) (gain me [.quality .cantBeBlocked]),
  hitsPlayer (.draw .you 1)]
defcard 593 "Harbinger of the Tides" "{U}{U}" "Creature — Merfolk Wizard" 2/2 [
  staticIn [.hand] (.permission { additional := [.mana (mana! "{2}")], asFlash := true }),
  etb (.may (.toHand T)) [tgt (.enemy &&& .tapped)]]
defcard 594 "Mystical Teachings" "{3}{U}" "Instant" [
  spell (.search .you (.instant ||| .keyword .flash) 1 .hand), .flashback [.mana (mana! "{5}{B}")]]
defcard 595 "River's Rebuke" "{4}{U}{U}" "Sorcery" [
  spell (.toHand (field (.nonland &&& .controlledBy (.target 0)))) [tgtPlayer]]
defcard 596 "Shipwreck Dowser" "{3}{U}{U}" "Creature — Merfolk Wizard" 3/3 [.prowess,
  etb (.toHand T) [tgtIn .graveyard (.instantOrSorcery &&& .owned)]]
defcard 597 "Sphinx of the Final Word" "{5}{U}{U}" "Creature — Sphinx" 5/5 [cantBeCountered,
  .flying, .hexproof,
  static (.modifyIn .stack (.spell &&& .instantOrSorcery &&& .yours) [.quality .cantBeCountered])]
defcard 598 "Tempest Djinn" "{U}{U}{U}" "Creature — Djinn" 0/4 [.flying,
  selfGets (countField (.basicLand &&& .subtype (.land .island) &&& .yours)) 0]
defcard 599 "Unsummon" "{U}" "Instant" [spell (.toHand T) [tgt .creature]]
defcard 600 "Voracious Greatshark" "{3}{U}{U}" "Creature — Shark" 5/4 [.flash,
  etb (.counterSpell T) [tgtSpell (.artifact ||| .creature)]]
defcard 601 "Deathmark" "{B}" "Sorcery" [
  spell (.destroy T) [tgt (.creature &&& (.color .green ||| .color .white))]]
defcard 602 "Demonic Pact" "{2}{B}{B}" "Enchantment" [
  .triggered { event := .begins .upkeep .you, body := {
    modal := true, unchosenOnly := true
    modes := [mode (damageAny 4 >> .gainLife .you 4) [anyTarget],
      mode (.discard (.target 0) 2) [tgtOpponent], mode (.draw .you 2), mode (.loseGame .you)] } }]
defcard 603 "Desecration Demon" "{2}{B}{B}" "Creature — Demon" 6/6 [.flying,
  whenever (.begins .beginCombat .each)
    (.eachPlayer .opponents (.mayDo .current (.sacrifice .current 1 .creature) .skip .skip) >>
      .whenC (.cmp .thatMuch .ge 1) (.tap me >> grow me))]
defcard 604 "Dread Summons" "{X}{B}{B}" "Sorcery" [
  spell (.mill .each .x >> make (.count (.only it .creature)) zombie22 (tapped := true))]
defcard 605 "Driver of the Dead" "{3}{B}" "Creature — Vampire" 3/2 [
  dies (.toBattlefield T) [tgtIn .graveyard (.creature &&& .owned &&& .mvLE 2)]]
defcard 606 "Duress" "{B}" "Sorcery" [
  spell (.revealHand (.target 0) >> .discard (.target 0) 1 (.nonland &&& .noncreature) .youChoose)
    [tgtOpponent]]
defcard 607 "Kalastria Highborn" "{B}{B}" "Creature — Vampire Shaman" 2/2 [
  whenever (.dies (.self ||| .tribe .vampire &&& .yours))
    (.mayPay .you [.mana (mana! "{B}")] (.loseLife (.target 0) 2 >> .gainLife .you 2) .skip)
    [tgtPlayer]]
defcard 608 "Knight of Malice" "{1}{B}" "Creature — Human Knight" 2/2 [.firstStrike,
  .hexproofFrom (.color .white), selfGets 1 0 [] (.cmp (countField (.color .white)) .ge 1)]
defcard 609 "Midnight Reaper" "{2}{B}" "Creature — Zombie Knight" 3/2 [
  whenever (.dies (.mine &&& .nontoken)) (damageEach .you 1 >> .draw .you 1)]
defcard 610 "Myojin of Night's Reach" "{5}{B}{B}{B}" "Legendary Creature — Spirit" 5/2 [
  entersWith 1 (.named "divinity") .wasCastFromHand,
  selfHas [.has .indestructible] (.isA .self (.counter (.named "divinity"))),
  act [.removeCounters (.named "divinity") 1] (.discardHand .opponents)]
defcard 611 "Nullpriest of Oblivion" "{1}{B}" "Creature — Vampire Cleric" 2/1 [
  .kicker (mana! "{3}{B}"), .lifelink, .menace,
  etb (.toBattlefield T) [tgtIn .graveyard (.creature &&& .owned)] .kicked]
defcard 612 "Pulse Tracker" "{B}" "Creature — Vampire Rogue" 1/1 [attacks (.loseLife .opponents 1)]
defcard 613 "Sanguine Indulgence" "{3}{B}" "Sorcery" [
  costsLess 3 (.cmp (.thisTurn .lifeGained .you) .ge 3),
  spell (.toHand T) [tgtIn .graveyard (.creature &&& .owned) 0 2]]
defcard 614 "Tribute to Hunger" "{2}{B}" "Instant" [
  spell (.sacrifice (.target 0) 1 .creature >> .gainLife .you (.total .toughness it)) [tgtOpponent]]
defcard 615 "Vampiric Rites" "{B}" "Enchantment" [
  act [.mana (mana! "{1}{B}"), .sacrifice 1 .creature] (.gainLife .you 1 >> .draw .you 1)]
defcard 616 "Vile Entomber" "{2}{B}{B}" "Creature — Zombie Warlock" 2/2 [.deathtouch,
  etb (.search .you .any 1 .graveyard)]
defcard 617 "Wishclaw Talisman" "{1}{B}" "Artifact" [entersWith 3 (.named "wish"),
  .activated { cost := [.mana (mana! "{1}"), .tap, .removeCounters (.named "wish") 1]
               yourTurnOnly := true
               body := Body.of (.search .you .any 1 .hand >>
                 .choosePlayer .opponents (.modify me [.control .current] .forever)) }]
defcard 706 "Angel of Vitality" "{2}{W}" "Creature — Angel" 2/2 [.flying,
  static (.replacement (.gainLife .you (.plus 1))), selfGets 2 2 [] (.cmp (.life .you) .ge 25)]
defcard 707 "Lyra Dawnbringer" "{3}{W}{W}" "Legendary Creature — Angel" 5/5 [.flying, .firstStrike,
  .lifelink, teamGets (.tribe .angel &&& .yours &&& .other) 1 1 [.has .lifelink]]
defcard 708 "Make a Stand" "{2}{W}" "Instant" [spell (pump (field .mine) 1 0 [.has .indestructible])]
defcard 709 "Confiscate" "{4}{U}{U}" "Enchantment — Aura" [.enchant .any, attachedHas [.control .you]]
defcard 710 "Negate" "{1}{U}" "Instant" [spell (.counterSpell T) [tgtSpell .noncreature]]
defcard 711 "Rite of Replication" "{2}{U}{U}" "Sorcery" [.kicker (mana! "{5}"),
  spell (.createCopy .you (.ite .kicked 5 1) (.target 0)) [tgt .creature]]
defcard 712 "Feed the Swarm" "{1}{B}" "Sorcery" [
  spell (.destroy T >> .loseLife .you (.stat .manaValue (.target 0)))
    [tgt ((.creature ||| .enchantment) &&& .theirs)]]
defcard 713 "Gatekeeper of Malakir" "{B}{B}" "Creature — Vampire Warrior" 2/2 [.kicker (mana! "{B}"),
  etb (.sacrifice (.target 0) 1 .creature) [tgtPlayer] .kicked]
defcard 714 "Massacre Wurm" "{3}{B}{B}{B}" "Creature — Phyrexian Wurm" 6/5 [
  etb (pump (field .enemy) (-2) (-2)), whenever (.dies .enemy) (.loseLife .event 2)]
defcard 730 "Hinterland Sanctifier" "{W}" "Creature — Rabbit Cleric" 1/2 [
  whenever (.enters (.mine &&& .other)) (.gainLife .you 1)]

end MTG.Cards.FDN
