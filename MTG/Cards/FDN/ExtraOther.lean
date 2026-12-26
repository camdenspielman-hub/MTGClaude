import MTG.Cards.FDN.Red

/-! # Foundations: multicolored cards, artifacts and lands from #562 on -/

namespace MTG.Cards.FDN

def isGate : Filter := .subtype (.land .gate)

defcard 562 "Goblin Firebomb" "{1}" "Artifact" [.flash,
  act [.mana (mana! "{7}"), .tap, .sacrificeSelf] (.destroy T) [tgt .any]]
defcard 563 "Pirate's Cutlass" "{3}" "Artifact — Equipment" [
  etb (.attach .self (.target 0)) [tgt (.tribe .pirate &&& .yours)], attachedGets 2 1,
  .equip (mana! "{2}")]
defcard 564 "Uncharted Haven" "" "Land" [entersTapped, static (.replacement (.asEnters .color)),
  act [.tap] (.addMana .chosenColor)]
defcard 651 "Aurelia, the Warleader" "{2}{R}{R}{W}{W}" "Legendary Creature — Angel" 3/4 [
  .flying, .vigilance, .haste,
  whenever (.attacks .self) (.untap (field .mine) >> .extraCombat false) (perTurn := some 1)]
defcard 652 "Ayli, Eternal Pilgrim" "{W}{B}" "Legendary Creature — Kor Cleric" 2/3 [.deathtouch,
  act [.mana (mana! "{1}"), .sacrifice 1 (.creature &&& .other)]
    (.gainLife .you (.stat .toughness .paid)),
  .activated { cost := [.mana (mana! "{1}{W}{B}"), .sacrifice 1 (.creature &&& .other)]
               body := Body.of (.exile T) [tgt .nonland]
               cond := .cmp (.life .you) .ge (.startingLife .you + 10) }]
defcard 653 "Cloudblazer" "{3}{W}{U}" "Creature — Human Scout" 2/2 [.flying,
  etb (.gainLife .you 2 >> .draw .you 2)]
defcard 654 "Deadly Brew" "{B}{G}" "Sorcery" [
  spell (.sacrifice .each 1 (.creature ||| .planeswalker) >> .note 0 >>
    .whenC (.cmp (.count (.only it .yours)) .ge 1)
      (.chooseObjects .you .graveyard (.permanentCard &&& .owned &&& ~~~(.is (.noted 0))) 0 1 >>
        .toHand it))]
defcard 655 "Drogskol Reaver" "{5}{W}{U}" "Creature — Spirit" 3/5 [.flying, .doubleStrike, .lifelink,
  whenever (.gainsLife .you) (.draw .you 1)]
defcard 656 "Dryad Militant" "{G/W}" "Creature — Dryad Soldier" 2/1 [
  static (.replacement (.goesElsewhere .instantOrSorcery none .graveyard .exile .top))]
defcard 657 "Enigma Drake" "{1}{U}{R}" "Creature — Drake" 0/4 [.flying,
  staticIn everywhere (.defines [.setPT (some (countYard .instantOrSorcery)) none])]
defcard 658 "Garna, Bloodfist of Keld" "{1}{B}{R}{R}" "Legendary Creature — Human Berserker" 4/3 [
  whenever (.dies (.mine &&& .other &&& .attacking)) (.draw .you 1),
  whenever (.dies (.mine &&& .other &&& ~~~.attacking)) (damageEach .opponents 1)]
defcard 659 "Halana and Alena, Partners" "{2}{R}{G}" "Legendary Creature — Human Ranger" 2/3 [
  .reach, .firstStrike,
  atYour .beginCombat (grow T (.stat .power .self) >> gain T [.has .haste]) [tgt (.mine &&& .other)]]
defcard 660 "Immersturm Predator" "{2}{B}{R}" "Creature — Vampire Dragon" 3/3 [.flying,
  whenever (.taps .self) (.exile T >> grow me) [tgtIn .graveyard .any 0 1],
  act [.sacrifice 1 (.creature &&& .other)] (gain me [.has .indestructible] >> .tap me)]
defcard 661 "Maelstrom Pulse" "{1}{B}{G}" "Sorcery" [
  spell (.destroy (.union T (field (.sameNameAs (.target 0))))) [tgt .nonland]]
defcard 662 "Mortify" "{1}{W}{B}" "Instant" [spell (.destroy T) [tgt (.creature ||| .enchantment)]]
defcard 663 "Ovika, Enigma Goliath" "{5}{U}{R}" "Legendary Creature — Phyrexian Nightmare" 6/6 [
  .flying, .ward [.mana (mana! "{3}"), .life 3],
  whenever (.casts .you .noncreature)
    (make (.stat .manaValue .event) (tok "Phyrexian Goblin" [.red] [.phyrexian, .goblin] 1 1) >>
      gain it [.has .haste])]
defcard 664 "Prime Speaker Zegana" "{2}{G}{G}{U}{U}" "Legendary Creature — Merfolk Wizard" 1/1 [
  entersWith (.greatest .power (field (.mine &&& .other))), etb (.draw .you (.stat .power .self))]
defcard 665 "Savage Ventmaw" "{4}{R}{G}" "Creature — Dragon" 4/4 [.flying,
  attacks (.addMana (.exactly (List.replicate 3 (.color .red) ++ List.replicate 3 (.color .green)))
    { untilEndOfTurn := true })]
defcard 666 "Teach by Example" "{U/R}{U/R}" "Instant" [
  spell (.delayed (.casts .you .instantOrSorcery) (Body.of (.copySpell .event 1)) true .endOfTurn)]
defcard 667 "Trygon Predator" "{1}{G}{U}" "Creature — Beast" 2/3 [.flying,
  hitsPlayer (.may (.destroy T)) [tgt ((.artifact ||| .enchantment) &&& .controlledBy .event)]]
defcard 668 "Wilt-Leaf Liege" "{1}{G/W}{G/W}{G/W}" "Creature — Elf Knight" 4/4 [
  teamGets (.mine &&& .other &&& .color .green) 1 1, teamGets (.mine &&& .other &&& .color .white) 1 1,
  staticIn [.hand] (.replacement .discardedByOpponent)]
defcard 669 "Basilisk Collar" "{1}" "Artifact — Equipment" [
  attachedHas [.has .deathtouch, .has .lifelink], .equip (mana! "{2}")]
defcard 670 "Cultivator's Caravan" "{3}" "Artifact — Vehicle" 5/5 [tapForAny, .crew 3]
defcard 671 "Darksteel Colossus" "{11}" "Artifact Creature — Golem" 11/11 [.trample, .indestructible,
  staticIn everywhere (.replacement (.goesElsewhere .self none .graveyard .library .shuffled))]
defcard 672 "Diamond Mare" "{2}" "Artifact Creature — Horse" 1/3 [
  static (.replacement (.asEnters .color)), whenever (.casts .you .chosenColor) (.gainLife .you 1)]
defcard 673 "Feldon's Cane" "{1}" "Artifact" [
  act [.tap, .exileSelf] (.shuffleGraveyardIntoLibrary .you)]
defcard 674 "Fireshrieker" "{3}" "Artifact — Equipment" [
  attachedHas [.has .doubleStrike], .equip (mana! "{2}")]
defcard 675 "Gate Colossus" "{8}" "Artifact Creature — Construct" 8/8 [.affinity isGate,
  selfHas [.quality (.cantBeBlockedBy (.creature &&& .powerLE 2))],
  .triggered { event := .enters (isGate &&& .yours), zones := [.graveyard]
               body := Body.of (.may (.toLibrary me .top)) }]
defcard 676 "Mazemind Tome" "{2}" "Artifact — Book" [
  act [.tap, .putCounters (.named "page") 1] (.scry 1),
  act [.mana (mana! "{2}"), .tap, .putCounters (.named "page") 1] (.draw .you 1),
  whenever (.state (.cmp (.counters (.named "page") .self) .ge 4))
    (.exile me >> .whenC (.cmp .thatMuch .ge 1) (.gainLife .you 4))]
defcard 677 "Pyromancer's Goggles" "{5}" "Legendary Artifact" [
  act [.tap] (.addMana (.exactly [.color .red]) { copies := some (.color .red &&& .instantOrSorcery) })]
defcard 678 "Ramos, Dragon Engine" "{6}" "Legendary Artifact Creature — Dragon" 4/4 [.flying,
  whenever (.casts .you .any) (grow me (.colorsOf (.ref .event))),
  .activated { cost := [.removeCounters .p1p1 5], perTurn := some 1
               body := Body.of (.addMana (.exactly (Color.all.flatMap fun c => [.color c, .color c]))) }]
defcard 679 "Sorcerous Spyglass" "{2}" "Artifact" [
  static (.replacement (.asEnters .cardNameAfterLooking)), static (.cantActivate .chosenName true)]
defcard 680 "Soul-Guide Lantern" "{1}" "Artifact" [
  etb (.exile T) [tgtIn .graveyard .any],
  act [.tap, .sacrificeSelf] (.exileGraveyard .opponents),
  act [.mana (mana! "{1}"), .tap, .sacrificeSelf] (.draw .you 1)]
defcard 681 "Steel Hellkite" "{6}" "Artifact Creature — Dragon" 5/5 [.flying,
  act [.mana (mana! "{2}")] (pump me 1 0),
  .activated { cost := [.mana (mana! "{X}")], perTurn := some 1
               body := Body.of (.destroy (field (.nonland &&& .stat .manaValue .eq .x &&&
                 .controllerCombatDamagedBy .self))) }]
defcard 682 "Three Tree Mascot" "{2}" "Artifact Creature — Shapeshifter" 2/1 [.kw .changeling,
  .activated { cost := [.mana (mana! "{1}")], perTurn := some 1
               body := Body.of (.addMana (.anyOneColor 1)) }]

/-- "This land enters tapped.  {T}: Add {a} or {b}." -/
def guildgate (a b : Color) : List Ability := [entersTapped, tapForOneOf [a, b]]
/-- "This land enters tapped.  When this land enters, scry 1.  {T}: Add {a} or {b}." -/
def temple (a b : Color) : List Ability := [entersTapped, etb (.scry 1), tapForOneOf [a, b]]

defcard 683 "Azorius Guildgate" "" "Land — Gate" (guildgate .white .blue)
defcard 684 "Boros Guildgate" "" "Land — Gate" (guildgate .red .white)
defcard 685 "Crawling Barrens" "" "Land" [tapFor [.colorless],
  act [.mana (mana! "{4}")] (grow me 2 >> .may (.modify me [.addTypes [.creature],
    .addSubtypes [.creature .elemental], .setPT (some 0) (some 0)] .endOfTurn))]
defcard 686 "Cryptic Caves" "" "Land" [tapFor [.colorless],
  .activated { cost := [.mana (mana! "{1}"), .tap, .sacrificeSelf], cond := youControl .land 5
               body := Body.of (.draw .you 1) }]
defcard 687 "Demolition Field" "" "Land" [tapFor [.colorless],
  act [.mana (mana! "{2}"), .tap, .sacrificeSelf] (.destroy T >>
      .mayDo (.controller (.target 0)) (.search (.controller (.target 0)) .basicLand 1 .battlefield)
        .skip .skip >>
      .may (.search .you .basicLand 1 .battlefield))
    [tgt (.land &&& ~~~(.supertype .basic) &&& .theirs)]]
defcard 688 "Dimir Guildgate" "" "Land — Gate" (guildgate .blue .black)
defcard 689 "Golgari Guildgate" "" "Land — Gate" (guildgate .black .green)
defcard 690 "Gruul Guildgate" "" "Land — Gate" (guildgate .red .green)
defcard 691 "Izzet Guildgate" "" "Land — Gate" (guildgate .blue .red)
defcard 692 "Orzhov Guildgate" "" "Land — Gate" (guildgate .white .black)
defcard 693 "Rakdos Guildgate" "" "Land — Gate" (guildgate .black .red)
defcard 694 "Selesnya Guildgate" "" "Land — Gate" (guildgate .green .white)
defcard 695 "Simic Guildgate" "" "Land — Gate" (guildgate .green .blue)
defcard 696 "Temple of Abandon" "" "Land" (temple .red .green)
defcard 697 "Temple of Deceit" "" "Land" (temple .blue .black)
defcard 698 "Temple of Enlightenment" "" "Land" (temple .white .blue)
defcard 699 "Temple of Epiphany" "" "Land" (temple .blue .red)
defcard 700 "Temple of Malady" "" "Land" (temple .black .green)
defcard 701 "Temple of Malice" "" "Land" (temple .black .red)
defcard 702 "Temple of Mystery" "" "Land" (temple .green .blue)
defcard 703 "Temple of Plenty" "" "Land" (temple .green .white)
defcard 704 "Temple of Silence" "" "Land" (temple .white .black)
defcard 705 "Temple of Triumph" "" "Land" (temple .red .white)
defcard 721 "Boros Charm" "{R}{W}" "Instant" [
  spellModes [mode (damageAny 4) [{ filter := some .planeswalker, players := some .each }],
    mode (gain (field .yours) [.has .indestructible]),
    mode (gain T [.has .doubleStrike]) [tgt .creature]]]
defcard 722 "Unflinching Courage" "{1}{G}{W}" "Enchantment — Aura" [.enchant .creature,
  attachedGets 2 2 [.has .trample, .has .lifelink]]
defcard 723 "Adaptive Automaton" "{3}" "Artifact Creature — Construct" 2/2 [
  static (.replacement (.asEnters .creatureType)), selfHas [.addChosenType],
  teamGets (.mine &&& .other &&& .chosenType) 1 1]
defcard 724 "Expedition Map" "{1}" "Artifact" [
  act [.mana (mana! "{2}"), .tap, .sacrificeSelf] (.search .you .land 1 .hand)]
defcard 725 "Gilded Lotus" "{5}" "Artifact" [act [.tap] (.addMana (.anyOneColor 3))]
defcard 726 "Hedron Archive" "{4}" "Artifact" [tapFor [.colorless, .colorless],
  act [.mana (mana! "{2}"), .tap, .sacrificeSelf] (.draw .you 2)]
defcard 727 "Maze's End" "" "Land" [entersTapped, tapFor [.colorless],
  act [.mana (mana! "{3}"), .tap, .returnToHand 1 .self]
    (.search .you isGate 1 .battlefield >>
      .whenC (.cmp (.differentNames (field (isGate &&& .yours))) .ge 10) (.winGame .you))]

end MTG.Cards.FDN
