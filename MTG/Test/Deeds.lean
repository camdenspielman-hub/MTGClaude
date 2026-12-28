import MTG.Test.Made

/-!
# Things with a name

Abilities that ask whether something with a name was done: crewing, exploiting, plotting, facing a
dilemma, and other events that few cards look for.
-/

namespace MTG.Test
open MTG MTG.Cards MTG.Test.Made
open Filter

private def ench (name : String) (as : List Ability) : Card :=
  card name [.generic 1] { types := [.enchantment] } as
private def art (name : String) (as : List Ability) : Card := card name [.generic 1] { types := [.artifact] } as
private def gain (n : Amount := 1) : Effect := .gainLife .you n
/-- An enchantment that gains 1 life whenever this happens. -/
private def watch (t : Trigger) (n : Amount := 1) (cond : Cond := .always) : Card :=
  ench "Watcher" [whenever t (gain n) [] cond]
private def car (as : List Ability := []) (n : Nat := 2) : Card :=
  { front := { name := "Car", manaCost := some [.generic 2], power := some 3, toughness := some 3
               line := { types := [.artifact], subtypes := [.artifact .vehicle] }
               abilities := kw .crew n :: as } }
private def stage (name : String) (sides : List Side) (adjust : Game → Game) (script : List (List Say))
    (checks : Result → List (String × Bool)) (unfinished := false) : Test :=
  { name, start := fun _ => adjust (position sides), script, checks, unfinished }

private def keywordDeeds : List Test :=
  let pilot : Card := cr "Pilot" 1 2 2 [whenever (.does .you .crew .self) (gain 1)]
  let clumsy : Card := cr "Clumsy" 1 2 2 [selfHas [.quality (.cant .crew)]]
  let becomes : Ability := whenever (.does .you .becomeCrewed .self) (gain 2) []
    (.isA .eventOthers (.tribe .elf))
  let horse : Card := cr "Horse" 1 3 3 [kw .saddle 2]
  let exploiter : Card := cr "Butcher" 1 2 2 [kw .exploit, whenever (.does .you .exploit .self) (gain 3)]
  let gifted : Card := cr "Giver" 1 2 2 (Ability.gift Ability.giftCard)
  let giftSpell : Card := sorcery "Present" 1 (Ability.giftSpell Ability.giftCard (gain 3))
  let boaster (a : Ability) : Card := cr "Boaster" 1 2 2 [a]
  let boast : Ability := Ability.boast { cost := g 1, body := Body.of (gain 2) }
  let exhaust : Ability := Ability.exhaust { cost := g 1, body := Body.of (gain 2) }
  [ k "crewing a Vehicle" [{ field := [car, pilot] }, {}] [[.use "Car", .pick ["Pilot"]]] fun r => [("triggered", r.life 0 == 21), ("tapped", r.tapped "Pilot")],
    k "a creature that can't crew" [{ field := [car, clumsy] }, {}] [[.use "Car", .pick ["Clumsy"]]] (unfinished := true) fun r => [("untapped", !r.tapped "Clumsy")],
    k "a Vehicle becomes crewed by an Elf" [{ field := [car [becomes], cr "Elf" 1 2 2 [] [.elf]] }, {}] [[.use "Car", .pick ["Elf"]]] fun r => [("triggered", r.life 0 == 22)],
    k "a Vehicle becomes crewed by a Human" [{ field := [car [becomes], cr "Man" 1 2 2] }, {}] [[.use "Car", .pick ["Man"]]] fun r => [("no trigger", r.life 0 == 20)],
    k "saddling" [{ field := [horse, cr "Rider" 1 2 2 [whenever (.does .you .saddle .self (.tribe .human)) (gain 1)]] }, {}] [[.use "Horse", .pick ["Rider"]]] fun r => [("triggered", r.life 0 == 21)],
    k "exploiting a creature" [{ field := bear :: wastes 1, hand := [exploiter] }, {}] [[.cast "Butcher", .yes, .pick ["Bear"]]] fun r => [("triggered", r.life 0 == 23), ("sacrificed", r.count .graveyard "Bear" == 1)],
    k "exploit declined" [{ field := bear :: wastes 1, hand := [exploiter] }, {}] [[.cast "Butcher", .no]] fun r => [("no trigger", r.life 0 == 20)],
    k "mentoring" [{ field := [cr "Mentor" 1 3 3 [kw .mentor, whenever (.does .you .mentor .self .creature) (gain 1)], cr "Pupil" 1 1 1] }, {}]
      [[.wait .beginCombat, .attack ["Mentor", "Pupil"], .pick ["Pupil"], .wait .endCombat]] fun r => [("triggered", r.life 0 == 21), ("counter", r.counters "Pupil" .p1p1 == 1)],
    k "training" [{ field := [cr "Trainee" 1 1 1 [kw .training, whenever (.does .you .train .self) (gain 1)], cr "Big" 1 3 3] }, {}]
      [[.attack ["Trainee", "Big"], .wait .endCombat]] fun r => [("triggered", r.life 0 == 21), ("counter", r.counters "Trainee" .p1p1 == 1)],
    k "a creature boasts" [{ field := boaster boast :: watch (.does .you .boast .creature) :: wastes 1 }, {}]
      [[.attack ["Boaster"], .wait .declareBlockers, .use "Boaster"]] fun r => [("both", r.life 0 == 23)],
    k "activating an exhaust ability" [{ field := boaster exhaust :: watch (.does .you .exhaust .creature) :: ench "Rest" [act [] (.ite (.cmp (.deeds .exhaust .you) .eq 0) (gain 50) (gain 5))] :: wastes 1 }, {}]
      [[.use "Boaster", .resolve, .use "Rest"]] fun r => [("not unexhausted", r.life 0 == 28)],
    k "a permanent gives a gift" [{ field := watch (.does .you .giveGift) :: wastes 1, hand := [gifted] }, {}, {}]
      [[.cast "Giver", .yes, .pick ["player 2"]]] fun r => [("the promised opponent drew", r.handSize 2 == 1 && r.handSize 1 == 0), ("triggered", r.life 0 == 21)],
    k "an instant or sorcery gives a gift" [{ field := watch (.does .you .giveGift) :: wastes 1, hand := [giftSpell] }, {}, {}]
      [[.cast "Present", .yes, .pick ["player 2"]]] fun r => [("the promised opponent drew", r.handSize 2 == 1), ("triggered", r.life 0 == 24)],
    k "no gift" [{ field := watch (.does .you .giveGift) :: wastes 1, hand := [giftSpell] }, {}]
      [[.cast "Present", .no]] fun r => [("just the spell", r.life 0 == 23 && r.handSize 1 == 0)],
    k "firebending" [{ field := [cr "Bender" 1 2 2 [kw .firebending 1], watch (.does .you .firebend)] }, {}]
      [[.attack ["Bender"], .wait .endCombat]] fun r => [("triggered", r.life 0 == 21)],
    k "manifesting dread" [{ field := watch (.does .you .manifestDread) :: wastes 1, hand := [sorcery "Dread" 1 [spell Act.manifestDread]] }, {}]
      [[.cast "Dread"]] fun r => [("triggered", r.life 0 == 21)],
    k "airbending" [{ field := watch (.does .you .airbend) :: wastes 1, hand := [sorcery "Gust" 1 [spell (Act.airbend T) [tgt .creature]]] }, { field := [bear] }]
      [[.cast "Gust", .pick ["Bear"]]] fun r => [("triggered", r.life 0 == 21), ("exiled", r.count .exile "Bear" == 1)],
    k "airbending nothing" [{ field := watch (.does .you .airbend) :: wastes 1, hand := [sorcery "Gust" 1 [spell (Act.airbend T) [tgt .creature 0 1]]] }, { field := [bear] }]
      [[.cast "Gust", .pick []]] fun r => [("no trigger", r.life 0 == 20)],
    k "earthbending" [{ field := watch (.does .you .earthbend) :: wastes 1, hand := [sorcery "Quake" 1 [spell (Act.earthbend 2) [Act.earthbendTarget]]] }, {}]
      [[.cast "Quake", .pick ["Forest"]]] fun r => [("triggered", r.life 0 == 21), ("2/2 land", r.pt "Forest" == some (2, 2))],
    k "waterbending" [{ field := [watch (.does .you .waterbend), art "Pump" [act [.waterbend 2] (gain 5)], bear] ++ wastes 1 }, {}]
      [[.use "Pump", .pick ["Bear"]]] fun r => [("triggered", r.life 0 == 26)],
    k "blighting as an instruction and as a cost" [{ field := [watch (.does .you .blight), cr "Big" 1 5 5, art "Curse" [act [Act.blightCost 1] (Act.blight 2)]] }, {}]
      [[.use "Curse"]] fun r => [("twice", r.life 0 == 22), ("three counters", r.counters "Big" .m1m1 == 3)],
    k "assimilated with this" [{ field := [cr "Queen" 1 2 2 [act [.tap] (Act.assimilate T) [tgt .creature], teamGets (.linkedTo .self) 3 0]] ++ wastes 1, hand := [] }, { field := [bear, bear "Other"] }]
      [[.use "Queen", .pick ["Bear"]]] fun r => [("only that one", r.pt "Bear" == some (6, 3) && r.pt "Other" == some (2, 2)), ("mine", r.count .battlefield "Bear" (some 0) == 1)],
    k "X as it became monstrous" [{ field := cr "Hydra" 1 2 2 [act [.mana [.x]] (Act.monstrosity .x), whenever (.dies .self) (gain (.notedNumber .self))] :: wastes 4, hand := [kill] }, {}]
      [[.use "Hydra", .num 3, .resolve, .cast "Kill", .pick ["Hydra"]]] fun r => [("3 life", r.life 0 == 23)],
    k "something was activated this turn" [{ field := [art "Orb" [act [] (gain 1)], art "Idle" [act [] (gain 1)]] ++ wastes 1, hand := [sorcery "Smash" 1 [spell (.destroy (field (.did .activate none &&& .artifact)))]] }, {}]
      [[.use "Orb", .resolve, .cast "Smash"]] fun r => [("destroyed", r.count .graveyard "Orb" == 1 && r.count .battlefield "Idle" == 1)],
    k "a station ability that uses toughness" [{ field := [art "Ship" [kw .station], cr "Wall" 1 0 4, ench "Plan" [teamHas .yours [.quality (.stationsWith .toughness)]]] }, {}]
      [[.use "Ship", .pick ["Wall"]]] fun r => [("four counters", r.counters "Ship" (.named "charge") == 4)],
    k "whoever lets you beam others up stays" [{ field := [cr "Scotty" 2 2 2 [static (.modifyIn .graveyard .owned [.beamUpForManaCost])], bear] ++ wastes 1, graveyard := [sorcery "Beam" 1 [spell (gain 5)]] }, {}]
      [[.cast "Beam"]] fun r => [("the other one went", has r .battlefield "Scotty" && has r .hand "Bear"), ("cast", r.life 0 == 25)],
    k "… and can't be beamed up alone" [{ field := cr "Scotty" 2 2 2 [static (.modifyIn .graveyard .owned [.beamUpForManaCost])] :: wastes 1, graveyard := [sorcery "Beam" 1 [spell (gain 5)]] }, {}]
      [[.cast "Beam"]] fun r => [("taken back", has r .battlefield "Scotty" && has r .graveyard "Beam")],
    k "a creature that can't be beamed up" [{ field := cr "Stuck" 1 1 1 [selfHas [.quality (.cant .beamUp)]] :: wastes 3, graveyard := [sorcery "Beam" 1 [kw .beamMeUp 0 (g 1), spell (gain 5)]] }, {}]
      [[.cast "Beam"]] (unfinished := false) fun r => [("not possible", r.life 0 == 20 && r.count .battlefield "Stuck" == 1)] ]

private def otherDeeds : List Test :=
  let modal : Card := sorcery "Modal" 1 [spellModes [mode (gain 2), mode (.draw .you 1)]]
  let over : Card := sorcery "Over" 1 (Ability.altText .overload (g 1) (mode (gain 2)) (mode (gain 3)))
  let plotter : Card := sorcery "Plan" 3 [kw .plot 0 (g 1), spell (gain 5)]
  let teller : Card := sorcery "Tale" 3 [kw .foretell 0 (g 1), spell (gain 5)]
  let counter : Card := instant "Deny" 1 [spell (.counterSpell T) [tgtSpell]]
  let steal : Card := sorcery "Steal" 1 [spell (.modify T [.control .you] .forever) [tgt .creature]]
  let equip : Card := { front := { name := "Sword", manaCost := some [.generic 1]
                                   line := { types := [.artifact], subtypes := [.artifact .equipment] }
                                   abilities := [Ability.equip [.generic 1], attachedGets 1 1,
                                     whenever (.does .each .unattach .self .creature) (gain 4)] } }
  [ k "facing a dilemma" [{ field := watch (.does .you .faceDilemma) :: wastes 1, hand := [modal] }, {}] [[.cast "Modal", .pick ["mode 0"]]] fun r => [("triggered", r.life 0 == 23)],
    k "overload is no dilemma" [{ field := watch (.does .you .faceDilemma) :: wastes 1, hand := [over] }, {}] [[.cast "Over"]] fun r => [("no trigger", r.life 0 == 22)],
    k "plotting a card" [{ field := watch (.does .you .plot) :: wastes 1, hand := [plotter] }, {}] [[.aside "Plan"]] fun r => [("triggered", r.life 0 == 21), ("exiled", r.count .exile "Plan" == 1)],
    k "plotting from the graveyard" [{ field := ench "Plan B" [static (.asideFrom "plotted" .graveyard .sorcery)] :: wastes 1, graveyard := [plotter] }, {}]
      [[.aside "Plan", .wait .upkeep, .wait .main1 true, .cast "Plan"]] fun r => [("cast later", r.life 0 == 25)],
    k "a card becomes plotted" [{ field := wastes 1, hand := [sorcery "Plot it" 1 [spell (.exile T >> Act.becomePlotted T) [tgtIn .graveyard .sorcery]]], graveyard := [sorcery "Gen" 9 [spell (gain 5)]] }, {}]
      [[.cast "Plot it", .pick ["Gen"], .wait .upkeep, .wait .main1 true, .cast "Gen"]] fun r => [("cast later", r.life 0 == 25)],
    k "a card that became plotted can't be cast yet" [{ field := wastes 1, hand := [sorcery "Plot it" 1 [spell (.exile T >> Act.becomePlotted T) [tgtIn .graveyard .sorcery]]], graveyard := [sorcery "Gen" 9 [spell (gain 5)]] }, {}]
      [[.cast "Plot it", .pick ["Gen"], .resolve, .cast "Gen", .wait .endStep]] fun r => [("not this turn", r.game.turn > 5)],
    k "foretelling a card" [{ field := watch (.does .you .foretell) :: wastes 2, hand := [teller] }, {}] [[.aside "Tale"]] fun r => [("triggered", r.life 0 == 21)],
    k "a card becomes foretold, with a cost" [{ field := wastes 1, hand := [sorcery "Omen" 1 [spell (.exile T >> Act.becomeForetold T (g 1)) [tgtIn .graveyard .sorcery]]], graveyard := [sorcery "Gen" 9 [spell (gain 5)]] }, {}]
      [[.cast "Omen", .pick ["Gen"], .wait .upkeep, .wait .main1 true, .cast "Gen"]] fun r => [("cast for {1}", r.life 0 == 25)],
    k "a spell was warped this turn" [{ field := watch (.begins .endStep .you) 3 (.cmp (.deeds .warp .each) .ge 1) :: wastes 1, hand := [cr "Warper" 4 2 2 [kw .warp 0 (g 1)]] }, {}]
      [[.cast "Warper" 1, .wait .cleanup]] fun r => [("triggered", r.life 0 == 23)],
    k "phasing out" [{ field := [cr "Ghost" 1 2 2 [whenever (.does .you .phaseOut .self) (gain 4)]] ++ wastes 1, hand := [instant "Fade" 1 [spell (.phaseOut T) [tgt .creature]]] }, {}]
      [[.cast "Fade", .pick ["Ghost"]]] fun r => [("triggered", r.life 0 == 24), ("gone", r.count .battlefield "Ghost" == 0)],
    k "becoming unattached because the creature dies" [{ field := [equip, bear] ++ wastes 2, hand := [kill] }, {}]
      [[.use "Sword", .pick ["Bear"], .resolve, .cast "Kill", .pick ["Bear"]]] fun r => [("triggered", r.life 0 == 24)],
    k "becoming unattached because the Equipment leaves" [{ field := [equip, bear] ++ wastes 2, hand := [sorcery "Smash" 1 [spell (.destroy T) [tgt .artifact]]] }, {}]
      [[.use "Sword", .pick ["Bear"], .resolve, .cast "Smash", .pick ["Sword"]]] fun r => [("triggered once", r.life 0 == 24)],
    k "becoming unattached by moving to another creature" [{ field := [equip, bear, bear "Cub"] ++ wastes 2 }, {}]
      [[.use "Sword", .pick ["Bear"], .resolve, .use "Sword", .pick ["Cub"]]] fun r => [("triggered", r.life 0 == 24), ("moved", r.pt "Cub" == some (3, 3))],
    k "losing control of a creature" [{ field := wastes 1, hand := [steal] }, { field := [cr "Loyal" 1 2 2 [whenever (.does .you .loseControl .self) (gain 4)]] }]
      [[.cast "Steal", .pick ["Loyal"]]] fun r => [("its old controller", r.life 1 == 24 && r.life 0 == 20)],
    k "a spell you control is countered" [{ field := watch (.does .opponents .counter (.controlledBy .you)) :: wastes 1, hand := [sorcery "Gen" 1 [spell (gain 5)]] }, { field := wastes 1, hand := [counter] }]
      [[.cast "Gen"], [.cast "Deny", .pick ["Gen"]]] fun r => [("triggered", r.life 0 == 21)],
    k "a player attacks another player" [{ field := [bear "A", bear "B", watch (.playerAttacksPlayer .you .opponents)] }, {}, {}]
      [[.attack ["A attacks player 1", "B attacks player 2"], .wait .endCombat]] fun r => [("once for each", r.life 0 == 22)],
    k "attacking a player alone" [{ field := [bear "A", bear "B", bear "C", watch (.attacksPlayerAlone .creature)] }, {}, {}]
      [[.attack ["A attacks player 1", "B attacks player 2", "C attacks player 2"], .wait .endCombat]] fun r => [("only one of them", r.life 0 == 21)],
    k "creatures that had to attack" [{ field := [cr "Wild" 1 2 2 [selfHas [.quality .mustAttack]], bear, atkWatch] }, {}]
      [[.attack ["Wild", "Bear"], .wait .endCombat]] fun r => [("one", r.life 0 == 21)],
    k "blocked by two or more creatures" [{ field := [cr "Hero" 1 5 5 [whenever (.blockedByNumber .self .ge 2) (gain .eventAmount)]] }, { field := [bear "A", bear "B"] }]
      [[.attack ["Hero"], .wait .endCombat], [.block [("A", "Hero"), ("B", "Hero")]]] fun r => [("triggered", r.life 0 == 22)],
    k "blocked by one creature" [{ field := [cr "Hero" 1 5 5 [whenever (.blockedByNumber .self .ge 2) (gain .eventAmount)]] }, { field := [bear "A", bear "B"] }]
      [[.attack ["Hero"], .wait .endCombat], [.block [("A", "Hero")]]] fun r => [("no trigger", r.life 0 == 20)] ]
where
  atkWatch : Card := ench "Umpire" [whenever (.attacks .hadToAttack) (.gainLife .you 1)]

private def onceTests : List Test :=
  let herald : Card := instant "Herald" 1 [static (.additionalCost [.either (.behold (.tribe .dragon)) (.mana [.generic 1])]),
    spell (.sacrificeThose (field (.tribe .dragon)) >> .ite .beheld (gain 5) (gain 1))]
  let looter : Card := ench "Looter" [whenever (.gainsLife .you) (.mayDo .you (.onceEachTurn (.draw .you 1)) .skip .skip)]
  let heal : Card := instant "Heal" 1 [spell (gain 1)]
  let payer : Card := sorcery "Pay" 1 [spell (.mayPayOften .you (g 1) (.whenYouDo (Body.of (gain (.thatMuch * 10)))))]
  let dfc : Card := { front := { name := "Moth", manaCost := some [.generic 1], power := some 1, toughness := some 1
                                 line := { types := [.creature], subtypes := [.creature .insect] }
                                 abilities := [act [] (.delayed (.begins .beginCombat .each) (Body.of (.transform (.ref .self))))] }
                      back := some { name := "Mothman", power := some 4, toughness := some 4
                                     line := { types := [.creature], subtypes := [.creature .insect] } }
                      layout := .transforming }
  let shielded : Card := cr "Saint" 1 1 5 [static (.replacement (.andThen
    (.damage .any (some .self) none none .prevent) (.draw .you .eventAmount)))]
  [ k "a Dragon was beheld, though it's gone now" [{ field := cr "Drake" 1 1 1 [] [.dragon] :: wastes 1, hand := [herald] }, {}]
      [[.cast "Herald", .pick ["mode 0"], .pick ["Drake"]]] fun r => [("beheld", r.life 0 == 25)],
    k "no Dragon was beheld" [{ field := cr "Drake" 1 1 1 [] [.dragon] :: wastes 2, hand := [herald] }, {}]
      [[.cast "Herald", .pick ["mode 1"]]] fun r => [("paid instead", r.life 0 == 21)],
    k "do this only once each turn" [{ field := looter :: wastes 2, hand := [heal, heal] }, {}]
      [[.cast "Heal", .yes, .resolve, .cast "Heal", .yes]] (unfinished := true) fun r => [("one card", (r.game.player 0).hand.length ≤ 3), ("life", r.life 0 == 22)],
    k "declining doesn't use it up" [{ field := looter :: wastes 2, hand := [heal, heal] }, {}]
      [[.cast "Heal", .no, .resolve, .cast "Heal", .yes]] fun r => [("one card", r.handSize 0 == 1), ("life", r.life 0 == 22)],
    k "paying several times triggers once" [{ field := ench "Watcher" [whenever (.gainsLife .you) (.draw .you 1)] :: wastes 4, hand := [payer] }, {}]
      [[.cast "Pay", .yes, .yes, .yes, .no]] fun r => [("one trigger", r.life 0 == 50 && r.handSize 0 == 1)],
    k "two delayed abilities transform it only once" [{ field := [dfc] }, {}]
      [[.use "Moth", .resolve, .use "Moth", .wait .declareAttackers]] fun r => [("transformed once", r.count .battlefield "Mothman" == 1)],
    k "something else happens after damage is prevented" [{ field := bolt :: [shielded] ++ wastes 1, hand := [bolt] }, {}]
      [[.cast "Bolt", .pick ["Saint"]]] fun r => [("three cards", r.handSize 0 == 3), ("alive", r.count .battlefield "Saint" == 1)],
    k "prowl counts a source that has left" [{ field := [cr "Rogue" 1 2 2 [act [.sacrificeSelf] .skip] [.rogue]] ++ wastes 1, hand := [cr "Thief" 5 3 3 [kw .prowl 0 (g 1)] [.rogue]] }, {}]
      [[.attack ["Rogue"], .wait .main2, .use "Rogue", .resolve, .cast "Thief" 1]] fun r => [("cast", r.count .battlefield "Thief" == 1)],
    k "freerunning counts an Assassin that has left" [{ field := [cr "Ezio" 1 2 2 [act [.sacrificeSelf] .skip] [.assassin]] ++ wastes 1, hand := [sorcery "Leap" 5 [kw .freerunning 0 (g 1), spell (gain 5)]] }, {}]
      [[.attack ["Ezio"], .wait .main2, .use "Ezio", .resolve, .cast "Leap" 1]] fun r => [("cast", r.life 0 == 25)],
    stage "dethrone doesn't look at planeswalkers" [{ field := [cr "Usurper" 1 2 2 [kw .dethrone]], life := 10 }, { field := [planeswalker "Walker" [.generic 3] { types := [.planeswalker] } 5 []] }]
      (fun g => match g.battlefield.find? fun o => (g.obj o).card.name == "Walker" with
        | some o => g.modifyObj o fun ob => { ob with counters := [(.loyalty, 5)] }
        | none => g)
      [[.attack ["Usurper attacks Walker"], .wait .endCombat]] fun r => [("no counter", r.counters "Usurper" .p1p1 == 0), ("hit", r.counters "Walker" .loyalty == 3)],
    k "an action as you cascade" [{ field := ench "Greed" [static (.asYouCascade (.toHand (.only it .land)))] :: wastes 3, hand := [sorcery "Storm" 3 [kw .cascade, spell (gain 1)]], library := [forest, plains, sorcery "Gen" 1 [spell (gain 5)]] }, {}]
      [[.cast "Storm", .yes]] fun r => [("took the lands", r.handSize 0 == 2), ("cast", r.life 0 == 26)],
    k "cycling a card counts once as cycling or discarding" [{ field := watch (Trigger.cyclesOrDiscards .you) :: wastes 1, hand := [sorcery "Cyc" 5 [Ability.cycling [.generic 1]]] }, {}]
      [[.use "Cyc"]] fun r => [("once", r.life 0 == 21)],
    k "the creatures this devoured" [{ field := [bear, bear "Elf"] ++ wastes 1, hand := [cr "Wolf" 1 1 1 [static (.replacement (.devour .creature 1)), etb (gain (.count (.ref .devoured)))]] }, {}]
      [[.cast "Wolf", .pick ["Bear", "Elf"]]] fun r => [("two", r.life 0 == 22), ("3/3", r.pt "Wolf" == some (3, 3))] ]

def deedTests : List Test := keywordDeeds ++ otherDeeds ++ onceTests

end MTG.Test
