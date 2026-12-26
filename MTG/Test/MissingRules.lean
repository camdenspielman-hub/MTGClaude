import MTG.Test.Made

/-!
# Rules that few cards need

Costs, counters, library positions, dice, coins, mana and turn structure: rules that only a handful of
cards ask about, tried out with made-up cards.
-/

namespace MTG.Test
open MTG MTG.Cards MTG.Test.Made
open Filter

private def art (name : String) (as : List Ability) : Card := card name [.generic 1] { types := [.artifact] } as
private def ench (name : String) (as : List Ability) : Card :=
  card name [.generic 1] { types := [.enchantment] } as
private def charge : CounterKind := .named "charge"
private def gain (n : Amount := 1) : Effect := .gainLife .you n
private def walker (as : List Ability) : Card :=
  planeswalker "Walker" [.generic 3] { types := [.planeswalker], subtypes := [.planeswalker .jace] } 3 as
/-- A scenario whose starting position is adjusted first. -/
private def ka (name : String) (sides : List Side) (adjust : Game → Game) (script : List (List Say))
    (checks : Result → List (String × Bool)) (unfinished := false) : Test :=
  { name, start := fun _ => adjust (position sides), script, checks, unfinished }
private def withN (n : String) (k : CounterKind) (count : Nat) (g : Game) : Game :=
  match g.battlefield.find? fun o => (g.obj o).card.name == n with
  | some o => g.modifyObj o fun ob => { ob with counters := [(k, count)] }
  | none => g
private def poolOf (r : Result) (p : PlayerId := 0) : List ManaType := ((r.game.player p).mana).map (·.type)
private def yardNames (r : Result) (p : PlayerId := 0) : List String :=
  (r.game.player p).graveyard.map fun o => (r.game.obj o).card.name
private def topNames (r : Result) (n : Nat) (p : PlayerId := 0) : List String :=
  ((r.game.player p).library.take n).map fun o => (r.game.obj o).card.name

/-! ## Costs, libraries, counters, shuffling -/

private def costTests : List Test :=
  let cheap (m : ManaCost) : Card := art "Discount" [static (.spellCost .you .any (.lessMana m))]
  let two : Card := card "Two" [.colored .green, .colored .green] { types := [.sorcery] } [spell (gain 5)]
  let toThird : Card := sorcery "Third" 1 [spell (.toLibrary T (.nth 3)) [tgt .creature]]
  let bare : Card := cr "Bare" 1 1 1 [selfHas [.quality .cantHaveCounters], entersWith 2]
  let one : Card := cr "Slim" 1 1 1 [selfHas [.quality (.maxCounters .p1p1 1)]]
  let grows (n : Nat) : Card := instant "Grows" 1 [spell (.putCounters T .p1p1 (n : Nat)) [tgt .creature]]
  let watcher (e : Trigger) (f : Effect := gain) : Card := ench "Watcher" [whenever e f]
  let colossus (n : String) (pos : LibraryPos) : Card :=
    cr n 1 2 2 [static (.replacement (.goesElsewhere .self none .graveyard .library pos))]
  let wrath : Card := sorcery "Wrath" 1 [spell (.destroy (field .creature))]
  let recycle : Card := sorcery "Recycle" 1 [spell (.toLibrary (.all .graveyard .owned) .shuffled)]
  [ k "a cost reduced by {G}: a green symbol" [{ field := cheap [.colored .green] :: wastes 1, hand := [two] }, {}]
      [[.cast "Two"]] fun r => [("cast", r.life 0 == 25)],
    k "a cost reduced by {G}: a generic symbol" [{ field := cheap [.colored .green] :: wastes 1, hand := [sorcery "Gen" 2 [spell (gain 5)]] }, {}]
      [[.cast "Gen"]] fun r => [("cast", r.life 0 == 25)],
    k "a cost reduced by {W}: nothing to reduce" [{ field := cheap [.colored .white] :: wastes 1, hand := [two] }, {}]
      [[.cast "Two"]] fun r => [("too expensive", r.life 0 == 20)],
    k "a cost reduced by {G/P}: a green symbol" [{ field := cheap [.phyrexian .green] :: wastes 1, hand := [two] }, {}]
      [[.cast "Two"]] fun r => [("cast", r.life 0 == 25)],
    k "third from the top" [{ field := wastes 1, hand := [toThird] }, { field := [bear] }]
      [[.cast "Third", .pick ["Bear"]]] fun r => [("position", (topNames r 4 1).idxOf? "Bear" == some 2)],
    k "third from the top of a library with one card" [{ field := wastes 2, hand := [toThird], library := [] }, { field := [bear] }]
      [[.cast "Third", .pick ["Bear"]]] fun r => [("position", (topNames r 3 1).getLast? == some "Bear")],
    k "counters can't be put on it as it enters" [{ field := wastes 3, hand := [bare, grows 2] }, {}]
      [[.cast "Bare", .resolve, .cast "Grows", .pick ["Bare"]]] fun r => [("1/1", r.pt "Bare" == some (1, 1)), ("no counters", r.counters "Bare" .p1p1 == 0)],
    k "can't have more than one counter" [{ field := one :: wastes 1, hand := [grows 3] }, {}]
      [[.cast "Grows", .pick ["Slim"]]] fun r => [("one left", r.counters "Slim" .p1p1 == 1)],
    k "when the third counter is put on it" [{ field := [cr "Slim" 1 1 1, watcher (.nthCounter .p1p1 3 .creature)] ++ wastes 3, hand := [grows 2, grows 2, grows 2] }, {}]
      [[.cast "Grows", .pick ["Slim"], .resolve, .cast "Grows", .pick ["Slim"], .resolve, .cast "Grows", .pick ["Slim"]]]
      fun r => [("once", r.life 0 == 21), ("six", r.counters "Slim" .p1p1 == 6)],
    k "a player shuffles" [{ field := watcher (.does .you .shuffle) :: wastes 1, hand := [sorcery "Mix" 1 [spell (.shuffle .you)]] }, {}]
      [[.cast "Mix"]] fun r => [("triggered", r.life 0 == 21)],
    k "shuffling nothing into a library" [{ field := watcher (.does .you .shuffle) :: wastes 1, hand := [recycle] }, {}]
      [[.cast "Recycle"]] fun r => [("shuffled anyway", r.life 0 == 21)],
    k "several cards shuffled in at once: one shuffle" [{ field := watcher (.does .you .shuffle) :: wastes 1, hand := [recycle], graveyard := [bear, bear] }, {}]
      [[.cast "Recycle"]] fun r => [("once", r.life 0 == 21), ("gone", r.count .graveyard "Bear" == 0)],
    k "two replacement effects shuffle at once: two shuffles" [{ field := [watcher (.does .you .shuffle), colossus "A" .shuffled, colossus "B" .shuffled] ++ wastes 1, hand := [wrath] }, {}]
      [[.cast "Wrath"]] fun r => [("twice", r.life 0 == 22)],
    k "on top although the library is shuffled at the same time" [{ field := [colossus "Mix" .shuffled, colossus "Top" .top] ++ wastes 1, hand := [wrath] }, {}]
      [[.cast "Wrath"]] fun r => [("on top", topNames r 1 == ["Top"]), ("in library", r.count .library "Mix" == 1)],
    k "the owner arranges cards that go to the graveyard together" [{ field := [bear "A", bear "B", bear "C"] ++ wastes 1, hand := [wrath] }, {}]
      [[.cast "Wrath", .pick ["C", "A", "B"]]] fun r => [("order", (yardNames r).drop 1 == ["C", "A", "B"] || (yardNames r).filter (· != "Wrath") == ["C", "A", "B"])],
    k "searching counts as doing it, even without finding anything" [{ field := wastes 1, hand := [sorcery "Seek" 1 [spell (.mayDo .you (.search .you .artifact 1 .hand) (gain 3) .skip)]] }, {}]
      [[.cast "Seek", .yes]] fun r => [("did", r.life 0 == 23)],
    k "an alternative is chosen before targets" [{ field := bear :: wastes 2, hand := [card "Choice" [.generic 1] { types := [.instant] } [static (.additionalCost [.either (.sacrifice 1 .creature) (.life 2)]) , spell (damageAny 2) [anyTarget]]] }, {}]
      [[.cast "Choice", .pick ["mode 0"], .pick ["Bear"]]] fun r => [("the target was sacrificed", r.life 0 == 20 && r.count .graveyard "Bear" == 1)] ]

/-! ## Dice and coins -/

private def diceTests : List Test :=
  let roller (es : List Ability) : Card := art "Table" es
  let d20 : Card := sorcery "D20" 1 [spell (.rollDie 20 (gain .thatMuch))]
  let q (x : PlayerQuality) : Ability := static (.player .you x)
  let store : List Ability := [etb (.rollDice 3 6 0 (.storeRolls .self)),
    act (g 1) (.rerollStored .self), selfHas [.setPT (some (.storedRolls .self false)) (some (.add (.storedRolls .self true) 1))]]
  [ k "rolling a die" [{ field := wastes 1, hand := [d20] }, {}] [[.cast "D20", .roll 17]] fun r => [("17", r.life 0 == 37)],
    k "a die roll with a modifier" [{ field := roller [q (.dieModifier 2 none)] :: wastes 1, hand := [d20] }, {}] [[.cast "D20", .roll 17]] fun r => [("19", r.life 0 == 39)],
    k "an optional modifier with a cost" [{ field := roller [q (.dieModifier 5 (some (.mana [.generic 1] :: [])))] :: wastes 2, hand := [d20] }, {}] [[.cast "D20", .roll 3, .yes]] fun r => [("8", r.life 0 == 28)],
    k "rerolls come before modifiers" [{ field := roller [q (.dieModifier 2 none), q (.mayReroll [])] :: wastes 1, hand := [d20] }, {}] [[.cast "D20", .roll 3, .yes, .roll 10]] fun r => [("12", r.life 0 == 32)],
    k "ignoring the lowest roll" [{ field := roller [whenever (.does .you .rollDie) (.draw .you 1)] :: wastes 1, hand := [sorcery "Two dice" 1 [spell (.rollDice 2 20 1 (gain .thatMuch))]] }, {}]
      [[.cast "Two dice", .roll 4, .roll 15]] fun r => [("15", r.life 0 == 35), ("one roll", r.handSize 0 == 1)],
    k "rolling doubles" [{ field := wastes 1, hand := [sorcery "Pair" 1 [spell (.rollDice 2 8 0 (.ite .rolledDoubles (gain 10) (gain 1)))]] }, {}]
      [[.cast "Pair", .roll 5, .roll 5]] fun r => [("doubles", r.life 0 == 30)],
    k "no doubles" [{ field := wastes 1, hand := [sorcery "Pair" 1 [spell (.rollDice 2 8 0 (.ite .rolledDoubles (gain 10) (gain 1)))]] }, {}]
      [[.cast "Pair", .roll 5, .roll 6]] fun r => [("different", r.life 0 == 21)],
    k "roll again" [{ field := wastes 1, hand := [sorcery "Chart" 1 [spell (.rollDie 6 (gain .thatMuch >> .whenC (.cmp .thatMuch .ge 6) .rollAgain))]] }, {}]
      [[.cast "Chart", .roll 6, .roll 6, .roll 2]] fun r => [("6 + 6 + 2", r.life 0 == 34)],
    k "stored results" [{ field := wastes 2, hand := [cr "Centaur" 1 0 0 store] }, {}]
      [[.cast "Centaur", .roll 3, .roll 5, .roll 3]] fun r => [("sum and matches", r.pt "Centaur" == some (11, 3))],
    k "rerolling stored results" [{ field := wastes 2, hand := [cr "Centaur" 1 0 0 store] }, {}]
      [[.cast "Centaur", .roll 3, .roll 5, .roll 3, .resolve, .use "Centaur", .pick ["mode 1"], .roll 3]] fun r => [("three threes", r.pt "Centaur" == some (9, 4))],
    k "a coin flip that can't be lost" [{ field := roller [q .winsFlips, whenever (.does .you .winFlip) (.draw .you 1)] :: wastes 1, hand := [sorcery "Flip" 1 [spell (.flipCoin (gain 3) (.loseLife .you 3))]] }, {}]
      [[.cast "Flip", .roll 1]] fun r => [("won", r.life 0 == 23), ("triggered", r.handSize 0 == 1)] ]

/-! ## Mana -/

private def manaTests : List Test :=
  let ritual (ms : ManaCost) : Card := card "Ritual" [.generic 0] { types := [.instant] } [spell (.addMana (.symbols ms))]
  let free (n : String) (e : Effect) (ts : List TargetSpec := []) : Card := card n [.generic 0] { types := [.instant] } [spell e ts]
  [ k "a land that is tapped for mana makes three times as much" [{ field := art "Tripler" [static (.replacement (.mana .you .land (.times 3)))] :: wastes 1, hand := [sorcery "Gen" 3 [spell (gain 5)]] }, {}]
      [[.cast "Gen"]] fun r => [("three mana", r.life 0 == 25)],
    k "mana that isn't from tapping isn't multiplied" [{ field := [art "Tripler" [static (.replacement (.mana .you .any (.times 3)))]], hand := [ritual [.colored .green]] }, {}]
      [[.cast "Ritual"]] fun r => [("one mana", poolOf r == [.color .green])],
    k "adding hybrid, Phyrexian and generic mana" [{ hand := [ritual [.hybrid .red .green, .monoHybrid 2 .blue, .phyrexian .black, .generic 2]] }, {}]
      [[.cast "Ritual", .pick ["green"], .pick ["generic"]]] fun r => [("mana", poolOf r == [.color .green, .colorless, .colorless, .color .black, .colorless, .colorless])],
    k "doubling mana" [{ hand := [ritual [.colored .red, .colored .red, .colored .green], free "Double" (.doubleMana (some (.color .red)))] }, {}]
      [[.cast "Ritual", .resolve, .cast "Double"]] fun r => [("four red, one green", (poolOf r).count (.color .red) == 4 && (poolOf r).length == 5)],
    k "draining mana" [{ hand := [free "Drain" (.drainMana .opponents)] }, { hand := [ritual [.colored .red, .colored .green]] }]
      [[.cast "Drain"], [.cast "Ritual"]] (fun r => [("moved", (poolOf r).length == 2 && (poolOf r 1).isEmpty)]) ]

/-! ## Turns, winning and losing -/

private def turnTests : List Test :=
  let calm : Ability := atYour .upkeep (gain 1)
  let moreUpkeep (you : Bool) : Card := sorcery "Dawn" 1 [spell (.extraSteps [.upkeep] you)]
  let rad (n : Nat) (g : Game) : Game := g.modifyPlayer 0 fun p => { p with counters := [(.rad, n)] }
  let vault : Card := art "Vault" [static (.maySkipTurn (.untap me >> gain 5)) (.isA .self .tapped), act [.tap] (.extraTurn .you)]
  let strict : Card := cr "Strict" 1 2 2 [whenever .becomesNight (gain 1), whenever .becomesDay (gain 10)]
  let night (b : Bool) : Card := sorcery (if b then "Dusk" else "Dawn") 1 [spell (.setDay b)]
  [ k "you get an additional upkeep step" [{ field := ench "Calm" [calm] :: wastes 1, hand := [moreUpkeep true] }, {}]
      [[.cast "Dawn", .wait .beginCombat]] fun r => [("extra upkeep", r.life 0 == 21)],
    k "you get an additional step only on your turn" [{}, { field := ench "Calm" [whenever (.begins .upkeep .each) (gain 1)] :: wastes 1, hand := [instant "Dawn" 1 [spell (.extraSteps [.upkeep] true)]] }]
      [[.wait .beginCombat], [.cast "Dawn"]] fun r => [("nothing", r.life 1 == 20)],
    ka "rad counters" [{ library := [forest, forest, bear, forest, bear, forest] }, {}] (rad 3)
      [[.wait .upkeep, .wait .main1 true, .wait .beginCombat]] fun r => [("lost life", r.life 0 == 19), ("two left", getCount (r.game.player 0).counters .rad == 2)],
    ka "life lost from radiation is gained instead" [{ field := [ench "Glow" [static (.player .you .radiationHeals)]], library := [forest, forest, bear, forest, bear, forest] }, {}] (rad 3)
      [[.wait .upkeep, .wait .main1 true, .wait .beginCombat]] fun r => [("gained life", r.life 0 == 21), ("two left", getCount (r.game.player 0).counters .rad == 2)],
    k "winning and losing at once" [{ field := wastes 1, hand := [sorcery "All in" 1 [spell (.winAndLose .you .each)]] }, {}]
      [[.cast "All in"]] fun r => [("nobody wins", r.game.outcome == some .draw)],
    k "skipping a turn, with something happening first in the next one" [{ field := [vault] }, {}]
      [[.use "Vault", .resolve, .yes, .wait .main1 true]] fun r => [("untapped and gained life", !r.tapped "Vault" && r.life 0 == 25)],
    k "day becomes night" [{ field := strict :: wastes 3, hand := [night true, night false] }, {}]
      [[.cast "Dawn", .resolve, .cast "Dusk"]] fun r => [("only the change triggers", r.life 0 == 21)],
    k "night becomes day" [{ field := strict :: wastes 3, hand := [night true, night false] }, {}]
      [[.cast "Dusk", .resolve, .cast "Dawn"]] fun r => [("only the change triggers", r.life 0 == 30)],
    ka "loyalty costs are combined" [{ field := [walker [loyalty 1 (gain 1), loyalty (-3) (gain 3)], art "Drain" [static (.loyaltyCost .planeswalker 2)]] }, {}] (withN "Walker" .loyalty 4)
      [[.use "Walker"]] fun r => [("−1", r.counters "Walker" .loyalty == 3), ("resolved", r.life 0 == 21)],
    ka "a combined loyalty cost that is too high" [{ field := [walker [loyalty (-3) (gain 3)], art "Drain" [static (.loyaltyCost .planeswalker 2)]] }, {}] (withN "Walker" .loyalty 4)
      [[.use "Walker"]] (unfinished := true) fun r => [("nothing", r.life 0 == 20)],
    k "cast this if able" [{ field := wastes 1, hand := [sorcery "Force" 1 [spell (.consider (.all .hand .owned) >> .mustCast .it)], card "Pain" [.generic 9] { types := [.sorcery] } [spell (.loseLife .you 4)]] }, {}]
      [[.cast "Force"]] fun r => [("had to", r.life 0 == 16)],
    k "a hidden additional cost needn't be paid" [{ field := wastes 1, hand := [sorcery "Force" 1 [spell (.consider (.all .hand (.owned &&& .sorcery)) >> .mustCast .it)], bear, card "Pain" [.generic 9] { types := [.sorcery] } [static (.additionalCost [.discard 1 .creature]), spell (.loseLife .you 4)]] }, {}]
      [[.cast "Force", .no]] fun r => [("declined", r.life 0 == 20)] ]

def missingRuleTests : List Test := costTests ++ diceTests ++ manaTests ++ turnTests

end MTG.Test
