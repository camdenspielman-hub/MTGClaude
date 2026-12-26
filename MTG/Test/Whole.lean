import MTG.Test.Made
import MTG.Cards.Special

/-!
# The game as a whole

Loops, restarting, subgames, two commanders, interchangeable names, and cards that have rules of their own.
-/

namespace MTG.Test
open MTG MTG.Cards MTG.Test.Made
open Filter

private def ench (name : String) (as : List Ability) : Card :=
  card name [.generic 1] { types := [.enchantment] } as
private def gain (n : Amount := 1) : Effect := .gainLife .you n
private def legend (name : String) (as : List Ability := []) (p t : Int := 2) (ts : List CreatureType := [.human]) : Card :=
  creature name [.generic 1] { types := [.creature], supertypes := [.legendary], subtypes := ts.map .creature } p t as
private def angel : Card := cr "Angel" 5 4 4 [kw .flying]
private def drawn (r : Result) : Bool := r.game.outcome == some .draw
private def chosenBy (r : Result) (z : ZoneKind) (n : String) (f : Filter) : Bool :=
  (r.named z n).any fun o => r.game.env.sat f o

private def loops : List Test :=
  let restless (more : Effect) : Card := cr "Restless" 1 1 1 [
    whenever (.taps .self) (.untap (.ref .self) >> more), whenever (.untaps .self) (.tap (.ref .self))]
  let push : Card := instant "Push" 1 [spell (.tap T) [tgt .creature]]
  let rat : Face := Token.creature "Rat" [] [.rat] 1 1
  let calm : Effect := .mayDo .you (.sacrificeThose (.ref .self)) .skip .skip
  [ k "a loop of mandatory actions is a draw" [{ field := restless .skip :: wastes 1, hand := [push] }, {}] [[.cast "Push", .pick ["Restless"]]] fun r => [("draw", drawn r)],
    k "… even if someone could act" [{ field := restless .skip :: wastes 1, hand := [push] }, { field := wastes 1, hand := [bolt] }] [[.cast "Push", .pick ["Restless"]]] fun r => [("draw", drawn r)],
    k "a loop in which life grows" [{ field := restless gain :: wastes 1, hand := [push] }, {}] [[.cast "Push", .pick ["Restless"]]] fun r => [("draw", drawn r)],
    k "… until somebody wins" [{ field := restless gain :: ench "Goal" [.triggered { event := .state (.cmp (.life .you) .ge 70), body := Body.of (.winGame .you) }] :: wastes 1, hand := [push] }, {}] [[.cast "Push", .pick ["Restless"]]] fun r => [("won at 70 life", r.won 0)],
    k "a loop in which somebody loses life" [{ field := restless (.loseLife .opponents 1) :: wastes 1, hand := [push] }, {}] [[.cast "Push", .pick ["Restless"]]] fun r => [("they lose", r.won 0)],
    k "… but can't lose the game" [{ field := restless (.loseLife .opponents 1) :: wastes 1, hand := [push] }, { field := [ench "Platinum" [static (.player .you .cantLose)]] }] [[.cast "Push", .pick ["Restless"]]] fun r => [("draw", drawn r)],
    k "a loop that makes tokens" [{ field := restless (.create .you 1 rat) :: wastes 1, hand := [push] }, {}] [[.cast "Push", .pick ["Restless"]]] fun r => [("draw", drawn r)],
    k "a loop that doubles tokens" [{ field := [restless (.create .you (countField (.named "Rat")) rat), cr "Rat" 1 1 1] ++ wastes 1, hand := [push] }, {}] [[.cast "Push", .pick ["Restless"]]] fun r => [("draw", drawn r)],
    k "a loop in which the stack grows" [{ field := [cr "Echo" 1 1 1 [whenever (.gainsLife .you) (gain >> gain)], ench "Start" [act [] gain]] }, {}] [[.use "Start"]] fun r => [("draw", drawn r)],
    k "a loop that mills a library to its end" [{ field := restless (.mill .you 1) :: wastes 1, hand := [push] }, {}] [[.cast "Push", .pick ["Restless"]]] fun r => [("a draw once it's empty", drawn r && (r.game.player 0).library.isEmpty)],
    k "a loop of two equal triggers, in either order" [{ field := [restless .skip, ench "Clock" [whenever (.taps .creature) gain, whenever (.taps .creature) gain]] ++ wastes 1, hand := [push] }, {}] [[.cast "Push", .pick ["Restless"]]] fun r => [("draw", drawn r)],
    { name := "a loop that no test recognizes", start := fun _ => position [{ field := restless (.ite (.cmp (.life .you) .ge 25) (.setLife .you 20) gain) :: wastes 1, hand := [push] }, {}] { patience := 300 }
      script := [[.cast "Push", .pick ["Restless"]]], checks := fun r => [("a draw", drawn r)] },
    k "a loop of state-based actions" [{ field := [cr "Ghost" 1 1 1 [static (.replacement (.goesElsewhere .self (some .battlefield) .graveyard .battlefield .top))], ench "Plague" [static (.modify creature [.modPT (-5) (-5)])]] }, {}] [[]] fun r => [("draw", drawn r)],
    k "a loop with a choice in it isn't a draw" [{ field := restless calm :: wastes 1, hand := [push] }, {}] [[.cast "Push", .pick ["Restless"]] ++ List.replicate 40 .no ++ [.yes]] fun r => [("it ended", !drawn r && r.count .graveyard "Restless" == 1)],
    k "many abilities in a row aren't a loop" [{ field := (List.replicate 30 (cr "Priest" 1 1 1 [whenever (.casts .you .any) gain])) ++ wastes 1, hand := [push] }, {}] [[.cast "Push", .pick ["Priest"]]] fun r => [("30 life", !drawn r && r.life 0 == 50)] ]

/-- Two players who keep undoing what the other did (733.3). -/
private def fragmented : List Test :=
  let lever (name : String) (e : Effect) : Card := ench name [act [] e [tgt .creature]]
  let round : List Say := [.use "Down", .resolve, .special "pass", .resolve]
  [ k "the active player has to break a loop of two players' actions" [{ field := [bear, lever "Down" (.tap T)] }, { field := [lever "Up" (.untap T)] }]
      [(List.replicate 20 round).flatten, (List.replicate 20 [Say.resolve, .use "Up"]).flatten] fun r =>
        [("the game went on to the next step", r.game.turn > 5 || r.game.step != .main1)],
    k "… but not at once" [{ field := [bear, lever "Down" (.tap T)] }, { field := [lever "Up" (.untap T)] }]
      [(List.replicate 4 round).flatten.dropLast, (List.replicate 4 [Say.resolve, .use "Up"]).flatten] fun r => [("four times is fine", r.game.turn == 5 && r.game.step == .main1)],
    k "one player may do the same thing again and again" [{ field := [bear, lever "Down" (.tap T)] }, {}] [(List.replicate 20 [Say.use "Down", .resolve]).flatten] fun r => [("20 times", r.game.turn == 5)],
    k "two players who change something each time aren't in a loop" [{ field := [bear, lever "Down" (.tap T >> .loseLife .you 1)] }, { field := [lever "Up" (.untap T)] }]
      [(List.replicate 15 round).flatten.dropLast, (List.replicate 15 [Say.resolve, .use "Up"]).flatten] fun r => [("15 times in one step", r.life 0 == 5 && r.game.turn == 5 && r.game.step == .main1)] ]

private def restarts : List Test :=
  let phoenix : Card := cr "Phoenix" 1 1 1 [act [] (.exile T) [tgt .any],
    act [] (.restartGame (.only (.ref .linked) .permanentCard) (.putOnto (.ref .it) { underYou := true }))]
  let start := [{ field := phoenix :: wastes 3, hand := [bolt], life := 3 }, { field := [cr "Angel" 5 4 4 [kw .flying, etb gain]], graveyard := [bear], life := 7 }]
  let again : List Say := [.use "Phoenix" 0, .pick ["Angel"], .resolve, .use "Phoenix" 1, .resolve]
  [ { name := "restarting the game", start := fun _ => { position start with active := 1 }, script := [[.wait .main1 true] ++ again ++ [.wait .main1 true], []]
      checks := fun r => [("turn 1 of the player who restarted it", r.game.turn == 1 && r.game.active == 0), ("the Angel is theirs", r.count .battlefield "Angel" (some 0) == 1), ("its ability triggered", r.life 0 == 21 && r.life 1 == 20)
                          , ("seven cards each", r.handSize 0 == 7 && r.handSize 1 == 7), ("everything else is in the decks", (r.game.player 0).library.length + 7 == 25 && (r.game.player 1).library.length + 7 == 21)] },
    k "what is left out can attack on the first turn" start [again ++ [.wait .main1 true, .attack ["Angel"], .wait .main2]] fun r => [("16 life", r.life 1 == 16)],
    k "an old copy of a card can be drawn again" [{ field := phoenix :: wastes 3, library := List.replicate 4 forest }, { field := [angel] }] [again ++ [.wait .upkeep]] fun r => [("nobody won", r.game.outcome.isNone && !(r.game.player 0).lost)],
    k "too small a deck" [{ field := phoenix :: wastes 3 }, { field := [angel] }] [[.use "Phoenix" 1, .resolve, .wait .main2]] fun r => [("still 24 and 21 cards", (r.game.player 0).library.length + (r.game.player 0).hand.length == 24)],
    { name := "Karn Liberated", start := fun _ =>
        let g := position [{ field := [karnLiberated] }, { field := [angel], hand := [bolt] }]
        { g with objs := g.objs.map fun ob => if ob.card.front.name == "Karn Liberated" then { ob with counters := [(.loyalty, 20)] } else ob }
      script := [[.use "Karn Liberated" 1, .pick ["Angel"], .resolve, .wait .upkeep, .wait .main1 true, .use "Karn Liberated" 2, .resolve, .wait .main1 true], []]
      checks := fun r => [("a new game", r.game.turn == 1), ("with an Angel", r.count .battlefield "Angel" (some 0) == 1 && r.count .battlefield "Karn Liberated" == 0)] },
    k "Karn exiles a card from a hand" [{ field := [karnLiberated] }, { hand := [bolt, bear] }] [] fun _ => [] ]

private def subgames : List Test :=
  let plan : List Card := [plains, plains]
  let me' : Side := { field := plan ++ wastes 1, hand := [shahrazad] }
  let quit : List Say := [.wait .upkeep, .special "concede"]
  let wishing : Card := sorcery "Wishing" 0 [spell (.wish .you .creature 1 .hand)]
  let oath : Card := ench "Oath" [whenever (.leaves (.named "Bear")) (gain 5)]
  let recall : Card := sorcery "Recall" 0 [spell (.playSubgame (gain 1))]
  let whole (r : Result) (p : PlayerId) := (r.game.player p).library.length
  [ k "a subgame" [me', { life := 11 }] [[.cast "Shahrazad"], quit] fun r => [("the loser loses half", r.life 0 == 20 && r.life 1 == 5), ("the main game goes on", r.game.turn == 5 && r.game.outcome.isNone), ("the libraries are back", whole r 0 == 20 && whole r 1 == 20), ("the hands didn't change", r.handSize 0 == 0), ("the spell is in the graveyard", r.count .graveyard "Shahrazad" == 1)],
    k "both lose a subgame" [{ me' with library := [bear] }, { life := 11 }] [[.cast "Shahrazad", .wait .upkeep], []] fun r => [("it's a new game", r.game.turn == 1 && r.life 1 == 20), ("with the cards from the library", (r.game.player 0).hand.any fun o => (r.game.obj o).card.name == "Bear")],
    k "a drawn subgame" [{ me' with library := [cr "Restless" 0 1 1 [etb (.tap (.ref .self)), whenever (.taps .self) (.untap (.ref .self)), whenever (.untaps .self) (.tap (.ref .self))]] }, { life := 11 }]
      [[.cast "Shahrazad", .wait .main1 true, .cast "Restless"], []] fun r => [("nobody won it", r.life 0 == 10 && r.life 1 == 5), ("the main game goes on", r.game.outcome.isNone)],
    k "bringing a card from the main game" [{ field := [plains, plains, bear, oath], hand := [shahrazad], library := [wishing] }, { life := 11 }]
      [[.cast "Shahrazad", .wait .main1 true, .cast "Wishing", .pick ["Bear"]], [.wait .main2, .special "concede"]]
      fun r => [("it left the main game", r.count .battlefield "Bear" == 0 && r.life 0 == 25), ("it's in the library now", r.count .library "Bear" == 1 && whole r 0 == 21)],
    k "a subgame in a subgame" [{ me' with library := [recall] }, { life := 11 }]
      [[.cast "Shahrazad", .wait .main1 true, .cast "Recall"], [.wait .main1 true, .special "concede", .wait .main2, .special "concede"]]
      fun r => [("back in the main game", r.game.turn == 5 && r.life 0 == 20 && r.life 1 == 5), ("all cards are back", whole r 0 == 20 && whole r 1 == 20)],
    { name := "a commander in a subgame"
      start := fun _ =>
        let g := position [me', { life := 11 }] { commander := true }
        (g.newObj fun id => { id, owner := 0, controller := 0, zone := .command, card := legend "Duke", isCommander := true, timestamp := 1 }).1
      script := [[.cast "Shahrazad"], quit]
      checks := fun r => [("back in the command zone", r.count .command "Duke" == 1), ("40 life there, not here", r.life 1 == 5)] } ]

private def partners : List Test :=
  let p (x : Partner) : List Ability := [static (.partner x)]
  let plain := legend "Ann" (p .partner); let other' := legend "Ben" (p .partner)
  let pia := legend "Pia" (Ability.partnerWith "Kai"); let kai := legend "Kai" (Ability.partnerWith "Pia")
  let friend := legend "Fay" (p (.group "Friends forever")); let friend' := legend "Flo" (p (.group "Friends forever") ++ p .partner)
  let son := legend "Sam" (p (.group "Father & son"))
  let seeker := legend "Sue" (p .chooseABackground)
  let past : Card := card "Noble Past" [.generic 1] { types := [.enchantment], supertypes := [.legendary], subtypes := [.enchantment .background] } []
  let helper := legend "Hal" (p .doctorsCompanion)
  let doctor := legend "The Doctor" [] 2 2 [.timeLord, .doctor]; let odd := legend "Odd Doctor" [] 2 2 [.timeLord, .doctor, .human]
  let duo (f : Game → Game) (a b : Card) (sides : List Side) : Game := f <|
    let g := position sides { commander := true }
    [a, b].foldl (init := g) fun g c => (g.newObj fun id => { id, owner := 0, controller := 0, zone := .command, card := c, isCommander := true, timestamp := id }).1
  let deck (c : Card) : List Card × List Card := (List.replicate 99 forest, [c])
  let red : Card := { plain with front := { plain.front with manaCost := some [.colored .red] } }
  let blue : Card := { other' with front := { other'.front with manaCost := some [.colored .blue] } }
  let tower : Card := land "Tower" { types := [.land] } [act [.tap] (.addMana .commanderIdentity)]
  [ k "which commanders go together" [{}, {}] [] fun _ => [
      ("partner", plain.canPartner other' && !plain.canPartner bear), ("partner with", pia.canPartner kai && !pia.canPartner plain && !kai.canPartner friend),
      ("partner—", friend.canPartner friend' && friend'.canPartner plain && !friend.canPartner plain && !friend.canPartner son),
      ("a Background", seeker.canPartner past && past.canPartner seeker && !past.canPartner plain), ("no Background alone", !canLead [past] && canLead [seeker] && canLead [plain]),
      ("a Doctor", helper.canPartner doctor && !helper.canPartner odd && !helper.canPartner plain), ("no more than two", !canLead [plain, other', friend'] && canLead [plain, other'])],
    { name := "each commander has its own tax", start := fun _ => duo id plain other' [{ field := wastes 4 }, {}]
      script := [[.cast "Ann", .resolve, .cast "Ben"]], checks := fun r => [("two mana in all", (r.game.battlefield.filter fun o => (r.game.obj o).tapped).length == 2)] },
    { name := "the colors of both commanders", start := fun _ => duo id red blue [{ field := [tower, tower], hand := [card "Sap" [.colored .blue, .colored .red] { types := [.sorcery] } [spell (gain 5)]] }, {}]
      script := [[.cast "Sap"]], checks := fun r => [("both", r.life 0 == 25)] },
    { name := "your commander, when there are two", start := fun _ => duo id plain other' [{ field := wastes 1, hand := [sorcery "Call" 1 [spell (Ability.withYourCommander (.putOnto (.ref .it) {}))]] }, {}]
      script := [[.cast "Call", .pick ["Ben"]]], checks := fun r => [("only Ben", r.count .battlefield "Ben" == 1 && r.count .battlefield "Ann" == 0)] },
    { name := "both commanders start in the command zone", start := fun _ => Game.start [(List.replicate 98 forest, [plain, other']), deck bear] { commander := true }
      script := [[.wait .main1]], checks := fun r => [("two of them", (r.game.command.filter fun o => (r.game.obj o).owner == 0).length == 2), ("a hundred cards", (r.game.objs.toList.filter fun ob => ob.owner == 0 && ob.live && ob.kind == .card).length == 100)] },
    k "partner with finds the partner" [{ field := wastes 1, hand := [pia], library := [bear, kai] }, {}] [[.cast "Pia", .pick ["player 0"], .yes, .pick ["Kai"]]] fun r => [("found", r.count .hand "Kai" == 1)],
    k "which partner ability an effect means" [{ field := [plain, pia, friend, seeker, helper] }, {}] [] fun r => [
      ("any partner", chosenBy r .battlefield "Ann" (.hasPartner none) && chosenBy r .battlefield "Pia" (.hasPartner none) && chosenBy r .battlefield "Fay" (.hasPartner none)),
      ("other variants aren't meant", !chosenBy r .battlefield "Sue" (.hasPartner none) && !chosenBy r .battlefield "Hal" (.hasPartner none)),
      ("only that one", chosenBy r .battlefield "Fay" (.hasPartner (some (.group "Friends forever"))) && !chosenBy r .battlefield "Ann" (.hasPartner (some (.group "Friends forever"))))] ]

private def interchangeable : List Test :=
  let named (n m : String) : Card := { front := { name := n, alsoNamed := [m], manaCost := some [.generic 1], power := some 2, toughness := some 2, line := { types := [.creature], supertypes := [.legendary] } } }
  let web := named "Spidey" "Weaver"; let weaver := named "Weaver" "Spidey"
  let ban : Card := ench "Ban" [static (.replacement (.asEnters .cardName)), static (.player .each (.cantCast .chosenName))]
  [ k "interchangeable names and the legend rule" [{ field := web :: wastes 1, hand := [weaver] }, {}] [[.cast "Weaver", .pick ["Weaver"]]] fun r => [("only one stays", r.count .battlefield "Weaver" == 1 && r.count .battlefield "Spidey" == 0)],
    k "… count as one name" [{ field := [web, bear] ++ wastes 1, hand := [sorcery "Count" 1 [spell (gain (.differentNames (field .creature)))]], graveyard := [weaver] }, { field := [weaver] }] [[.cast "Count"]] fun r => [("two names", r.life 0 == 22)],
    k "choosing one chooses both" [{ field := wastes 2, hand := [ban, weaver] }, { hand := [web] }] [[.cast "Ban", .pick ["Spidey"], .resolve, .cast "Weaver"]] (unfinished := true) fun r => [("can't be cast", r.count .battlefield "Weaver" == 0)] ]

private def singular : List Test :=
  let old (n : String) : Card := cr n 1 2 2
  [ k "City in a Bottle" [{ field := old "Kird Ape" :: bear :: wastes 2, hand := [cityInABottle, old "Aladdin"] }, { field := [old "Erhnam Djinn"] }] [[.cast "City in a Bottle", .resolve, .resolve, .cast "Aladdin"]] (unfinished := true)
      fun r => [("sacrificed", r.count .graveyard "Kird Ape" == 1 && r.count .graveyard "Erhnam Djinn" == 1), ("the rest stays", r.count .battlefield "Bear" == 1 && r.count .battlefield "City in a Bottle" == 1), ("no Aladdin", r.count .hand "Aladdin" == 1)],
    k "City in a Bottle and lands" [{ field := wastes 2, hand := [cityInABottle, land "Desert" { types := [.land] } []] }, {}] [[.cast "City in a Bottle", .resolve, .play "Desert"]] (unfinished := true) fun r => [("no Desert", r.count .hand "Desert" == 1)],
    k "Golgothian Sylex" [{ field := golgothianSylex :: old "Atog" :: bear :: wastes 1 }, {}] [[.use "Golgothian Sylex"]] fun r => [("Antiquities are gone", r.count .graveyard "Atog" == 1 && r.count .graveyard "Golgothian Sylex" == 1 && r.count .battlefield "Bear" == 1)],
    k "Apocalypse Chime" [{ field := apocalypseChime :: old "Sengir Bats" :: old "Ebony Rhino" :: wastes 2 }, {}] [[.use "Apocalypse Chime"]] fun r => [("Homelands are gone", r.count .graveyard "Ebony Rhino" == 1 && r.count .battlefield "Forest" == 2)],
    k "Cryptic Spires" [{ field := [crypticSpires .blue .red], hand := [card "Zap" [.colored .red] { types := [.instant] } [burn 2]] }, {}] [[.cast "Zap"]] fun r => [("red mana", r.life 1 == 18), ("its colors", (crypticSpires .blue .red).colorIdentity == [.blue, .red])] ]

private def entering : List Test :=
  let ghoul : Card := cr "Ghoul" 1 0 1 [static (.replacement (.entersExiling .creature)), static (.modifySelf [.modPT (.total .power (.ref .linked)) 0])]
  let raise : Card := sorcery "Raise" 1 [spell (.putOnto (.all .graveyard (.owned &&& .creature)) { underYou := true })]
  let digger : Card := cr "Digger" 1 1 1 [static (.replacement (.entersExilingTop 2))]
  let dive : Card := sorcery "Dive" 1 [spell (.putOnto ((.top .you 1)) {})]
  let hydra : Card := cr "Hydra" 1 1 1 [kw .devour 1]
  let flash : Card := instant "Ambush" 1 [spell (.putOnto (.only (.all .hand .owned) .creature) { attacking := true, tapped := true })]
  let banner : Card := ench "Banner" [static (.replacement (.entersAttacking (.creature &&& .yours) (some (.chosen)))), static (.replacement (.asEnters .opponent))]
  [ k "exiling cards as it enters" [{ field := wastes 1, hand := [ghoul], graveyard := [angel, bear] }, {}] [[.cast "Ghoul", .pick ["Angel", "Bear"]]] fun r => [("6/1", r.pt "Ghoul" == some (6, 1)), ("exiled", r.count .exile "Angel" == 1)],
    k "… but not what enters with it" [{ field := wastes 1, hand := [raise], graveyard := [ghoul, bear] }, {}] [[.cast "Raise"]] fun r => [("nothing was exiled", (r.named .exile "Bear").isEmpty), ("a Bear on the battlefield", r.count .battlefield "Bear" == 1 && r.count .exile "Bear" == 0)],
    k "two that devour" [{ field := bear :: wastes 1, hand := [raise], graveyard := [hydra, hydra] }, {}] [[.cast "Raise", .pick ["Bear"], .pick ["Bear"]]] (unfinished := true) fun r => [("only one of them ate", ((r.named .battlefield "Hydra").map fun o => (r.game.obj o).counter .p1p1).sum == 1)],
    k "exiling the top of the library" [{ field := wastes 1, hand := [dive], library := [digger, bear, angel, bolt] }, {}] [[.cast "Dive"]] fun r => [("the next two cards", r.count .exile "Bear" == 1 && r.count .exile "Angel" == 1 && r.count .library "Bolt" == 1), ("Digger entered", r.count .battlefield "Digger" == 1)],
    k "an effect says whom it attacks" [{ field := [bear] ++ wastes 2, hand := [banner, cr "Fox" 1 3 3, flash] }, {}, {}]
      [[.cast "Banner", .pick ["player 2"], .resolve, .attack ["Bear"], .wait .declareAttackers, .cast "Ambush", .pick ["player 1"], .wait .endCombat]]
      fun r => [("Bear attacked player 1", r.life 1 == 18), ("Fox attacked the chosen player", r.life 2 == 17)],
    k "nothing says whom it attacks" [{ field := bear :: wastes 1, hand := [cr "Fox" 1 3 3, flash] }, {}, {}]
      [[.attack ["Bear"], .wait .declareAttackers, .cast "Ambush", .pick ["player 2"], .wait .endCombat]] fun r => [("its controller chose", r.life 1 == 18 && r.life 2 == 17)],
    k "backup after losing abilities" [{ field := [bear, ench "Weight" [static (.modify (.named "Friend") [.loseKeyword .flying])]] ++ wastes 1, hand := [cr "Friend" 1 1 1 (Ability.backup 1 [.flying, .trample])] }, {}]
      [[.cast "Friend", .pick ["Bear"]]] fun r => [("only trample", r.pt "Bear" == some (3, 3) && r.has "Bear" .trample && !r.has "Bear" .flying)] ]

def wholeTests : List Test :=
  loops ++ fragmented ++ restarts ++ subgames ++ partners ++ interchangeable ++ singular ++ entering

end MTG.Test
