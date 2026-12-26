import MTG.Test.Made

/-!
# Copies, names and words

Text-changing effects, copy effects on permanents, exceptions to copying, cards asked for by name, color
identity, and effects that say an object can't have an ability.
-/

namespace MTG.Test
open MTG MTG.Cards MTG.Test.Made
open Filter

private def ench (name : String) (as : List Ability) : Card :=
  card name [.generic 1] { types := [.enchantment] } as
private def aura (name : String) (as : List Ability) : Card :=
  card name [.generic 1] { types := [.enchantment], subtypes := [.enchantment .aura] } (.enchant .creature :: as)
private def gain (n : Amount := 1) : Effect := .gainLife .you n
private def stage (name : String) (sides : List Side) (adjust : Game → Game) (script : List (List Say))
    (checks : Result → List (String × Bool)) (unfinished := false) : Test :=
  { name, start := fun _ => adjust (position sides), script, checks, unfinished }
private def chars (r : Result) (z : ZoneKind) (n : String) : Chars :=
  ((r.named z n).head?.map (r.game.env.chars ·)).getD {}

private def words : List Test :=
  let bend (ks : List WordKind) : Card := instant "Bend" 1 [spell (.changeText T ks) [{ filter := some .any }]]
  let bendSpell : Card := instant "Bend" 1 [spell (.changeText T [.color, .basicLand]) [tgtSpell]]
  let lord : Card := cr "Goblin Chief" 1 2 2 [teamGets (tribe .goblin &&& .yours &&& other) 1 1] [.goblin]
  let raid : Card := cr "Raider" 1 2 2 [.triggered { event := .begins .endStep .you, body := Body.of (make 1 (tok "Goblin" [.red] [.goblin] 1 1)) }]
  let knight : Card := cr "White Knight" 1 2 2 [.keyword { kind := .protection, quality := .color .black }]
  let blackKill : Card := card "Terror" [.generic 1, .colored .black] { types := [.instant] } [spell (.destroy T) [tgt (.creature &&& ~~~(.color .black))]]
  let imp : Card := MTG.Cards.creature "Imp" [.colored .black] { types := [.creature] } 2 2
  [ k "one basic land type for another" [{ field := forest :: wastes 1, hand := [bend [.color, .basicLand]] }, {}]
      [[.cast "Bend", .pick ["Forest"], .pick ["Forest"], .pick ["Island"]]] fun r => [("a Forest that is an Island", (r.named .battlefield "Forest").any fun o => (r.game.env.chars o).hasSubtype (.land .island))],
    k "a color word" [{ field := knight :: wastes 1, hand := [bend [.color, .basicLand]] }, { field := [imp, MTG.Cards.creature "Elf" [.colored .green] { types := [.creature] } 2 2] }]
      [[.cast "Bend", .pick ["White Knight"], .pick ["black"], .pick ["green"]]]
      fun r => let safe (n : String) := (r.named .battlefield "White Knight").any fun o => (r.named .battlefield n).any fun x => r.game.env.protectedFrom (.object o) x
        [("protection from green, not from black", safe "Elf" && !safe "Imp"), ("the name stays", r.count .battlefield "White Knight" == 1)],
    k "a word in a spell" [{ field := [cr "Host" 1 2 2] ++ wastes 1 ++ [swamp, swamp], hand := [blackKill, bendSpell] }, { field := [imp] }]
      [[.cast "Terror", .pick ["Host"], .cast "Bend", .pick ["Terror"], .pick ["black"], .pick ["white"]]] fun r => [("still destroyed", r.count .graveyard "Host" == 1)],
    k "a creature type, and the tokens named after it" [{ field := raid :: wastes 1, hand := [bend [.creature]] }, {}]
      [[.cast "Bend", .pick ["Raider"], .pick ["Goblin"], .pick ["Elf"], .wait .upkeep]] fun r => [("an Elf token", r.count .battlefield "Elf" == 1 && r.count .battlefield "Goblin" == 0)],
    k "a creature type in the text of a card" [{ field := lord :: cr "Elf" 1 1 1 [] [.elf] :: cr "Mogg" 1 1 1 [] [.goblin] :: wastes 1, hand := [bend [.creature]] }, {}]
      [[.cast "Bend", .pick ["Goblin Chief"], .pick ["Goblin"], .pick ["Elf"]]]
      fun r => [("Elves get +1/+1", r.pt "Elf" == some (2, 2) && r.pt "Mogg" == some (1, 1)), ("it's an Elf called Goblin Chief", (chars r .battlefield "Goblin Chief").hasSubtype (.creature .elf))],
    k "exchanging text boxes" [{ field := [cr "Bird" 1 1 1 [kw .flying, act [] (gain 3)], cr "Rock" 1 0 5 [kw .defender]] ++ wastes 1, hand := [sorcery "Words" 1 [spell (.exchangeText (.target 0) (.target 1)) [tgt .creature, tgt .creature]]] }, {}]
      [[.cast "Words", .pick ["Bird"], .pick ["Rock"], .resolve, .use "Rock"]]
      fun r => [("exchanged", r.has "Rock" .flying && r.has "Bird" .defender && !r.has "Bird" .flying), ("the ability works", r.life 0 == 23), ("the sizes stay", r.pt "Rock" == some (0, 5))],
    k "the full text of a card in a graveyard" [{ field := [cr "Shifter" 1 0 1 [static (.modifySelf [.fullText (.topOfGraveyard .you), .addAbility (act [] (gain 1))]) (.cmp (.count (.only (.topOfGraveyard .you) .creature)) .ge 1)]] ++ wastes 1, graveyard := [cr "Dragon" 6 6 6 [kw .flying]] }, {}]
      [[.use "Dragon"]] fun r => [("a flying Dragon", r.pt "Dragon" == some (6, 6) && r.has "Dragon" .flying), ("mana value 6", (r.named .battlefield "Dragon").all fun o => r.game.env.manaValue o == 6), ("its own ability", r.life 0 == 21)],
    stage "the names of all nonlegendary creature cards" [{ field := [bear, ench "Kit" [static (.modify (.creature &&& .yours) [.allNames (.creature &&& ~~~.legendary)])]] ++ wastes 1, hand := [sorcery "Hunt" 1 [spell (.destroy (field (.named "Goblin Guide")))]] }, {}]
      (fun g => { g with oracle := [cr "Goblin Guide" 1 2 2, bolt] }) [[.cast "Hunt"]] fun r => [("the Bear was called that too", r.count .graveyard "Bear" == 1)] ]

private def copies : List Test :=
  let mimic (ms : List Mod) (d : Duration) : Card := instant "Mimic" 1 [spell (.becomeCopy T (.target 1) ms d) [tgt .creature, tgt .creature]]
  let angel : Card := cr "Angel" 5 4 4 [kw .flying, etb (gain 5)]
  let grow' : Card := instant "Grow" 1 [spell (pump T 3 3) [tgt .creature]]
  let clone (ms : List Mod) (x : List CopyExtra) : Card := cr "Clone" 1 0 0 [static (.replacement (.entersAsCopy .creature ms x))]
  let spark : List CopyExtra := [{ onlyIf := .creature, counters := [(.p1p1, 1)] }, { onlyIf := .artifact, counters := [(.named "charge", 2)] }]
  let gift : List CopyExtra := [{ trigger := some (Body.of (gain 2)) }]
  let morphosis : Card := aura "Morphosis" [static (.replacement (.asEnters (.permanentToCopy .creature))), static .hostIsCopy]
  [ k "becoming a copy" [{ field := [bear, angel] ++ wastes 1, hand := [mimic [] .endOfTurn] }, {}] [[.cast "Mimic", .pick ["Bear"], .pick ["Angel"]]]
      fun r => [("two Angels", r.count .battlefield "Angel" == 2), ("nothing entered", r.life 0 == 20)],
    k "… until end of turn" [{ field := [bear, angel] ++ wastes 1, hand := [mimic [] .endOfTurn] }, {}] [[.cast "Mimic", .pick ["Bear"], .pick ["Angel"], .wait .upkeep]]
      fun r => [("a Bear again", r.count .battlefield "Bear" == 1)],
    k "a copy becomes a copy of something else" [{ field := [bear, angel, cr "Rock" 1 0 5] ++ wastes 3, hand := [mimic [] .forever, mimic [] .forever, grow'] }, {}]
      [[.cast "Mimic", .pick ["Bear"], .pick ["Rock"], .resolve, .cast "Grow", .pick ["Rock"], .resolve, .cast "Mimic", .pick ["Rock"], .pick ["Angel"]]]
      fun r => [("the other effect still applies", (r.named .battlefield "Angel").any fun o => (r.game.env.chars o).power == some 7)],
    k "a copy keeps some of its own values" [{ field := [bear, angel] ++ wastes 1, hand := [mimic [.keep .powerToughness, .keep .colors] .forever] }, {}] [[.cast "Mimic", .pick ["Bear"], .pick ["Angel"]]]
      fun r => [("a green 2/2 Angel", (r.named .battlefield "Angel").any fun o => let c := r.game.env.chars o; c.power == some 2 && c.colors == [.green])],
    k "a copy of a copy that isn't permanent" [{ field := [bear, angel] ++ wastes 2, hand := [mimic [] .endOfTurn, sorcery "Twin" 1 [spell (.createCopy .you 1 (.target 0)) [tgt .creature]]] }, {}]
      [[.cast "Mimic", .pick ["Bear"], .pick ["Angel"], .resolve, .cast "Twin", .pick ["Angel"], .wait .upkeep]] fun r => [("the token stays an Angel", r.count .battlefield "Angel" == 2)],
    k "counters that come with the copying" [{ field := bear :: wastes 1, hand := [clone [] spark] }, {}] [[.cast "Clone", .pick ["Bear"]]]
      fun r => [("a 3/3 Bear", r.count .battlefield "Bear" == 2 && (r.named .battlefield "Bear").any fun o => (r.game.env.chars o).power == some 3), ("no charge counters", (r.named .battlefield "Bear").all fun o => (r.game.obj o).counter (.named "charge") == 0)],
    k "a trigger linked to the copying" [{ field := bear :: wastes 1, hand := [clone [] gift] }, {}] [[.cast "Clone", .pick ["Bear"]]] fun r => [("2 life", r.life 0 == 22)],
    k "copying another Clone gives up what came along" [{ field := [cr "Clone2" 1 1 1 [static (.replacement (.entersAsCopy (.named "Bear") [] []))], bear] ++ wastes 1, hand := [clone [] (spark ++ gift)] }, {}] [[.cast "Clone", .pick ["Clone2"], .pick ["Bear"]]]
      fun r => [("a plain Bear", r.count .battlefield "Bear" == 2 && r.pt "Bear" == some (2, 2) && (r.named .battlefield "Bear").all fun o => (r.game.env.chars o).power == some 2), ("no trigger", r.life 0 == 20)],
    k "an Aura that makes a creature a copy" [{ field := [bear, angel] ++ wastes 2, hand := [morphosis, instant "Smash" 1 [spell (.destroy T) [tgt .enchantment]]] }, {}] [[.cast "Morphosis", .pick ["Bear"], .pick ["Angel"]]]
      fun r => [("two Angels", r.count .battlefield "Angel" == 2)],
    k "… while it's there" [{ field := [bear, angel] ++ wastes 2, hand := [morphosis, instant "Smash" 1 [spell (.destroy T) [tgt .enchantment]]] }, {}]
      [[.cast "Morphosis", .pick ["Bear"], .pick ["Angel"], .resolve, .cast "Smash", .pick ["Morphosis"]]] fun r => [("a Bear again", r.count .battlefield "Bear" == 1)],
    k "… and what was chosen has changed since" [{ field := [bear, angel, cr "Rock" 1 0 5] ++ wastes 2, hand := [morphosis, mimic [] .forever] }, {}]
      [[.cast "Morphosis", .pick ["Bear"], .pick ["Angel"], .resolve, .cast "Mimic", .pick ["Angel"], .pick ["Rock"]]] fun r => [("still an Angel", r.count .battlefield "Angel" == 1 && r.count .battlefield "Rock" == 2)] ]

private def named : List Test :=
  let split' : Card := { front := { name := "Fire", manaCost := some [.generic 1], line := { types := [.sorcery] }, abilities := [spell (gain 1)] }
                         back := some { name := "Ice", manaCost := some [.generic 4], line := { types := [.instant] }, abilities := [spell (gain 10)] }, layout := .split }
  let known (g : Game) : Game := { g with oracle := [split', bear, angel', bolt] }
  let garth : Card := cr "Garth" 1 5 5 [act [] (.nameCard .any ["Bear", "Fire"] >> .castOracleCopy false false)]
  let magar : Card := sorcery "Magar" 1 [spell (.noteCard T (field (.named "Keeper")) >> .exile T) [tgtIn .graveyard .any]]
  let keeper : Card := cr "Keeper" 1 3 3 [act [] (.castOracleCopy true true)]
  let needle (f : Filter) : Card := ench "Needle" [static (.replacement (.asEnters (.nameOf f)))]
  let named (r : Result) : Option String := (r.named .battlefield "Needle").head?.bind fun o => (r.game.obj o).chosenName
  [ stage "a token named after a card" [{ field := wastes 1, hand := [sorcery "Summon" 1 [spell (.createNamed .you 1 "Seraph")]] }, {}] known [[.cast "Summon"]] fun r => [("with its characteristics", r.pt "Seraph" == some (4, 4) && r.has "Seraph" .flying)],
    stage "a copy of a card that isn't in the game" [{ field := garth :: wastes 1 }, {}] known [[.use "Garth", .pick ["Fire"], .yes, .pick ["Fire"]]] fun r => [("cast for {1}", r.life 0 == 21 && r.tapped "Forest")],
    stage "a permanent spell among them" [{ field := garth :: [forest, forest] }, {}] known [[.use "Garth", .pick ["Bear"], .yes]] fun r => [("a Bear token", (r.named .battlefield "Bear").any fun o => r.game.env.sat .token o)],
    k "a noted card" [{ field := keeper :: wastes 1, hand := [magar], graveyard := [sorcery "Hope" 5 [spell (gain 5)]] }, {}] [[.cast "Magar", .pick ["Hope"], .resolve, .use "Keeper", .yes, .resolve, .use "Keeper", .yes]] fun r => [("cast twice", r.life 0 == 30)],
    k "copying a split card and casting either half" [{ field := keeper :: wastes 1, hand := [magar], graveyard := [split'] }, {}] [[.cast "Magar", .pick ["Fire // Ice"], .resolve, .use "Keeper", .yes, .pick ["Ice"]]] fun r => [("Ice", r.life 0 == 30)],
    stage "a name with stated characteristics" [{ field := wastes 1, hand := [needle .creature] }, {}] known [[.cast "Needle", .pick ["Seraph"]]] fun r => [("chosen", named r == some "Seraph")],
    stage "a name that doesn't fit" [{ field := wastes 1, hand := [needle .creature] }, {}] known [[.cast "Needle", .pick ["Bolt"]]] (unfinished := true) fun r => [("something else", named r != some "Bolt")],
    stage "half of a split card" [{ field := wastes 1, hand := [needle (.stat .manaValue .eq 4)] }, {}] known [[.cast "Needle"]] fun r => [("only Ice costs 4", named r == some "Ice")],
    stage "no name of a token" [{ field := wastes 1, hand := [needle .any] }, {}] known [[.cast "Needle", .pick ["Goblin"]]] (unfinished := true) fun _ => [] ]
where angel' : Card := cr "Seraph" 5 4 4 [kw .flying]

private def moreMana : List Test :=
  let cave : Card := land "Cave" { types := [.land] } [act [.tap] (.addMana (.exactly [.colorless]) { onlyCast := some .creature })]
  let double (f : Filter) : Card := ench "Twofold" [static (.replacement (.mana .you f (.times 2)))]
  let fox : Card := cr "Fox" 2 2 2
  let hope : Card := sorcery "Hope" 2 [spell (gain 5)]
  [ k "more mana than usual" [{ field := [cave, double .land], hand := [fox] }, {}] [[.cast "Fox"]] fun r => [("two mana from one land", r.count .battlefield "Fox" == 1)],
    k "the restriction goes for all of it" [{ field := [cave, double .land], hand := [hope] }, {}] [[.cast "Hope"]] fun r => [("not cast", r.life 0 == 20)],
    k "only for permanents of a certain kind" [{ field := [cave, double .artifact], hand := [fox] }, {}] [[.cast "Fox"]] fun r => [("not cast", r.count .battlefield "Fox" == 0)] ]

private def forbidden : List Test :=
  let bind : Card := aura "Bind" [attachedHas [.cantHave .flying]]
  let wings : Card := instant "Wings" 1 [spell (pump T 1 1 [.has .flying]) [tgt .creature]]
  let feather : Card := instant "Feather" 1 [spell (.putCounters T (.keyword .flying) 1) [tgt .creature]]
  [ k "can't have flying: loses it" [{ field := cr "Bird" 1 1 1 [kw .flying] :: wastes 1, hand := [bind] }, {}] [[.cast "Bind", .pick ["Bird"]]] fun r => [("lost", !r.has "Bird" .flying)],
    k "can't have flying: a later effect" [{ field := bear :: wastes 2, hand := [bind, wings] }, {}] [[.cast "Bind", .pick ["Bear"], .resolve, .cast "Wings", .pick ["Bear"]]] fun r => [("only +1/+1", r.pt "Bear" == some (3, 3) && !r.has "Bear" .flying)],
    k "can't have flying: a counter" [{ field := bear :: wastes 2, hand := [bind, feather] }, {}] [[.cast "Bind", .pick ["Bear"], .resolve, .cast "Feather", .pick ["Bear"]]] fun r => [("the counter does nothing", (r.game.obj ((r.named .battlefield "Bear").headD 0)).counter (.keyword .flying) == 1 && !r.has "Bear" .flying)] ]

private def spells : List Test :=
  let seize : Card := instant "Seize" 1 [spell (.modify T [.control .you] .forever) [tgtSpell]]
  let attic : Card := { front := { name := "Attic", manaCost := some [.generic 1], line := { types := [.enchantment], subtypes := [.enchantment .room] }, abilities := [act [] (gain 1)] }
                        back := some { name := "Cellar", manaCost := some [.generic 1], line := { types := [.enchantment], subtypes := [.enchantment .room] }, abilities := [act [] (gain 10)] }, layout := .room }
  let nameOnField (r : Result) (n : String) : Bool := r.game.battlefield.any fun o => (r.game.env.chars o).names.contains n
  [ k "taking control of a permanent spell" [{ field := wastes 1, hand := [cr "Fox" 1 2 2 [etb (gain 5)]] }, { field := wastes 1, hand := [seize] }]
      [[.cast "Fox"], [.cast "Seize", .pick ["Fox"]]] fun r => [("the permanent is theirs", (r.named .battlefield "Fox").any fun o => r.game.env.controller o == 1), ("so is its ability", r.life 1 == 25), ("by default it's the caster's", (r.named .battlefield "Fox").any fun o => (r.game.obj o).controller == 0)],
    k "taking control of an instant" [{ field := wastes 1, hand := [instant "Hope" 1 [spell (gain 5)]] }, { field := wastes 1, hand := [seize] }] [[.cast "Hope"], [.cast "Seize", .pick ["Hope"]]] fun r => [("they gained the life", r.life 1 == 25 && r.life 0 == 20)],
    k "locking a door" [{ field := wastes 2, hand := [attic, sorcery "Bolt the door" 1 [spell (.lockDoor (field (.subtype (.enchantment .room))))]] }, {}] [[.cast "Attic", .resolve, .use "Attic", .resolve, .cast "Bolt the door"]]
      fun r => [("no name left", !nameOnField r "Attic" && r.life 0 == 21)] ]

private def commanders : List Test :=
  let duo : Card := { front := { name := "Duo", manaCost := some [.generic 1, .colored .red], power := some 2, toughness := some 2
                                 line := { supertypes := [.legendary], types := [.creature] }
                                 abilities := [act [.mana [.colored .blue]] (gain 1), .static (.defines [.setColors [.white]]) .always everywhere] } }
  let tower : Card := land "Tower" { types := [.land] } [act [.tap] (.addMana .commanderIdentity)]
  let lead (g : Game) : Game := { g with objs := g.objs.map fun ob => { ob with isCommander := ob.card.front.name == "Duo" } }
  let sap : Card := card "Sap" [.colored .blue] { types := [.sorcery] } [spell (gain 5)]
  let moss : Card := card "Moss" [.colored .green] { types := [.sorcery] } [spell (gain 5)]
  let force : Card := sorcery "Force" 1 [spell (gain (.greatest .power (.ref .yourCommander)))]
  [ stage "a color in the text of a commander" [{ field := [tower], library := [duo], hand := [sap] }, {}] lead [[.cast "Sap"]] fun r => [("blue mana", r.life 0 == 25), ("white, blue, red", duo.colorIdentity == [.white, .blue, .red])],
    stage "a color that isn't in it" [{ field := [tower], library := [duo], hand := [moss] }, {}] lead [[.cast "Moss"]] fun r => [("no green mana", r.life 0 == 20)],
    k "without a commander" [{ field := [tower], hand := [sap] }, {}] [[.cast "Sap"]] fun r => [("no mana", r.life 0 == 20)],
    stage "the power of your commander, wherever it is" [{ field := wastes 1, library := [forest, duo], hand := [force] }, {}] lead [[.cast "Force"]] fun r => [("2 life", r.life 0 == 22)] ]

def copyTests : List Test := words ++ copies ++ named ++ moreMana ++ forbidden ++ spells ++ commanders

end MTG.Test
