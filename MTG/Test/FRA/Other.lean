import MTG.Test.LorwynRulings
import MTG.Test.Made

/-! # Scenarios for Reality Fracture: artifacts, lands and colorless cards -/

namespace MTG.Test.FRA
open MTG.Cards

/-- There is one Jace token, with this many loyalty counters. -/
private def jaceHas (r : Result) (n : Nat) : Bool := onField r "Jace" == 1 && r.counters "Jace" .loyalty == n
private def loyal (n : String) (k : Nat) : Game → Game := withCounters n .loyalty k
private def opts (n : Nat) : List String := List.replicate n "Opt"

/-- Two cards that cost one mana of the colors this land makes, to show that it can pay for either. -/
private def pays (land a b : String) : List Test := [
  p s!"{land}: first color" { field := [land], hand := [a], noLands := true } [.cast a] fun r => [r.handSize 0 == 0, r.tapped land],
  p s!"{land}: second color" { field := [land], hand := [b], noLands := true } [.cast b] fun r => [r.handSize 0 == 0, r.tapped land]]

/-- A land that wants a planeswalker, with one, without one and with only an opponent's. -/
private def walkerLand (land a b : String) : List Test := [
  p s!"{land} with a planeswalker" { field := ["Ajani Resolute"], hand := [land] } [.play land] (fun r => [!r.tapped land]) (fix := loyal "Ajani Resolute" 2),
  p s!"{land} without a planeswalker" { hand := [land], theirs := ["Ajani Resolute"] } [.play land] (fun r => [r.tapped land]) (fix := loyal "Ajani Resolute" 2)] ++ pays land a b

/-- A land that wants two or more other lands. -/
private def slowLand (land a b : String) : List Test := [
  p s!"{land} with two other lands" { field := ["Swamp", "Forest"], hand := [land], noLands := true } [.play land] fun r => [!r.tapped land],
  p s!"{land} with one other land" { field := ["Forest"], hand := [land], theirs := ["Forest", "Forest"], noLands := true } [.play land] fun r => [r.tapped land]] ++ pays land a b

private def white := "Healer's Hawk"
private def blue := "Spectral Sailor"
private def black := "Infestation Sage"
private def red := "Ghitu Lavarunner"
private def green := "Llanowar Elves"

private def artifacts : List Test := [
  p "Afterthought Sentry" { field := ["Afterthought Sentry"], theirYard := ["Opt", "Stab"] }
    [.use "Afterthought Sentry", .resolve, .attack ["Afterthought Sentry"], .pick ["Stab"], .wait .endCombat]
    fun r => [r.has "Afterthought Sentry" .flying, exiled r "Stab" == 1, yard r "Opt" == 1],
  p "Afterthought Sentry leaves graveyards alone" { field := ["Afterthought Sentry"], yard := ["Opt"] } [.attack ["Afterthought Sentry"], .pick [], .wait .endCombat]
    fun r => [yard r "Opt" == 1, !r.has "Afterthought Sentry" .flying, r.life 1 == 18],
  p "Archive Arbiter destroys" { hand := ["Archive Arbiter"], theirs := ["Phyrexian Arena", "Bear Cub"] } [.cast "Archive Arbiter", .pick ["mode 0"], .pick ["Phyrexian Arena"]]
    fun r => [yard r "Phyrexian Arena" == 1, r.life 0 == 20, r.has "Archive Arbiter" .flying],
  p "Archive Arbiter gives life" { hand := ["Archive Arbiter"], theirs := ["Phyrexian Arena"] } [.cast "Archive Arbiter", .pick ["mode 1"]]
    fun r => [onField r "Phyrexian Arena" == 1, r.life 0 == 24],
  p "Codie, Ravenous Codex" { field := ["Codie, Ravenous Codex", "Konstrari Improviser", "Paradox Shaper", "Bear Cub"] }
    [.use "Codie, Ravenous Codex", .resolve, .cast "Soul Tether", .resolve, .cast "Omit Variables"] fun r => [onField r "Heartwood" == 2, yard r "Wastes" == 6],
  p "Codie, Ravenous Codex and new targets" { field := ["Codie, Ravenous Codex", "Bear Cub"], hand := ["Emergency Phytomedic"] }
    [.cast "Emergency Phytomedic", .resolve, .cast "Seed Suture", .pick ["Bear Cub"], .pick ["Emergency Phytomedic"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Emergency Phytomedic" == some (2, 2), r.life 0 == 22],
  p "Codie, Ravenous Codex and an ordinary spell" { field := ["Codie, Ravenous Codex"], hand := ["Quick Study"] } [.cast "Quick Study"] fun r => [r.handSize 0 == 2],
  p "The Echoverse Fulcrum" { hand := ["The Echoverse Fulcrum", "Opt"] } [.cast "The Echoverse Fulcrum", .pick ["Opt"]] fun r => [r.handSize 0 == 1, yard r "Opt" == 1],
  p "The Echoverse Fulcrum destroys" { field := ["The Echoverse Fulcrum", "Bear Cub"], theirs := ["Serra Angel", "Phyrexian Arena"] } [.use "The Echoverse Fulcrum"]
    fun r => [exiled r "The Echoverse Fulcrum" == 1, yard r "Bear Cub" == 1, yard r "Serra Angel" == 1, onField r "Phyrexian Arena" == 1],
  p "The Echoverse Fulcrum on another turn" { field := ["The Echoverse Fulcrum"], theirs := ["Bear Cub"] } [.wait .upkeep, .use "The Echoverse Fulcrum"]
    fun r => [r.game.turn == 7, yard r "Bear Cub" == 1],
  p "Eye of Jace" { field := ["Eye of Jace"], yard := opts 6, library := ["Forest", "Stab"] } [.wait .upkeep, .wait .upkeep true, .pick ["Forest"], .wait .draw]
    fun r => [yard r "Eye of Jace" == 1, r.life 1 == 18, r.life 0 == 22, inHand r "Stab" == 1],
  p "Eye of Jace with six cards" { field := ["Eye of Jace"], yard := opts 6, library := ["Forest", "Stab"] } [.wait .upkeep, .wait .upkeep true, .pick [], .wait .draw]
    fun r => [onField r "Eye of Jace" == 1, r.life 1 == 20, inHand r "Forest" == 1],
  p "Keeper of the Quiet Hour" { hand := ["Keeper of the Quiet Hour"] } [.cast "Keeper of the Quiet Hour"] fun r => [jaceHas r 2],
  p "Living Library" { field := ["Living Library"], theirs := ["Serra Angel"] } [.use "Living Library", .pick ["Serra Angel"]]
    fun r => [inLibrary r "Serra Angel" == 1, yard r "Living Library" == 1],
  p "Medic's Kitesail" { field := ["Medic's Kitesail", "Bear Cub"] } [.use "Medic's Kitesail", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 0 == 21, r.life 1 == 17, r.has "Bear Cub" .flying, tappedLands r == 2],
  p "Murmuring Volume" { field := ["Murmuring Volume"], hand := [green], noLands := true } [.cast green] fun r => [r.handSize 0 == 0, r.tapped "Murmuring Volume"],
  p "Murmuring Volume draws" { field := ["Murmuring Volume"], hand := ["Opt"] } [.use "Murmuring Volume"] fun r => [yard r "Opt" == 1, r.handSize 0 == 1, tappedLands r == 2]]

private def legends : List Test := [
  p "Emrakul, the Exigent Doom" { field := only ["Forest"] 10, hand := ["Emrakul, the Exigent Doom", "Bear Cub"], noLands := true }
    [.cast "Emrakul, the Exigent Doom", .resolve, .cast "Bear Cub"]
    fun r => [onField r "Emrakul, the Exigent Doom" == 1, tappedLands r == 2, r.has "Emrakul, the Exigent Doom" .flying, r.has "Emrakul, the Exigent Doom" .trample],
  p "Emrakul, the Exigent Doom from exile" { field := only ["Forest"] 11 ++ ["Mountain"], hand := ["Emrakul, the Exigent Doom"], noLands := true }
    [.use "Emrakul, the Exigent Doom", .pick ["Mountain"], .resolve, .wait .upkeep, .wait .upkeep true, .wait .main1, .cast "Emrakul, the Exigent Doom"]
    fun r => [r.game.turn == 7, onField r "Emrakul, the Exigent Doom" == 1, tappedLands r == 0],
  p "Emrakul, the Exigent Doom's land makes two" { field := only ["Forest"] 3 ++ ["Mountain"], hand := ["Emrakul, the Exigent Doom", "Living Library"], noLands := true }
    [.use "Emrakul, the Exigent Doom", .pick ["Mountain"], .resolve, .cast "Living Library"]
    fun r => [onField r "Living Library" == 1, exiled r "Emrakul, the Exigent Doom" == 1, tappedLands r == 4],
  p "Emrakul, the Exigent Doom, ward" { field := ["Emrakul, the Exigent Doom"], theirs := ["Bear Cub"], theirHand := ["Hero's Downfall"] } []
    (fun r => [yard r "Emrakul, the Exigent Doom" == 1, yard r "Bear Cub" == 1, yard r "Plains" == 2])
    [.cast "Hero's Downfall", .pick ["Emrakul, the Exigent Doom"], .yes, .pick ["Bear Cub", "Plains", "Plains"]],
  p "Emrakul, the Exigent Doom, ward not paid" { field := ["Emrakul, the Exigent Doom"], theirHand := ["Hero's Downfall"] } []
    (fun r => [onField r "Emrakul, the Exigent Doom" == 1, yard r "Hero's Downfall" == 1]) [.cast "Hero's Downfall", .pick ["Emrakul, the Exigent Doom"], .no],
  p "Karn, Argent Defender" { field := ["Karn, Argent Defender"], hand := ["Keeper of the Quiet Hour", "Forest"], theirs := ["Avatar of Burgeoning Echoes"] }
    [.cast "Keeper of the Quiet Hour", .resolve, .play "Forest"] fun r => [onField r "Keeper of the Quiet Hour" == 1, onField r "Jace" == 0],
  p "Karn, Argent Defender and other arrivals" { field := ["Karn, Argent Defender", "Avatar of Burgeoning Echoes"], hand := ["Forest"] } [.play "Forest"]
    fun r => [jaceHas r 2],
  p "Traxos, Scourge Eternal" { field := ["Traxos, Scourge Eternal"] } ([.attack ["Traxos, Scourge Eternal"], .wait .main2] ++ nextMain)
    fun r => [r.life 1 == 15, r.tapped "Traxos, Scourge Eternal", r.has "Traxos, Scourge Eternal" .trample],
  p "Traxos, Scourge Eternal untaps" { field := ["Traxos, Scourge Eternal"], hand := ["Bear Cub"] } [.attack ["Traxos, Scourge Eternal"], .wait .main2, .cast "Bear Cub"]
    fun r => [!r.tapped "Traxos, Scourge Eternal"],
  p "Traxos, Scourge Eternal and an instant" { field := ["Traxos, Scourge Eternal"], hand := ["Opt"] } [.attack ["Traxos, Scourge Eternal"], .wait .main2, .cast "Opt"]
    fun r => [r.tapped "Traxos, Scourge Eternal"]]

private def lands : List Test := [
  p "Hall of Echoes" { field := ["Hall of Echoes", "Giada, Font of Hope"] } [.use "Hall of Echoes", .pick ["Giada, Font of Hope"]]
    fun r => [onField r "Giada, Font of Hope" == 2, onField r "Hall of Echoes" == 0],
  p "Hall of Echoes at the end of the turn" { field := ["Hall of Echoes", "Giada, Font of Hope"] } [.use "Hall of Echoes", .pick ["Giada, Font of Hope"], .resolve, .wait .upkeep]
    fun r => [onField r "Giada, Font of Hope" == 1, onField r "Hall of Echoes" == 1, yard r "Giada, Font of Hope" == 0],
  p "Hall of Echoes makes mana" { field := ["Hall of Echoes", "Forest"], hand := ["Bear Cub"], noLands := true } [.cast "Bear Cub"] fun r => [r.tapped "Hall of Echoes"],
  p "Hexhaven Dueling Arena" { field := ["Hexhaven Dueling Arena", "Konstrari Improviser"] } [.use "Hexhaven Dueling Arena", .pick ["Konstrari Improviser"], .resolve, .cast "Soul Tether"]
    fun r => [onField r "Heartwood" == 1, tappedLands r == 8],
  p "Hexhaven Dueling Arena after an attack" { field := ["Hexhaven Dueling Arena", "Konstrari Improviser", "Paradox Shaper"] }
    [.attack ["Konstrari Improviser"], .wait .main2, .use "Hexhaven Dueling Arena" 0, .pick ["Konstrari Improviser"], .resolve, .cast "Soul Tether"]
    fun r => [onField r "Heartwood" == 1, tappedLands r == 6],
  p "Hexhaven Dueling Arena makes mana" { field := ["Hexhaven Dueling Arena", "Forest"], hand := ["Bear Cub"], noLands := true } [.cast "Bear Cub"]
    fun r => [r.tapped "Hexhaven Dueling Arena"],
  p "Roiling Canopy" { field := ["Roiling Canopy", "Bear Cub", "Forest", "Forest"], hand := ["Forest"] } [.play "Forest", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (5, 5)],
  p "Roiling Canopy with four other Forests" { field := ["Roiling Canopy", "Bear Cub", "Forest"], hand := ["Forest"] } [.play "Forest"]
    fun r => [r.pt "Bear Cub" == some (2, 2), r.asked.isEmpty],
  p "Roiling Canopy enters" { hand := ["Roiling Canopy"] } [.play "Roiling Canopy"] fun r => [r.tapped "Roiling Canopy"],
  p "Roiling Canopy makes mana" { field := ["Roiling Canopy"], hand := [green], noLands := true } [.cast green] fun r => [r.tapped "Roiling Canopy"],
  p "Room of Refuge" { hand := ["Room of Refuge", green], noLands := true } ([.play "Room of Refuge", .pick ["green"]] ++ nextMain ++ [.cast green])
    fun r => [onField r green == 1, r.game.turn == 7],
  p "Room of Refuge enters tapped" { hand := ["Room of Refuge"] } [.play "Room of Refuge", .pick ["blue"]] fun r => [r.tapped "Room of Refuge"],
  p "Room of Refuge sacrificed" { field := ["Room of Refuge", "Bear Cub"] } [.use "Room of Refuge", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (4, 4), yard r "Room of Refuge" == 1, tappedLands r == 5],
  p "Theorist's Sanctum" { field := ["Theorist's Sanctum"] } [.use "Theorist's Sanctum"] fun r => [jaceHas r 2, r.tapped "Theorist's Sanctum", tappedLands r == 4],
  p "Theorist's Sanctum with a Jace in hand" { hand := ["Theorist's Sanctum", "Jace, Reality Sculptor"] } [.play "Theorist's Sanctum", .yes]
    fun r => [!r.tapped "Theorist's Sanctum", inHand r "Jace, Reality Sculptor" == 1],
  p "Theorist's Sanctum without a Jace" { hand := ["Theorist's Sanctum", "Ajani Resolute"] } [.play "Theorist's Sanctum"] fun r => [r.tapped "Theorist's Sanctum"],
  p "Theorist's Sanctum makes mana" { field := ["Theorist's Sanctum"], hand := [blue], noLands := true } [.cast blue] fun r => [r.tapped "Theorist's Sanctum"]]

private def cycles : List Test :=
  walkerLand "Dedicated Commons" red white ++ walkerLand "Fatehold Annex" white blue ++ walkerLand "Formidable Commons" black green ++
  walkerLand "Innovative Commons" blue red ++ walkerLand "Konstrari Annex" red green ++ walkerLand "Meticulous Commons" white black ++
  walkerLand "Stingerquill Annex" black red ++ walkerLand "Theorix Annex" blue black ++ walkerLand "Transformative Commons" green blue ++
  walkerLand "Vigorbloom Annex" green white ++ slowLand "Deserted Beach" white blue ++ slowLand "Haunted Ridge" black red ++
  slowLand "Overgrown Farmland" green white ++ slowLand "Rockfall Vale" red green ++ slowLand "Shipwreck Marsh" blue black

/-- What the official rulings say about these cards. -/
private def rulings : List Test := [
  p "Ruling: Emrakul, the Exigent Doom can be cast with the land's own mana" { field := only ["Forest"] 8 ++ ["Mountain"], hand := ["Emrakul, the Exigent Doom"], noLands := true }
    [.use "Emrakul, the Exigent Doom", .pick ["Mountain"], .resolve, .wait .upkeep, .wait .upkeep true, .wait .main1, .cast "Emrakul, the Exigent Doom", .wait .main2]
    fun r => [onField r "Emrakul, the Exigent Doom" == 1, r.game.turn == 7],
  -- once it's cast, the land is an ordinary Mountain again
  p "Ruling: Emrakul, the Exigent Doom's land forgets" { field := only ["Forest"] 11 ++ ["Mountain"], hand := ["Emrakul, the Exigent Doom", "Living Library"], noLands := true }
    [.use "Emrakul, the Exigent Doom", .pick ["Mountain"], .resolve, .wait .upkeep, .wait .upkeep true, .wait .main1, .cast "Emrakul, the Exigent Doom", .resolve, .cast "Living Library"]
    fun r => [onField r "Living Library" == 1, tappedLands r == 2],
  p "Ruling: Hall of Echoes doesn't enter" { field := ["Hall of Echoes", "Keeper of the Quiet Hour"] } [.use "Hall of Echoes", .pick ["Keeper of the Quiet Hour"]]
    fun r => [onField r "Keeper of the Quiet Hour" == 2, onField r "Jace" == 0],
  p "Ruling: Hall of Echoes copies only what is printed" { field := ["Hall of Echoes", "Bear Cub"] } [.use "Hall of Echoes", .pick ["Bear Cub"]]
    (fun r => [((r.named .battlefield "Bear Cub").map fun o => ((r.game.env.chars o).power.getD 0).toNat).mergeSort == [2, 4]]) (fix := withCounters "Bear Cub" .p1p1 2),
  -- the legend rule doesn't care about this turn, but it does once the turn ends
  p "Ruling: Hall of Echoes and a second legend" { field := ["Hall of Echoes", "Giada, Font of Hope"], hand := ["Giada, Font of Hope"] }
    [.use "Hall of Echoes", .pick ["Giada, Font of Hope"], .resolve, .cast "Giada, Font of Hope", .resolve, .wait .endCombat] fun r => [onField r "Giada, Font of Hope" == 3],
  p "Ruling: Hall of Echoes and a second legend, later" { field := ["Hall of Echoes", "Giada, Font of Hope"], hand := ["Giada, Font of Hope"] }
    [.use "Hall of Echoes", .pick ["Giada, Font of Hope"], .resolve, .cast "Giada, Font of Hope", .resolve, .wait .endStep, .wait .upkeep]
    fun r => [onField r "Giada, Font of Hope" == 1, yard r "Giada, Font of Hope" == 1, onField r "Hall of Echoes" == 1],
  -- all three Forests arrive together, and each counts the other two
  p "Ruling: Roiling Canopy and several Forests at once" { field := ["Roiling Canopy", "Hexhaven Invigorator", "Bear Cub"], hand := ["No Admittance"], library := ["Forest", "Forest", "Forest"] }
    [.cast "No Admittance", .pick ["Hexhaven Invigorator"], .yes, .pick ["Forest", "Forest", "Forest"], .pick ["Bear Cub"], .pick ["Bear Cub"], .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (11, 11)],
  p "Ruling: Roiling Canopy loses a Forest in time" { field := ["Roiling Canopy", "Marwyn, the Clearcutter", "Bear Cub", "Forest", "Forest"], hand := ["Forest"] }
    [.play "Forest", .pick ["Bear Cub"], .use "Marwyn, the Clearcutter", .pick ["Forest"]] fun r => [r.pt "Bear Cub" == some (2, 2), yard r "Forest" == 1],
  -- a land that's also a creature doesn't trigger landfall either
  p "Ruling: Karn, Argent Defender and creature lands" { field := ["Karn, Argent Defender", "Verdant Kraken", "Koth of the Homestead"] } nextMain
    fun r => [onField r "Forest Tentacle" == 2, r.life 0 == 20],
  p "Ruling: Karn, Argent Defender arrives with others" { hand := ["Return to the Light Realms"], yard := ["Karn, Argent Defender", "Keeper of the Quiet Hour"] } [.cast "Return to the Light Realms"]
    fun r => [onField r "Karn, Argent Defender" == 1, onField r "Keeper of the Quiet Hour" == 1, onField r "Jace" == 0],
  p "Ruling: Karn, Argent Defender and things that aren't triggers" { field := ["Karn, Argent Defender"], hand := ["Graft Surgeon", "Konstrari Improviser"] }
    [.cast "Graft Surgeon", .resolve, .cast "Konstrari Improviser", .resolve, .cast "Soul Tether"] fun r => [r.counters "Graft Surgeon" .p1p1 == 1, onField r "Heartwood" == 1],
  p "Ruling: a prepared creature can't be prepared again" { field := ["Hexhaven Dueling Arena"], hand := ["Konstrari Improviser"] }
    [.cast "Konstrari Improviser", .resolve, .use "Hexhaven Dueling Arena", .pick ["Konstrari Improviser"]] fun r => [r.game.exile.length == 1],
  p "Ruling: a creature without a prepare spell can't be prepared" { field := ["Hexhaven Dueling Arena", "Bear Cub"] } [.use "Hexhaven Dueling Arena", .pick ["Bear Cub"]]
    fun r => [r.game.exile.isEmpty, !((r.named .battlefield "Bear Cub").any fun o => (r.game.obj o).designations.contains "prepared")],
  -- being prepared isn't copied
  p "Ruling: a copy of a prepared creature isn't prepared" { field := ["Hall of Echoes"], hand := ["Konstrari Improviser"] }
    [.cast "Konstrari Improviser", .resolve, .use "Hall of Echoes", .pick ["Konstrari Improviser"]] fun r => [onField r "Konstrari Improviser" == 2, r.game.exile.length == 1],
  -- the land has the prepare spell while it's a copy; it stays prepared when it's only a land again
  p "Ruling: a prepared land" { field := ["Hall of Echoes", "Codie, Ravenous Codex", "Konstrari Improviser"] }
    ([.use "Hall of Echoes", .pick ["Konstrari Improviser"], .resolve, .use "Codie, Ravenous Codex", .resolve] ++ nextMain ++ [.cast "Soul Tether", .resolve, .cast "Soul Tether"])
    fun r => [onField r "Hall of Echoes" == 1, onField r "Heartwood" == 4],
  -- whoever controls the creature now may cast the copy
  p "Ruling: a stolen prepared creature" { field := ["Hexhaven Dueling Arena"], hand := ["Involuntary Employment"], theirs := ["Konstrari Improviser"] }
    [.use "Hexhaven Dueling Arena", .pick ["Konstrari Improviser"], .resolve, .cast "Involuntary Employment", .pick ["Konstrari Improviser"], .resolve, .cast "Soul Tether"]
    fun r => [r.count .battlefield "Heartwood" (some 0) == 1, r.game.exile.isEmpty],
  { p "Ruling: their prepared creature" { field := ["Hexhaven Dueling Arena"], theirs := ["Konstrari Improviser"] }
      [.use "Hexhaven Dueling Arena", .pick ["Konstrari Improviser"], .resolve, .cast "Soul Tether"] fun r => [onField r "Heartwood" == 0] with unfinished := true },
  -- the copy in exile exists only while the prepared creature does, and what is phased out is treated as if it didn't exist (702.26b)
    t "Ruling: a prepared creature phases out" [{ field := rainbow, hand := [c "Konstrari Improviser", Made.instant "Fade" 1 [spell (.phaseOut (.ref (.target 0))) [{ filter := some .creature }]]] }, {}]
    [[.cast "Konstrari Improviser", .resolve, .cast "Fade", .pick ["Konstrari Improviser"], .wait .main2]] fun r => [("no copy", r.game.exile.isEmpty)],
  -- the new copy comes in the next untap step
  t "Ruling: a prepared creature phases in" [{ field := rainbow, hand := [c "Konstrari Improviser", Made.instant "Fade" 1 [spell (.phaseOut (.ref (.target 0))) [{ filter := some .creature }]]] }, {}]
    [[.cast "Konstrari Improviser", .resolve, .cast "Fade", .pick ["Konstrari Improviser"], .resolve, .cast "Soul Tether"]]
    fun r => [("next turn", r.game.turn == 7), ("cast", r.count .battlefield "Heartwood" == 1)],
  p "Ruling: Codie, Ravenous Codex's copy of a countered spell" { field := ["Codie, Ravenous Codex"], hand := ["Konstrari Improviser"], theirHand := ["Countersculpt"] }
    [.cast "Konstrari Improviser", .resolve, .cast "Soul Tether"] (fun r => [onField r "Heartwood" == 1]) [.once "Konstrari Improviser", .cast "Countersculpt", .pick ["mode 1"], .pick ["Soul Tether"]]]

def other : List Test := artifacts ++ legends ++ lands ++ cycles ++ rulings

end MTG.Test.FRA
