import MTG.Test.SOS.Rulings

/-! # Scenarios for Secrets of Strixhaven: colorless cards and lands -/

namespace MTG.Test.SOS
open MTG.Cards

private def allColors : List String := ["Plains", "Island", "Swamp", "Mountain", "Forest"]
private def pages : CounterKind := .named "page"

private def colorless : List Test := [
  p "The Dawning Archaic" { hand := ["The Dawning Archaic"], yard := ["Opt", "Stab", "Boltwave", "Quick Study", "Bear Cub"] } [.cast "The Dawning Archaic"]
    fun r => [r.pt "The Dawning Archaic" == some (7, 7), r.has "The Dawning Archaic" .reach, tappedLands r == 6],
  p "The Dawning Archaic attacks" { field := ["The Dawning Archaic"], yard := ["Boltwave", "Bear Cub", "Opt"] }
    [.attack ["The Dawning Archaic"], .pick ["Bear Cub", "Boltwave"], .pick ["Boltwave"], .wait .endCombat]
    fun r => [r.life 1 == 10, exiled r "Boltwave" == 1, yard r "Opt" == 1, tappedLands r == 0],
  p "Rancorous Archaic with five colors" { hand := ["Rancorous Archaic"], field := allColors, noLands := true } [.cast "Rancorous Archaic"]
    fun r => [r.pt "Rancorous Archaic" == some (7, 7), r.has "Rancorous Archaic" .reach, r.has "Rancorous Archaic" .trample],
  p "Rancorous Archaic with one color" { hand := ["Rancorous Archaic"], field := only ["Forest"] 5, noLands := true } [.cast "Rancorous Archaic"]
    fun r => [r.pt "Rancorous Archaic" == some (3, 3)],
  p "Sundering Archaic" { hand := ["Sundering Archaic"], field := only ["Plains", "Island"] 3, theirs := ["Serra Angel", "Bear Cub"], noLands := true } [.cast "Sundering Archaic", .pick ["Serra Angel", "Bear Cub"]]
    fun r => [exiled r "Bear Cub" == 1, onField r "Serra Angel" == 1, r.pt "Sundering Archaic" == some (3, 3)],
  p "Sundering Archaic and a graveyard" { field := ["Sundering Archaic"], theirYard := ["Opt", "Stab"] } [.use "Sundering Archaic", .pick ["Stab"]]
    fun r => [yard r "Stab" == 0, (onTop r 30 1).getLast? == some "Stab", yard r "Opt" == 1, tappedLands r == 2],
  p "Together as One" { hand := ["Together as One"], field := "Forest" :: allColors, theirs := ["Bear Cub"], noLands := true } [.cast "Together as One", .pick ["player 0"], .pick ["player 1"]]
    fun r => [r.handSize 0 == 5, r.life 1 == 15, r.life 0 == 25],
  p "Together as One with two colors" { hand := ["Together as One"], field := only ["Plains", "Island"] 3, theirs := ["Bear Cub"], noLands := true } [.cast "Together as One", .pick ["player 1"], .pick ["Bear Cub"]]
    fun r => [r.handSize 1 == 2, yard r "Bear Cub" == 1, r.life 0 == 22],
  p "Transcendent Archaic" { hand := ["Transcendent Archaic", "Opt", "Stab"], field := "Forest" :: "Forest" :: allColors, noLands := true } [.cast "Transcendent Archaic", .yes, .pick ["Opt", "Stab"]]
    fun r => [r.pt "Transcendent Archaic" == some (6, 6), r.has "Transcendent Archaic" .vigilance, r.handSize 0 == 5, yard r "Opt" == 1, yard r "Stab" == 1],
  p "Transcendent Archaic without drawing" { hand := ["Transcendent Archaic", "Opt", "Stab"], field := "Forest" :: "Forest" :: allColors, noLands := true } [.cast "Transcendent Archaic", .no]
    fun r => [r.handSize 0 == 2],
  p "Biblioplex Tomekeeper prepares" { hand := ["Biblioplex Tomekeeper"], field := ["Elite Interceptor", "Bear Cub"] }
    [.cast "Biblioplex Tomekeeper", .pick ["mode 0"], .pick ["Elite Interceptor"], .resolve, .cast "Rejoinder", .pick ["Bear Cub"], .no]
    fun r => [r.pt "Biblioplex Tomekeeper" == some (3, 4), r.handSize 0 == 1],
  p "Biblioplex Tomekeeper unprepares" { hand := ["Elite Interceptor", "Biblioplex Tomekeeper"] }
    [.cast "Elite Interceptor", .resolve, .cast "Biblioplex Tomekeeper", .pick ["mode 1"], .pick ["Elite Interceptor"]] fun r => [exiled r "Rejoinder" == 0, onField r "Elite Interceptor" == 1],
  p "Biblioplex Tomekeeper does nothing" { hand := ["Elite Interceptor", "Biblioplex Tomekeeper"] } [.cast "Elite Interceptor", .resolve, .cast "Biblioplex Tomekeeper", .pick []]
    fun r => [exiled r "Rejoinder" == 1, onField r "Biblioplex Tomekeeper" == 1],
  p "Diary of Dreams" { field := ["Diary of Dreams"], hand := ["Boltwave", "Boltwave"] } [.cast "Boltwave", .resolve, .cast "Boltwave", .resolve, .use "Diary of Dreams"]
    fun r => [r.counters "Diary of Dreams" pages == 2, r.handSize 0 == 1, tappedLands r == 5, r.tapped "Diary of Dreams"],
  p "Diary of Dreams without counters" { field := ["Diary of Dreams"] } [.use "Diary of Dreams"] fun r => [r.handSize 0 == 1, tappedLands r == 5],
  p "Diary of Dreams with six counters" { field := ["Diary of Dreams"], noLands := true } [.use "Diary of Dreams"] (fun r => [r.handSize 0 == 1]) (fix := withCounters "Diary of Dreams" pages 6),
  p "Mage Tower Referee" { field := ["Mage Tower Referee"], hand := ["Opt", "Boros Charm", "Cuboid Colony"] }
    [.cast "Opt", .resolve, .cast "Cuboid Colony", .resolve, .cast "Boros Charm", .pick ["mode 0"], .pick ["player 1"]] fun r => [r.pt "Mage Tower Referee" == some (4, 3)],
  p "Page, Loose Leaf" { field := ["Page, Loose Leaf"], hand := ["Page, Loose Leaf"], library := ["Forest", "Bear Cub", "Opt", "Stab"] } [.use "Page, Loose Leaf"]
    fun r => [inHand r "Opt" == 1, r.handSize 0 == 1, onTop r 1 == ["Stab"], yard r "Page, Loose Leaf" == 1, inLibrary r "Forest" == 1],
  p "Page, Loose Leaf for mana" { field := ["Page, Loose Leaf", "Forest"], hand := ["Bear Cub"], noLands := true } [.cast "Bear Cub"] fun r => [onField r "Bear Cub" == 1, r.tapped "Page, Loose Leaf"],
  p "Potioner's Trove" { field := ["Potioner's Trove"], hand := ["Opt"] } [.cast "Opt", .resolve, .use "Potioner's Trove"] fun r => [r.life 0 == 22, r.tapped "Potioner's Trove"],
  p "Potioner's Trove for mana" { field := ["Potioner's Trove"], hand := ["Boltwave"], noLands := true } [.cast "Boltwave"] fun r => [r.life 1 == 17],
  { p "Potioner's Trove without a spell" { field := ["Potioner's Trove"], hand := ["Bear Cub"] } [.cast "Bear Cub", .resolve, .use "Potioner's Trove"] fun r => [r.life 0 == 20] with unfinished := true },
  p "Strixhaven Skycoach" { hand := ["Strixhaven Skycoach"], library := ["Opt", "Island"] } [.cast "Strixhaven Skycoach", .yes, .pick ["Island"]] fun r => [inHand r "Island" == 1, r.handSize 0 == 1],
  p "Strixhaven Skycoach attacks" { field := ["Strixhaven Skycoach", "Bear Cub"] } [.use "Strixhaven Skycoach", .pick ["Bear Cub"], .resolve, .attack ["Strixhaven Skycoach"], .wait .endCombat]
    fun r => [r.life 1 == 17, r.has "Strixhaven Skycoach" .flying, r.tapped "Bear Cub"] ]

/-- A spell or creature for one mana of each color. -/
private def oneMana : Color → String
  | .white => "Healer's Hawk" | .blue => "Aegis Turtle" | .black => "Diregraf Ghoul" | .red => "Boltwave" | .green => "Studious First-Year"

private def used (r : Result) (c : Color) : Bool := onField r (oneMana c) == 1 || yard r (oneMana c) == 1

/-- A land that enters tapped unless there are two others; `basic` makes neither of its colors. -/
private def slow (land : String) (a b : Color) (basic : String) : List Test :=
  [ p s!"{land}, one other land" { field := [basic], hand := [land], noLands := true } [.play land] fun r => [r.tapped land],
    p s!"{land}, first color" { field := [basic, basic], hand := [land, oneMana a], noLands := true } [.play land, .cast (oneMana a)] fun r => [used r a, r.tapped land],
    p s!"{land}, second color" { field := [basic, basic], hand := [land, oneMana b], noLands := true } [.play land, .cast (oneMana b)] fun r => [used r b, r.tapped land] ]

/-- A land that enters tapped and can surveil. -/
private def campus (land : String) (a b : Color) : List Test :=
  [ p s!"{land} enters tapped" { hand := [land] } [.play land] fun r => [r.tapped land],
    p s!"{land}, first color" { field := [land], hand := [oneMana a], noLands := true } [.cast (oneMana a)] fun r => [used r a, r.tapped land],
    p s!"{land}, second color" { field := [land], hand := [oneMana b], noLands := true } [.cast (oneMana b)] fun r => [used r b, r.tapped land],
    p s!"{land} surveils" { field := [land], library := ["Opt"] } [.use land, .pick ["Opt"]] fun r => [yard r "Opt" == 1, r.tapped land, tappedLands r == 5] ]

private def lands1 : List Test :=
  slow "Deathcap Glade" .black .green "Island" ++ slow "Dreamroot Cascade" .green .blue "Plains" ++ slow "Shattered Sanctum" .white .black "Island" ++
  slow "Stormcarved Coast" .blue .red "Plains" ++ slow "Sundown Pass" .red .white "Island" ++
  campus "Fields of Strife" .red .white ++ campus "Forum of Amity" .white .black ++ campus "Paradox Gardens" .green .blue ++ campus "Spectacle Summit" .blue .red ++
  campus "Titan's Grave" .black .green

private def lands2 : List Test := [
  p "Great Hall of the Biblioplex, any color" { field := ["Great Hall of the Biblioplex"], hand := ["Boltwave"], noLands := true } [.cast "Boltwave"] fun r => [r.life 1 == 17, r.life 0 == 19],
  p "Great Hall of the Biblioplex, colorless" { field := ["Great Hall of the Biblioplex", "Forest"], hand := ["Bear Cub"], noLands := true } [.cast "Bear Cub"] fun r => [onField r "Bear Cub" == 1, r.life 0 == 20],
  p "Great Hall of the Biblioplex, not for a creature's color" { field := ["Great Hall of the Biblioplex"], hand := ["Aegis Turtle"], noLands := true }
    [.special "use Great Hall of the Biblioplex", .cast "Aegis Turtle", .wait .main2] (fun r => [inHand r "Aegis Turtle" == 1, r.life 0 == 19]) (fix := withoutAbility "Great Hall of the Biblioplex" 0),
  p "Great Hall of the Biblioplex becomes a creature" { field := ["Great Hall of the Biblioplex"], hand := ["Opt"] }
    [.use "Great Hall of the Biblioplex", .resolve, .use "Great Hall of the Biblioplex", .resolve, .cast "Opt"]
    fun r => [r.pt "Great Hall of the Biblioplex" == some (3, 4), hasType r "Great Hall of the Biblioplex" .wizard, landCount r == 16, tappedLands r == 11],
  p "Great Hall of the Biblioplex stays a creature" { field := ["Great Hall of the Biblioplex"] } ([.use "Great Hall of the Biblioplex"] ++ nextMain) fun r => [r.pt "Great Hall of the Biblioplex" == some (2, 4)],
  { p "Petrified Hamlet" { hand := ["Petrified Hamlet"], field := ["Titan's Grave"] } [.play "Petrified Hamlet", .pick ["Titan's Grave"], .resolve, .use "Titan's Grave"]
      fun r => [!r.tapped "Titan's Grave"] with unfinished := true },
  p "Petrified Hamlet and other names" { hand := ["Petrified Hamlet"], field := ["Titan's Grave"], library := ["Opt"] } [.play "Petrified Hamlet", .pick ["Swamp"], .resolve, .use "Titan's Grave", .pick ["Opt"]]
    fun r => [r.tapped "Titan's Grave", yard r "Opt" == 1],
  p "Petrified Hamlet gives mana" { hand := ["Petrified Hamlet", "Goldvein Pick"], field := ["Terramorphic Expanse"], noLands := true }
    [.play "Petrified Hamlet", .pick ["Terramorphic Expanse"], .resolve, .cast "Goldvein Pick"] fun r => [onField r "Goldvein Pick" == 1, r.tapped "Terramorphic Expanse", r.tapped "Petrified Hamlet"],
  p "Skycoach Waypoint" { field := ["Skycoach Waypoint", "Elite Interceptor", "Bear Cub"] } [.use "Skycoach Waypoint", .pick ["Elite Interceptor"], .resolve, .cast "Rejoinder", .pick ["Bear Cub"], .no]
    fun r => [r.tapped "Skycoach Waypoint", r.handSize 0 == 1],
  p "Skycoach Waypoint for mana" { field := ["Skycoach Waypoint", "Forest"], hand := ["Bear Cub"], noLands := true } [.cast "Bear Cub"] fun r => [onField r "Bear Cub" == 1],
  p "Terramorphic Expanse" { field := ["Terramorphic Expanse"], library := ["Titan's Grave", "Island"] } [.use "Terramorphic Expanse", .pick ["Titan's Grave", "Island"]]
    fun r => [landCount r == 16, tappedLands r == 1, yard r "Terramorphic Expanse" == 1, inLibrary r "Titan's Grave" == 1] ]

def other : List Test := colorless ++ lands1 ++ lands2 ++ rulings

end MTG.Test.SOS
