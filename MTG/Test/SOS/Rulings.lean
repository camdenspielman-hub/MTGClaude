import MTG.Test.SOS.White

/-! # Awkward cases from the official rulings on Secrets of Strixhaven -/

namespace MTG.Test.SOS
open MTG.Cards

private def allColors : List String := ["Plains", "Island", "Swamp", "Mountain", "Forest"]
private def isPrepared (r : Result) (n : String) : Bool :=
  (r.named .battlefield n).any fun o => (r.game.obj o).designations.contains "prepared"
/-- Several kinds of counters at once. -/
private def withKinds (n : String) (l : List (CounterKind × Nat)) (g : Game) : Game :=
  g.battlefield.foldl (init := g) fun g o => if (g.obj o).card.name == n then g.modifyObj o fun ob => { ob with counters := l } else g

private def prepared : List Test := [
  p "Ruling: prepared only once at a time" { hand := ["Elite Interceptor"], field := ["Skycoach Waypoint"] }
    [.cast "Elite Interceptor", .resolve, .use "Skycoach Waypoint", .pick ["Elite Interceptor"]] fun r => [exiled r "Rejoinder" == 1, isPrepared r "Elite Interceptor"],
  p "Ruling: without a prepare spell there's nothing to prepare" { field := ["Skycoach Waypoint", "Bear Cub"] } [.use "Skycoach Waypoint", .pick ["Bear Cub"]]
    fun r => [!isPrepared r "Bear Cub", r.game.exile.isEmpty],
  p "Ruling: a preparation card is only a creature card" { hand := ["Flow State", "Zealous Lorecaster"], yard := ["Emeritus of Ideation", "Boltwave"], library := ["Opt", "Stab", "Forest"] }
    [.cast "Flow State", .pick ["Opt"], .resolve, .cast "Zealous Lorecaster", .pick ["Emeritus of Ideation", "Boltwave"]]
    fun r => [r.handSize 0 == 2, inHand r "Opt" == 1, inHand r "Boltwave" == 1, yard r "Emeritus of Ideation" == 1],
  p "Ruling: the prepare spell goes when the creature goes" { hand := ["Elite Interceptor", "Unsummon"] }
    [.cast "Elite Interceptor", .resolve, .cast "Unsummon", .pick ["Elite Interceptor"]] fun r => [exiled r "Rejoinder" == 0, inHand r "Elite Interceptor" == 1],
  p "Ruling: a prepare spell on the stack outlasts its creature" { hand := ["Elite Interceptor"], theirs := ["Bear Cub"], theirHand := ["Stab"] }
    [.cast "Elite Interceptor", .resolve, .cast "Rejoinder", .pick ["Bear Cub"], .yes, .pick ["tap"]]
    (fun r => [yard r "Elite Interceptor" == 1, r.tapped "Bear Cub", r.handSize 0 == 1]) [.once "Elite Interceptor", .cast "Stab", .pick ["Elite Interceptor"]],
  p "Ruling: a prepare spell without a legal target" { hand := ["Honorbound Page"], field := ["Bear Cub"], theirHand := ["Stab"] }
    [.cast "Honorbound Page", .resolve, .cast "Forum's Favor", .pick ["Bear Cub"]]
    (fun r => [yard r "Bear Cub" == 1, exiled r "Forum's Favor" == 0, !isPrepared r "Honorbound Page"]) [.once "Honorbound Page", .cast "Stab", .pick ["Bear Cub"]],
  { p "Ruling: a preparation card can't be cast as its prepare spell" { hand := ["Emeritus of Ideation"], field := ["Island"], noLands := true } [.cast "Ancestral Recall", .pick ["player 0"]]
      fun r => [r.handSize 0 ≤ 3, onField r "Emeritus of Ideation" == 0] with unfinished := true },
  p "Ruling: prepared without abilities" { hand := ["Elite Interceptor", "Witness Protection"], field := ["Bear Cub"] }
    [.cast "Elite Interceptor", .resolve, .cast "Witness Protection", .pick ["Elite Interceptor"], .resolve, .cast "Rejoinder", .pick ["Bear Cub"], .no]
    fun r => [r.handSize 0 == 1, exiled r "Rejoinder" == 0],
  p "Ruling: prepared and no longer a creature" { hand := ["Elite Interceptor", "Imprisoned in the Moon"], field := ["Bear Cub"] }
    [.cast "Elite Interceptor", .resolve, .cast "Imprisoned in the Moon", .pick ["Elite Interceptor"], .resolve, .cast "Rejoinder", .pick ["Bear Cub"], .no]
    fun r => [r.handSize 0 == 1, landCount r == 16],
  -- being prepared isn't copied, but the prepare spell is
  p "Ruling: a copy of a prepared creature" { hand := ["Electroduplicate"], field := ["Encouraging Aviator"] }
    [.attack ["Encouraging Aviator"], .wait .main2, .cast "Electroduplicate", .pick ["Encouraging Aviator"]]
    fun r => [onField r "Encouraging Aviator" == 2, exiled r "Jump" == 1, ((r.named .battlefield "Encouraging Aviator").filter fun o => (r.game.obj o).designations.contains "prepared").length == 1],
  p "Ruling: a copy that enters prepared" { hand := ["Echocasting Symposium"], field := ["Elite Interceptor", "Bear Cub"] }
    [.cast "Echocasting Symposium", .pick ["player 0"], .pick ["Elite Interceptor"], .resolve, .cast "Rejoinder", .pick ["Bear Cub"], .no]
    fun r => [onField r "Elite Interceptor" == 2, r.handSize 0 == 1],
  p "Ruling: a copy can be prepared later" { hand := ["Echocasting Symposium", "Dig Site Inventory"], field := ["Kirol, Attentive First-Year", "Encouraging Aviator"] }
    ([.cast "Echocasting Symposium", .pick ["player 0"], .pick ["Encouraging Aviator"]] ++ nextMain ++ [.no, .attack ["Encouraging Aviator", "Encouraging Aviator"], .resolve, .wait .endCombat])
    fun r => [onField r "Encouraging Aviator" == 2, exiled r "Jump" == 2],
  p "Ruling: whoever controls the creature casts its prepare spell" { hand := ["Involuntary Employment"], field := ["Eager Glyphmage"], theirHand := ["Skycoach Conductor"] }
    [.once "Skycoach Conductor", .cast "Involuntary Employment", .pick ["Skycoach Conductor"], .resolve, .cast "All Aboard", .pick ["Eager Glyphmage"]]
    (fun r => [r.count .battlefield "Skycoach Conductor" (some 0) == 1, onField r "Inkling" == 1, onField r "Eager Glyphmage" == 1]) [.cast "Skycoach Conductor"],
  p "Ruling: a prepare spell isn't a card" { hand := ["Elite Interceptor"], field := ["Ennis, Debate Moderator"] } [.cast "Elite Interceptor", .resolve, .wait .endStep, .resolve]
    fun r => [exiled r "Rejoinder" == 1, r.pt "Ennis, Debate Moderator" == some (1, 1)],
  p "Ruling: casting a prepare spell is casting a sorcery" { hand := ["Campus Composer"], field := ["Expressive Firedancer"] } [.cast "Campus Composer", .resolve, .cast "Aqueous Aria"]
    fun r => [r.pt "Expressive Firedancer" == some (3, 3), r.has "Expressive Firedancer" .doubleStrike],
  p "Ruling: the prepare spell can be countered" { hand := ["Emeritus of Ideation"], theirHand := ["Cancel"] } [.cast "Emeritus of Ideation", .resolve, .cast "Ancestral Recall", .pick ["player 0"]]
    (fun r => [r.handSize 0 == 0, exiled r "Ancestral Recall" == 0, yard r "Ancestral Recall" == 0, !isPrepared r "Emeritus of Ideation"]) [.once "Emeritus of Ideation", .cast "Cancel", .pick ["Ancestral Recall"]],
  p "Ruling: Emeritus of Conflict's own prepare spell is the third" { field := ["Emeritus of Conflict", "Skycoach Waypoint"], hand := ["Opt", "Opt"] }
    [.use "Skycoach Waypoint", .pick ["Emeritus of Conflict"], .resolve, .cast "Opt", .resolve, .cast "Opt", .resolve, .cast "Lightning Bolt", .pick ["player 1"]]
    fun r => [r.life 1 == 17, exiled r "Lightning Bolt" == 1],
  p "Ruling: Emeritus of Conflict counts itself" { hand := ["Opt", "Emeritus of Conflict", "Opt"] } [.cast "Opt", .resolve, .cast "Emeritus of Conflict", .resolve, .cast "Opt"]
    fun r => [exiled r "Lightning Bolt" == 1],
  p "Ruling: Emeritus of Conflict as the third spell" { hand := ["Opt", "Emeritus of Conflict", "Opt", "Opt"] }
    [.cast "Opt", .resolve, .cast "Opt", .resolve, .cast "Emeritus of Conflict", .resolve, .cast "Opt"] fun r => [exiled r "Lightning Bolt" == 0],
  p "Ruling: Biblioplex Tomekeeper and a prepared creature" { hand := ["Elite Interceptor", "Biblioplex Tomekeeper"] }
    [.cast "Elite Interceptor", .resolve, .cast "Biblioplex Tomekeeper", .pick ["mode 0"], .pick ["Elite Interceptor"]] fun r => [exiled r "Rejoinder" == 1],
  p "Ruling: Biblioplex Tomekeeper and an unprepared creature" { field := ["Elite Interceptor"], hand := ["Biblioplex Tomekeeper"] }
    [.cast "Biblioplex Tomekeeper", .pick ["mode 1"], .pick ["Elite Interceptor"]] fun r => [exiled r "Rejoinder" == 0, !isPrepared r "Elite Interceptor"] ]

private def spending : List Test := [
  /-
  -- BUG a copy was cast with no colors of mana
  p "Ruling: a copy was cast with no colors of mana" { hand := ["Together as One"], field := "Forest" :: allColors ++ ["Aziza, Mage Tower Captain", "Bear Cub", "Savannah Lions"], noLands := true }
    [.cast "Together as One", .pick ["player 0"], .pick ["player 1"], .yes, .pick ["Aziza, Mage Tower Captain", "Bear Cub", "Savannah Lions"]]
    fun r => [r.tapped "Bear Cub", r.handSize 0 == 5, r.life 1 == 15, r.life 0 == 25],
  p "Ruling: a copy of a creature spell with converge" { hand := ["Rancorous Archaic", "Choreographed Sparks"], field := allColors ++ ["Mountain", "Mountain"], noLands := true }
    [.cast "Rancorous Archaic", .cast "Choreographed Sparks", .pick ["mode 1"], .pick ["Rancorous Archaic"]]
    fun r => [((r.named .battlefield "Rancorous Archaic").filterMap fun o => (r.game.env.chars o).power).mergeSort == [2, 7]],
  -/
  p "Ruling: converge without paying mana" { field := ["Zaffai and the Tempests"], hand := ["Snarl Song"] } [.cast "Snarl Song" 1] fun r => [onField r "Fractal" == 0, r.life 0 == 20, tappedLands r == 0],
  p "Ruling: mana spent on a flashback cost" { field := ["Thunderdrum Soloist"], yard := ["Tome Blast"], theirs := ["Bear Cub"] } [.cast "Tome Blast", .pick ["Bear Cub"]]
    fun r => [r.life 1 == 17, yard r "Bear Cub" == 1],
  p "Ruling: mana spent on X" { field := ["Thunderdrum Soloist"], hand := ["Procrastinate"], theirs := ["Bear Cub"] } [.cast "Procrastinate", .num 4, .pick ["Bear Cub"]]
    fun r => [r.life 1 == 17, r.counters "Bear Cub" .stun == 8],
  p "Ruling: a free spell and what was spent" { field := ["Thunderdrum Soloist", "Zaffai and the Tempests", "Tester of the Tangential"], hand := ["Muse's Encouragement"] } [.cast "Muse's Encouragement" 1]
    fun r => [r.life 1 == 19, r.pt "Tester of the Tangential" == some (1, 1)],
  p "Ruling: free spells with X" { field := ["Zaffai and the Tempests"], hand := ["Mathemagics"] } [.cast "Mathemagics" 1, .pick ["player 0"]] fun r => [r.handSize 0 == 1, tappedLands r == 0],
  p "Ruling: Zaffai and the Tempests only in your turn" { field := ["Zaffai and the Tempests"], hand := ["Opt"], noLands := true } [.wait .endStep, .wait .upkeep, .cast "Opt" 1]
    fun r => [r.game.active == 0, r.game.turn == 7],
  p "Ruling: converge and a creature that wasn't cast" { hand := ["Daydream", "Rancorous Archaic"] } [.cast "Rancorous Archaic", .resolve, .cast "Daydream", .pick ["Rancorous Archaic"]]
    fun r => [r.pt "Rancorous Archaic" == some (3, 3)],
  p "Ruling: Slumbering Trudge that wasn't cast" { hand := ["Daydream"], field := ["Slumbering Trudge"] } [.cast "Daydream", .pick ["Slumbering Trudge"]]
    fun r => [r.pt "Slumbering Trudge" == some (7, 7), r.tapped "Slumbering Trudge", r.counters "Slumbering Trudge" .stun == 3],
  p "Ruling: increment compares again" { field := ["Tester of the Tangential"], hand := ["Bear Cub", "Giant Growth"] } [.cast "Bear Cub", .cast "Giant Growth", .pick ["Tester of the Tangential"]]
    fun r => [r.counters "Tester of the Tangential" .p1p1 == 0, r.pt "Tester of the Tangential" == some (4, 4)],
  -- one mana is more than the power of a 0/2, but not than either number of a 1/2
  p "Ruling: increment asks for more than one of the two numbers" { field := ["Pensive Professor", "Tester of the Tangential"], hand := ["Opt", "Opt"] } [.cast "Opt", .resolve, .cast "Opt"]
    fun r => [r.pt "Pensive Professor" == some (1, 3), r.pt "Tester of the Tangential" == some (1, 1)],
  p "Ruling: increment with a countered spell" { field := ["Tester of the Tangential"], hand := ["Bear Cub"], theirHand := ["Cancel"] } [.cast "Bear Cub"]
    (fun r => [yard r "Bear Cub" == 1, r.pt "Tester of the Tangential" == some (2, 2)]) [.cast "Cancel", .pick ["Bear Cub"]],
  p "Ruling: Magmablood Archaic and a countered spell" { field := ["Magmablood Archaic"], hand := ["Boros Charm"], theirHand := ["Cancel"] } [.cast "Boros Charm", .pick ["mode 0"], .pick ["player 1"]]
    (fun r => [r.life 1 == 20, r.pt "Magmablood Archaic" == some (4, 2)]) [.cast "Cancel", .pick ["Boros Charm"]],
  p "Ruling: Geometer's Arthropod and a countered spell" { field := ["Geometer's Arthropod"], hand := ["Traumatic Critique"], theirHand := ["Cancel"], library := ["Opt", "Stab", "Forest"] }
    [.cast "Traumatic Critique", .num 2, .pick ["player 1"], .pick ["Stab"]] (fun r => [inHand r "Stab" == 1, r.handSize 0 == 1, r.life 1 == 20, onTop r 1 == ["Forest"]]) [.cast "Cancel", .pick ["Traumatic Critique"]],
  p "Ruling: Wildgrowth Archaic is gone before the creature enters" { field := "Wildgrowth Archaic" :: only ["Forest"] 2, hand := ["Bear Cub"], theirs := ["Swamp"], theirHand := ["Stab"], noLands := true }
    [.cast "Bear Cub"] (fun r => [yard r "Wildgrowth Archaic" == 1, r.pt "Bear Cub" == some (3, 3)]) [.cast "Stab", .pick ["Wildgrowth Archaic"]]
    (withCounters "Wildgrowth Archaic" .p1p1 2) ]

private def targeting : List Test := [
  p "Ruling: repartee and a countered spell" { field := ["Lecturing Scornmage"], hand := ["Stab"], theirs := ["Bear Cub"], theirHand := ["Cancel"] } [.cast "Stab", .pick ["Bear Cub"]]
    (fun r => [onField r "Bear Cub" == 1, r.pt "Lecturing Scornmage" == some (2, 2)]) [.cast "Cancel", .pick ["Stab"]],
  -- "creature" means a permanent, neither a card in a graveyard nor a spell (109.2)
  p "Ruling: repartee and creature cards" { field := ["Lecturing Scornmage"], hand := ["Zombify", "Essence Scatter"], yard := ["Bear Cub"], theirHand := ["Elementalist Adept"] }
    [.cast "Zombify", .pick ["Bear Cub"], .resolve, .cast "Essence Scatter", .pick ["Elementalist Adept"]]
    (fun r => [onField r "Bear Cub" == 1, yard r "Elementalist Adept" == 1, r.pt "Lecturing Scornmage" == some (1, 1)]) [.wait .beginCombat, .cast "Elementalist Adept"],
  p "Ruling: repartee triggers once for two targets" { field := ["Informed Inkwright", "Bear Cub"], theirs := ["Swab Goblin"], hand := ["Run Away Together"] }
    [.cast "Run Away Together", .pick ["Bear Cub"], .pick ["Swab Goblin"]] fun r => [onField r "Inkling" == 1, inHand r "Bear Cub" == 1, inHand r "Swab Goblin" 1 == 1],
  p "Ruling: repartee and a creature that has left" { field := ["Lecturing Scornmage", "Bear Cub"], hand := ["Giant Growth"], theirHand := ["Hero's Downfall"] } [.cast "Giant Growth", .pick ["Bear Cub"]]
    (fun r => [yard r "Bear Cub" == 1, r.pt "Lecturing Scornmage" == some (2, 2)]) [.cast "Hero's Downfall", .pick ["Bear Cub"]],
  p "Ruling: copies aren't cast" { field := ["Silverquill, the Disputant", "Melancholic Poet", "Bear Cub"], hand := ["Interjection"] }
    [.cast "Interjection", .yes, .pick ["Melancholic Poet"], .pick ["Bear Cub"], .pick ["Silverquill, the Disputant"]]
    fun r => [r.pt "Melancholic Poet" == some (4, 4), r.pt "Silverquill, the Disputant" == some (6, 6), r.life 1 == 19, r.life 0 == 21],
  p "Ruling: Erode without its target" { hand := ["Erode"], theirs := ["Bear Cub"], theirHand := ["Unsummon"], theirLibrary := ["Forest"] } [.cast "Erode", .pick ["Bear Cub"]]
    (fun r => [landCount r 1 == 15, inHand r "Bear Cub" 1 == 1]) [.cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Harsh Annotation without its target" { hand := ["Harsh Annotation"], theirs := ["Bear Cub"], theirHand := ["Unsummon"] } [.cast "Harsh Annotation", .pick ["Bear Cub"]]
    (fun r => [onField r "Inkling" == 0]) [.cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Rapier Wit without its target" { hand := ["Rapier Wit"], theirs := ["Bear Cub"], theirHand := ["Unsummon"] } [.cast "Rapier Wit", .pick ["Bear Cub"]]
    (fun r => [r.handSize 0 == 0]) [.cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Foolish Fate without its target" { hand := ["Moment of Triumph", "Foolish Fate"], field := ["Savannah Lions"], theirs := ["Bear Cub"], theirHand := ["Unsummon"] }
    [.cast "Moment of Triumph", .pick ["Savannah Lions"], .resolve, .wait .main2, .cast "Foolish Fate", .pick ["Bear Cub"]]
    (fun r => [r.life 1 == 20, r.life 0 == 22, yard r "Foolish Fate" == 1]) [.wait .main2, .cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Oracle's Restoration without its target" { hand := ["Oracle's Restoration"], field := ["Bear Cub"], theirHand := ["Unsummon"] } [.cast "Oracle's Restoration", .pick ["Bear Cub"]]
    (fun r => [r.life 0 == 20, r.handSize 0 == 1]) [.cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Heated Argument without its target" { hand := ["Heated Argument"], yard := ["Opt"], theirs := ["Bear Cub"], theirHand := ["Unsummon"] } [.cast "Heated Argument", .pick ["Bear Cub"]]
    (fun r => [yard r "Opt" == 1, r.life 1 == 20]) [.cast "Unsummon", .pick ["Bear Cub"]],
  -- "up to one" was chosen and is gone, so nothing else happens either
  p "Ruling: Impractical Joke without its target" { hand := ["Impractical Joke", "Slagstorm"], theirs := ["Crystal Barricade", "Bear Cub", "Swab Goblin"], theirHand := ["Unsummon"] }
    [.cast "Impractical Joke", .pick ["Bear Cub"], .resolve, .cast "Slagstorm", .pick ["mode 0"]] (fun r => [onField r "Swab Goblin" == 1]) [.cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Stress Dream without its target" { hand := ["Stress Dream"], theirs := ["Bear Cub"], theirHand := ["Unsummon"] } [.cast "Stress Dream", .pick ["Bear Cub"]]
    (fun r => [r.handSize 0 == 0]) [.cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Proctor's Gaze without a target" { hand := ["Proctor's Gaze"], field := ["Bear Cub"], library := ["Island"] } [.cast "Proctor's Gaze", .pick [], .pick ["Island"]] fun r => [landCount r == 16, onField r "Bear Cub" == 1],
  p "Ruling: Pull from the Grave when one card is gone" { hand := ["Pull from the Grave"], yard := ["Bear Cub", "Savannah Lions"], theirs := ["Sundering Archaic"] }
    [.cast "Pull from the Grave", .pick ["Bear Cub", "Savannah Lions"]] (fun r => [inHand r "Savannah Lions" == 1, inLibrary r "Bear Cub" == 1, r.life 0 == 22]) [.use "Sundering Archaic", .pick ["Bear Cub"]],
  p "Ruling: Pull from the Grave when every card is gone" { hand := ["Pull from the Grave"], yard := ["Bear Cub"], theirs := ["Sundering Archaic"] } [.cast "Pull from the Grave", .pick ["Bear Cub"]]
    (fun r => [r.handSize 0 == 0, inLibrary r "Bear Cub" == 1, r.life 0 == 20]) [.use "Sundering Archaic", .pick ["Bear Cub"]],
  p "Ruling: Glorious Decay when the card is gone" { hand := ["Glorious Decay"], theirYard := ["Opt"], theirs := ["Sundering Archaic"] } [.cast "Glorious Decay", .pick ["mode 2"], .pick ["Opt"]]
    (fun r => [r.handSize 0 == 0, exiled r "Opt" == 0]) [.use "Sundering Archaic", .pick ["Opt"]],
  p "Ruling: Moment of Reckoning when a target is gone" { hand := ["Moment of Reckoning"], yard := ["Serra Angel"], theirs := ["Bear Cub"], theirHand := ["Unsummon"] }
    [.cast "Moment of Reckoning", .pick ["mode 0"], .pick ["mode 1"], .pick [], .pick ["Bear Cub"], .pick ["Serra Angel"]]
    (fun r => [onField r "Serra Angel" == 1, inHand r "Bear Cub" 1 == 1]) [.cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Tenured Concocter is targeted twice at once" { field := ["Tenured Concocter"], theirHand := ["Vibrant Outburst"] } [.yes]
    (fun r => [r.handSize 0 == 1, damageOn r "Tenured Concocter" == [3], r.tapped "Tenured Concocter"]) [.cast "Vibrant Outburst", .pick ["Tenured Concocter"], .pick ["Tenured Concocter"]],
  { p "Ruling: Cauldron of Essence can't return its own sacrifice" { field := ["Cauldron of Essence", "Savannah Lions"] } [.use "Cauldron of Essence", .wait .upkeep]
    (fun r => [onField r "Savannah Lions" == 1, !r.tapped "Cauldron of Essence"]) with unfinished := true } ]

private def paradigmAndFlashback : List Test := [
  p "Ruling: paradigm asks again each turn" { hand := ["Germination Practicum"], field := ["Bear Cub"] } ([.cast "Germination Practicum"] ++ nextMain ++ [.no, .resolve] ++ nextMain ++ [.yes])
    fun r => [r.pt "Bear Cub" == some (6, 6), r.game.turn == 9, exiled r "Germination Practicum" == 1],
  p "Ruling: a second spell with paradigm" { hand := ["Decorum Dissertation", "Decorum Dissertation"], field := ["Swamp"] }
    ([.cast "Decorum Dissertation", .pick ["player 1"], .resolve, .cast "Decorum Dissertation", .pick ["player 1"]] ++ nextMain ++ [.yes, .pick ["player 1"], .resolve])
    fun r => [r.life 1 == 14, exiled r "Decorum Dissertation" == 2],
  p "Ruling: a countered spell with paradigm" { hand := ["Germination Practicum"], field := ["Bear Cub"], theirHand := ["Cancel"] } ([.cast "Germination Practicum"] ++ nextMain ++ [.resolve])
    (fun r => [r.pt "Bear Cub" == some (2, 2), yard r "Germination Practicum" == 1]) [.cast "Cancel", .pick ["Germination Practicum"]],
  -- the first to resolve is the copy; the card itself is exiled all the same, and there is one trigger a turn
  p "Ruling: a copy of a spell with paradigm" { hand := ["Germination Practicum"], field := ["Aziza, Mage Tower Captain", "Bear Cub", "Savannah Lions"] }
    ([.cast "Germination Practicum", .yes, .pick ["Aziza, Mage Tower Captain", "Bear Cub", "Savannah Lions"]] ++ nextMain ++ [.yes, .no, .resolve])
    fun r => [r.counters "Bear Cub" .p1p1 == 6, exiled r "Germination Practicum" == 1],
  p "Ruling: casting the copy counts as casting a spell" { hand := ["Germination Practicum"], field := ["Tackle Artist"] } ([.cast "Germination Practicum"] ++ nextMain ++ [.yes])
    fun r => [r.counters "Tackle Artist" .p1p1 == 7],
  p "Ruling: a countered spell with flashback" { yard := ["Tome Blast"], theirHand := ["Cancel"] } [.cast "Tome Blast", .pick ["player 1"]]
    (fun r => [r.life 1 == 20, exiled r "Tome Blast" == 1]) [.cast "Cancel", .pick ["Tome Blast"]],
  p "Ruling: Flashback and X" { hand := ["Flashback"], yard := ["Procrastinate"], theirs := ["Bear Cub"] } [.cast "Flashback", .pick ["Procrastinate"], .resolve, .cast "Procrastinate", .num 3, .pick ["Bear Cub"]]
    fun r => [r.counters "Bear Cub" .stun == 6, tappedLands r == 5, exiled r "Procrastinate" == 1],
  p "Ruling: Flashback and a kicker" { hand := ["Flashback"], yard := ["Burst Lightning"] } [.cast "Flashback", .pick ["Burst Lightning"], .resolve, .cast "Burst Lightning", .yes, .pick ["player 1"]]
    fun r => [r.life 1 == 16, tappedLands r == 6, exiled r "Burst Lightning" == 1],
  p "Ruling: Flashback on a card that has flashback" { hand := ["Flashback"], yard := ["Tome Blast"] } [.cast "Flashback", .pick ["Tome Blast"], .resolve, .cast "Tome Blast" 1, .pick ["player 1"]]
    fun r => [r.life 1 == 18, tappedLands r == 3, exiled r "Tome Blast" == 1],
  p "Ruling: Group Project taps new creatures" { hand := ["Bear Cub", "Savannah Lions"], field := ["Swab Goblin"], yard := ["Group Project"] }
    [.cast "Bear Cub", .resolve, .cast "Savannah Lions", .resolve, .cast "Group Project", .pick ["Bear Cub", "Savannah Lions", "Swab Goblin"]] fun r => [onField r "Spirit" == 1, r.tapped "Bear Cub"],
  p "Ruling: several cards leave the graveyard at once" { field := ["Spirit Mascot", "Ark of Hunger", "Garrison Excavator"], hand := ["Macabre Waltz", "Opt"], yard := ["Bear Cub", "Savannah Lions"] }
    [.cast "Macabre Waltz", .pick ["Bear Cub", "Savannah Lions"], .pick ["Opt"]] fun r => [r.counters "Spirit Mascot" .p1p1 == 1, r.life 1 == 19, onField r "Spirit" == 1],
  p "Ruling: a card that is milled doesn't leave the graveyard" { field := ["Spirit Mascot", "Tablet of Discovery"], hand := ["Banishing Betrayal"], library := ["Opt"], theirs := ["Bear Cub"] }
    [.cast "Banishing Betrayal", .pick ["Bear Cub"], .pick ["Opt"]] fun r => [yard r "Opt" == 1, r.counters "Spirit Mascot" .p1p1 == 0],
  p "Ruling: miracle with the first of several cards" { field := ["Lorehold, the Historian"], hand := ["Quick Study"], library := ["Boltwave", "Boltwave", "Forest"] } [.cast "Quick Study", .yes, .pick ["Boltwave"]]
    fun r => [r.life 1 == 17, inHand r "Boltwave" == 1, tappedLands r == 5],
  p "Ruling: miracle isn't used" { field := ["Lorehold, the Historian"], hand := ["Quick Study"], library := ["Boltwave", "Forest"] } [.cast "Quick Study", .no]
    fun r => [r.life 1 == 20, inHand r "Boltwave" == 1, r.handSize 0 == 2] ]

private def copying : List Test := [
  p "Ruling: a copy of a spell that was countered" { field := ["Aziza, Mage Tower Captain", "Bear Cub", "Savannah Lions"], hand := ["Boltwave"], theirHand := ["Cancel"] }
    [.cast "Boltwave", .yes, .pick ["Aziza, Mage Tower Captain", "Bear Cub", "Savannah Lions"]] (fun r => [r.life 1 == 17, yard r "Boltwave" == 1]) [.cast "Cancel", .pick ["Boltwave"]],
  p "Ruling: Striking Palette and a spell without targets" { hand := ["Quick Study", "Bear Cub"], field := ["Pigment Wrangler", "Skycoach Waypoint"] }
    [.use "Skycoach Waypoint", .pick ["Pigment Wrangler"], .resolve, .cast "Striking Palette", .resolve, .cast "Bear Cub", .resolve, .cast "Quick Study"] fun r => [r.handSize 0 == 4, onField r "Bear Cub" == 1],
  p "Ruling: the token from a creature spell wasn't cast" { hand := ["Choreographed Sparks", "Eager Glyphmage"], field := ["Spiritcall Enthusiast"] }
    [.cast "Eager Glyphmage", .cast "Choreographed Sparks", .pick ["mode 1"], .pick ["Eager Glyphmage"]] fun r => [onField r "Eager Glyphmage" == 2, onField r "Inkling" == 2, exiled r "Scrollboost" == 1],
  p "Ruling: a token copy and its enters ability" { hand := ["Echocasting Symposium"], field := ["Eager Glyphmage"] } [.cast "Echocasting Symposium", .pick ["player 0"], .pick ["Eager Glyphmage"]]
    (fun r => [((r.named .battlefield "Eager Glyphmage").map fun o => ((r.game.obj o).counter .p1p1, (r.game.obj o).tapped)).contains (0, false), onField r "Eager Glyphmage" == 2, onField r "Inkling" == 1])
    (fix := fun g => withCounters "Eager Glyphmage" .p1p1 2 (tappedAtFirst "Eager Glyphmage" g)),
  p "Ruling: Applied Geometry and something that enters with counters" { hand := ["Applied Geometry"], field := ["Slumbering Trudge"] } [.cast "Applied Geometry", .pick ["Slumbering Trudge"]]
    fun r => [((r.named .battlefield "Slumbering Trudge").map fun o => ((r.game.obj o).counter .stun, (r.game.obj o).counter .p1p1, (r.game.obj o).tapped, (r.game.env.chars o).power)) == [(0, 0, false, some 6), (3, 6, true, some 6)] ||
      ((r.named .battlefield "Slumbering Trudge").map fun o => ((r.game.obj o).counter .stun, (r.game.obj o).counter .p1p1, (r.game.obj o).tapped, (r.game.env.chars o).power)) == [(3, 6, true, some 6), (0, 0, false, some 6)]],
  p "Ruling: Applied Geometry copies a land" { hand := ["Applied Geometry"] } [.cast "Applied Geometry", .pick ["Forest"]]
    fun r => [landCount r == 16, ((r.named .battlefield "Forest" (some 0)).filter fun o => (r.game.env.chars o).isCreature && (r.game.env.chars o).power == some 6).length == 1],
  p "Ruling: Applied Geometry copies a token" { hand := ["Applied Geometry", "Goblin Glasswright"] }
    [.cast "Goblin Glasswright", .resolve, .cast "Craft with Pride", .resolve, .cast "Applied Geometry", .pick ["Treasure"]] fun r => [onField r "Treasure" == 2, hasType r "Treasure" .fractal],
  p "Ruling: Colorstorm Stallion's token copies itself" { field := "Colorstorm Stallion" :: only ["Island"] 10, hand := ["Muse's Encouragement", "Muse's Encouragement"], noLands := true }
    [.cast "Muse's Encouragement", .resolve, .cast "Muse's Encouragement"] fun r => [onField r "Colorstorm Stallion" == 4],
  p "Ruling: storm counts every spell cast" { field := ["Prismari, the Inspiration"], hand := ["Boltwave", "Boltwave"], theirHand := ["Opt"] }
    [.wait .main2, .cast "Boltwave", .resolve, .cast "Boltwave"] (fun r => [r.life 1 == 5]) [.cast "Opt", .pick []],
  /-
  -- BUG storm copies when the spell is countered
  p "Ruling: storm copies when the spell is countered" { field := ["Prismari, the Inspiration"], hand := ["Opt", "Boltwave"], theirHand := ["Cancel"] } [.cast "Opt", .pick [], .resolve, .wait .main2, .cast "Boltwave"]
    (fun r => [r.life 1 == 17, yard r "Boltwave" == 1]) [.wait .main2, .cast "Cancel", .pick ["Boltwave"]],
  -/
  p "Ruling: cascade when the spell is countered" { hand := ["Quandrix, the Proof"], library := ["Forest", "Bear Cub"], theirHand := ["Cancel"] } [.cast "Quandrix, the Proof", .yes]
    (fun r => [onField r "Bear Cub" == 1, yard r "Quandrix, the Proof" == 1]) [.cast "Cancel", .pick ["Quandrix, the Proof"]],
  p "Ruling: Improvisation Capstone and X" { hand := ["Improvisation Capstone"], library := ["Mathemagics", "Quick Study", "Boltwave"] } [.cast "Improvisation Capstone", .pick ["Mathemagics"], .pick ["player 0"]]
    fun r => [r.handSize 0 == 1, inHand r "Boltwave" == 1, exiled r "Quick Study" == 1] ]

private def timing : List Test := [
  p "Ruling: Mana Sculpt late in the turn" { hand := ["Mana Sculpt", "Heraldic Banner"], field := "Elementalist Adept" :: only ["Island"] 3, theirs := only ["Island"] 3, theirHand := ["Quick Study"], noLands := true }
    ([.wait .main2, .cast "Mana Sculpt", .pick ["Quick Study"]] ++ nextMain ++ [.resolve, .cast "Heraldic Banner", .pick ["blue"]])
    (fun r => [r.game.turn == 7, onField r "Heraldic Banner" == 1, tappedLands r == 0]) [.wait .main2, .cast "Quick Study"],
  p "Ruling: Fractal Anomaly counts once" { hand := ["Quick Study", "Fractal Anomaly", "Opt"] } [.cast "Quick Study", .resolve, .cast "Fractal Anomaly", .resolve, .cast "Opt"] fun r => [r.pt "Fractal" == some (2, 2)],
  p "Ruling: Joined Researchers checks again" { field := ["Joined Researchers"], hand := ["Quick Study"], theirHand := ["Opt", "Opt"] } [.wait .endStep, .cast "Quick Study", .resolve]
    fun r => [exiled r "Secret Rendezvous" == 0, r.handSize 0 == 2],
  p "Ruling: Arnyn, Deathbloom Botanist sees what the creature was" { field := ["Arnyn, Deathbloom Botanist", "Bear Cub"], hand := ["Stab"] } [.cast "Stab", .pick ["Bear Cub"]]
    fun r => [yard r "Bear Cub" == 1, r.life 1 == 18, r.life 0 == 22],
  p "Ruling: Arnyn, Deathbloom Botanist and a creature that was bigger" { field := ["Arnyn, Deathbloom Botanist", "Savannah Lions"], hand := ["Giant Growth", "Hero's Downfall"] }
    [.cast "Giant Growth", .pick ["Savannah Lions"], .resolve, .cast "Hero's Downfall", .pick ["Savannah Lions"]] fun r => [yard r "Savannah Lions" == 1, r.life 1 == 20],
  p "Ruling: Poisoner's Apprentice checks when it resolves" { hand := ["Poisoner's Apprentice", "Moment of Triumph"], field := ["Bear Cub"], theirs := ["Serra Angel"] }
    [.cast "Poisoner's Apprentice", .pick ["Serra Angel"], .once "Poisoner's Apprentice", .cast "Moment of Triumph", .pick ["Bear Cub"]] fun r => [yard r "Serra Angel" == 1],
  p "Ruling: Lumaret's Favor checks when its ability resolves" { field := ["Bear Cub", "Savannah Lions"], hand := ["Lumaret's Favor", "Moment of Triumph"] }
    [.cast "Lumaret's Favor", .pick ["Bear Cub"], .cast "Moment of Triumph", .pick ["Savannah Lions"], .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (6, 10), r.pt "Savannah Lions" == some (4, 3)],
  p "Ruling: Tragedy Feaster checks when it resolves" { field := ["Tragedy Feaster"], hand := ["Moment of Triumph"] } [.wait .endStep, .cast "Moment of Triumph", .pick ["Tragedy Feaster"], .resolve]
    fun r => [landCount r == 15, onField r "Tragedy Feaster" == 1, r.life 0 == 22],
  p "Ruling: Archaic's Agony and damage marked before" { hand := ["Duel Tactics", "Archaic's Agony"], field := only ["Mountain"] 5 ++ ["Island"], theirs := ["Bear Cub"], library := ["Opt", "Stab"], noLands := true }
    [.cast "Duel Tactics", .pick ["Bear Cub"], .resolve, .cast "Archaic's Agony", .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1, exiled r "Opt" == 1, exiled r "Stab" == 0],
  p "Ruling: Reanimate and a creature with X" { field := ["Grave Researcher", "Skycoach Waypoint"], theirYard := ["Slumbering Trudge"] } [.use "Skycoach Waypoint", .pick ["Grave Researcher"], .resolve, .cast "Reanimate", .pick ["Slumbering Trudge"]]
    fun r => [r.life 0 == 19, r.tapped "Slumbering Trudge", r.counters "Slumbering Trudge" .stun == 3],
  p "Ruling: Ambitious Augmenter had several kinds of counters" { field := ["Ambitious Augmenter"], hand := ["Hero's Downfall"] } [.cast "Hero's Downfall", .pick ["Ambitious Augmenter"]]
    (fun r => [r.counters "Fractal" .p1p1 == 2, r.counters "Fractal" .stun == 1, r.counters "Fractal" (.keyword .flying) == 1]) (fix := withKinds "Ambitious Augmenter" [(.p1p1, 2), (.stun, 1), (.keyword .flying, 1)]),
  p "Ruling: Ambitious Augmenter had only other counters" { field := ["Ambitious Augmenter", "Spiritcall Enthusiast"], theirHand := ["Hero's Downfall"] } []
    (fun r => [yard r "Ambitious Augmenter" == 1, onField r "Fractal" == 0, exiled r "Scrollboost" == 1]) [.cast "Hero's Downfall", .pick ["Ambitious Augmenter"]] (withCounters "Ambitious Augmenter" .stun 1),
  p "Ruling: Scolding Administrator passes on every kind of counter" { field := ["Scolding Administrator"], theirs := ["Bear Cub"], hand := ["Day of Judgment", "Resolute Reinforcements"] }
    [.cast "Day of Judgment", .pick []] (fun r => [yard r "Scolding Administrator" == 1, yard r "Bear Cub" == 1]) (fix := withKinds "Scolding Administrator" [(.p1p1, 1), (.stun, 1)]),
  p "Ruling: Scolding Administrator's stun counter" { field := ["Scolding Administrator"], theirs := ["Bear Cub"], theirHand := ["Hero's Downfall"] } [.pick ["Bear Cub"]]
    (fun r => [r.counters "Bear Cub" .p1p1 == 1, r.counters "Bear Cub" .stun == 1]) [.cast "Hero's Downfall", .pick ["Scolding Administrator"]] (withKinds "Scolding Administrator" [(.p1p1, 1), (.stun, 1)]),
  p "Ruling: Cauldron of Essence leaves with your creatures" { field := ["Cauldron of Essence", "Bear Cub", "Savannah Lions"], hand := ["Vicious Rivalry"], theirs := ["Swab Goblin"] } [.cast "Vicious Rivalry", .num 3]
    fun r => [yard r "Cauldron of Essence" == 1, r.life 0 == 19, r.life 1 == 18],
  p "Ruling: Colossus of the Blood Age without a discard" { field := ["Colossus of the Blood Age"], hand := ["Stroke of Midnight", "Opt"] } [.cast "Stroke of Midnight", .pick ["Colossus of the Blood Age"], .pick []]
    fun r => [r.handSize 0 == 2, inHand r "Opt" == 1],
  p "Ruling: Embrace the Paradox after playing a land" { hand := ["Embrace the Paradox", "Swamp"], library := ["Island"] } [.play "Swamp", .cast "Embrace the Paradox", .pick ["Island"]]
    fun r => [landCount r == 17, r.handSize 0 == 2],
  p "Ruling: Resonating Lute and a smaller hand" { field := ["Resonating Lute"], hand := only ["Boltwave"] 5 ++ ["Opt", "Opt"], library := ["Forest", "Forest"] } [.use "Resonating Lute", .cast "Opt", .pick []]
    fun r => [r.handSize 0 == 8],
  p "Ruling: Wilt in the Heat later in the turn" { hand := ["Wilt in the Heat", "Stab"], field := ["Fractal Mascot"] } [.cast "Wilt in the Heat", .pick ["Fractal Mascot"], .resolve, .cast "Stab", .pick ["Fractal Mascot"]]
    fun r => [exiled r "Fractal Mascot" == 1, yard r "Fractal Mascot" == 0],
  p "Ruling: The Dawning Archaic's spell is countered" { field := ["The Dawning Archaic"], yard := ["Boltwave"], theirHand := ["Cancel"] } [.attack ["The Dawning Archaic"], .pick ["Boltwave"], .pick ["Boltwave"], .wait .endCombat]
    (fun r => [r.life 1 == 13, exiled r "Boltwave" == 1, yard r "Cancel" == 1]) [.wait .declareAttackers, .cast "Cancel", .pick ["Boltwave"]],
  p "Ruling: Quandrix Charm after another effect" { hand := ["Fractalize", "Quandrix Charm"], field := ["Bear Cub"] } [.cast "Fractalize", .num 1, .pick ["Bear Cub"], .resolve, .cast "Quandrix Charm", .pick ["mode 2"], .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (5, 5), hasType r "Bear Cub" .fractal],
  p "Ruling: Suspend Aggression on a token" { hand := ["Suspend Aggression"], field := ["Emeritus of Truce"], theirs := ["Bear Cub"], library := ["Opt"] } [.cast "Suspend Aggression", .pick ["Bear Cub"]]
    (fun r => [exiled r "Bear Cub" == 1, exiled r "Opt" == 1]),
  p "Ruling: Daydream and a token" { hand := ["Daydream", "Dragon Fodder"] } [.cast "Dragon Fodder", .resolve, .cast "Daydream", .pick ["Goblin"]] fun r => [onField r "Goblin" == 1, r.pt "Goblin" == some (1, 1)],
  p "Ruling: Killian's Confidence triggers once" { yard := ["Killian's Confidence"], field := ["Bear Cub", "Savannah Lions"] } [.attack ["Bear Cub", "Savannah Lions"], .wait .combatDamage, .yes, .wait .main2]
    (fun r => [inHand r "Killian's Confidence" == 1, tappedLands r == 1]),
  p "Ruling: Great Hall of the Biblioplex as a new creature" { hand := ["Great Hall of the Biblioplex", "Boltwave"], field := only ["Forest"] 5, noLands := true }
    [.play "Great Hall of the Biblioplex", .use "Great Hall of the Biblioplex", .resolve, .cast "Boltwave", .wait .main2] fun r => [r.pt "Great Hall of the Biblioplex" == some (2, 4), r.life 1 == 20, inHand r "Boltwave" == 1],
  p "Ruling: Petrified Hamlet and mana abilities" { hand := ["Petrified Hamlet", "Diregraf Ghoul"], field := ["Titan's Grave"], noLands := true } [.play "Petrified Hamlet", .pick ["Titan's Grave"], .resolve, .cast "Diregraf Ghoul"]
    fun r => [onField r "Diregraf Ghoul" == 1, r.tapped "Titan's Grave"] ]

def rulings : List Test := prepared ++ spending ++ targeting ++ paradigmAndFlashback ++ copying ++ timing

end MTG.Test.SOS
