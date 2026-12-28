import MTG.Test.TMT.Gold

/-! # Scenarios for Teenage Mutant Ninja Turtles: artifacts and lands -/

namespace MTG.Test.TMT
open MTG.Cards

/-- What a player's pool holds after activating a mana ability of a permanent with this name by hand. -/
def manaFrom (r : Result) (n : String) (k : Nat) (color : String := "") : List ManaType :=
  let answer (g : Game) (q : Query) (st : Nat) : Option (List Nat) × Nat := match q with
    | .choose p .priority opts _ _ =>
      let mine := (g.env.activatable p true).filterMap fun (i, _) => if nameOf g i.key.obj == n then some i.key else none
      if st == 0 then ((mine[k]?.bind fun key => opts.findIdx? (· == .action (.activate key))).map ([·]), 1) else (some [0], 2)
    | .choose _ (.choose _) opts _ _ => ((opts.findIdx? (Choice.describe g · == color)).map ([·]), st)
    | q => (payAnswer g q, st)
  let agent : Prog.Agent Game Nat := fun g q st =>
    let (l, st) := answer g q st
    (match l with | some l => q.answer l | none => q.default, st)
  let rec go : Nat → Session → Nat → Game
    | 0, s, _ => s.game
    | fuel + 1, s, st => if st == 2 then s.game else match s.tick.run agent st with
      | (.ok s', st') => go fuel s' st'
      | _ => s.game
  ((go 20 { game := r.game } 0).player 0).mana.map (·.type)

private def other1 : List Test := [
  p "Chrome Dome" { field := ["Chrome Dome", "Buzz Bots", "Bear Cub"], theirs := ["Mechanized Ninja Cavalry"] } []
    fun r => [r.pt "Buzz Bots" == some (2, 1), r.pt "Chrome Dome" == some (1, 3), r.pt "Bear Cub" == some (2, 2), r.pt "Mechanized Ninja Cavalry" == some (1, 1)],
  p "Chrome Dome copies" { field := ["Chrome Dome", "Mechanized Ninja Cavalry"] }
    [.use "Chrome Dome", .pick ["Mechanized Ninja Cavalry"], .resolve, .attack ["Mechanized Ninja Cavalry", "Mechanized Ninja Cavalry"], .wait .endCombat]
    fun r => [r.life 1 == 16, onField r "Mechanized Ninja Cavalry" == 2, onField r "Robot" == 1, tappedLands r == 5],
  p "Chrome Dome's copy leaves" { field := ["Chrome Dome", "Mechanized Ninja Cavalry"] } [.use "Chrome Dome", .pick ["Mechanized Ninja Cavalry"], .wait .upkeep]
    fun r => [onField r "Mechanized Ninja Cavalry" == 1, onField r "Robot" == 1],
  p "Everything Pizza" { hand := ["Everything Pizza"], library := ["Opt", "Forest"] } [.cast "Everything Pizza", .pick ["Forest"]]
    fun r => [inHand r "Forest" == 1, r.handSize 0 == 1],
  p "Everything Pizza is eaten" { field := ["Everything Pizza", "Bear Cub"], theirs := ["Savannah Lions"], theirHand := ["Opt", "Stab"] }
    [.use "Everything Pizza", .pick ["player 0"], .pick ["Savannah Lions"], .pick ["Bear Cub"]]
    (fun r => [r.life 0 == 23, r.handSize 0 == 1, yard r "Opt" == 1, r.handSize 1 == 1, yard r "Savannah Lions" == 1, r.pt "Bear Cub" == some (5, 5), tappedLands r == 7, yard r "Everything Pizza" == 1]) [.pick ["Opt"]],
  p "Henchbots" { hand := ["Henchbots", "Disenchant"], theirs := ["Serra Angel"] } [.cast "Henchbots", .pick ["Serra Angel"]] (fun r => [exiled r "Serra Angel" == 1])
    (fix := tappedAtFirst "Serra Angel"),
  p "Henchbots leave" { hand := ["Henchbots", "Disenchant"], theirs := ["Serra Angel"] }
    [.cast "Henchbots", .pick ["Serra Angel"], .resolve, .cast "Disenchant", .pick ["Henchbots"]] (fun r => [controls r "Serra Angel" 1 == 1, !r.tapped "Serra Angel"])
    (fix := tappedAtFirst "Serra Angel"),
  p "Henchbots and untapped creatures" { hand := ["Henchbots"], theirs := ["Serra Angel"] } [.cast "Henchbots"] fun r => [onField r "Serra Angel" == 1],
  p "Krang, Utrom Warlord" { field := ["Mechanized Ninja Cavalry", "Bear Cub", "Goldvein Pick"], hand := ["Krang, Utrom Warlord"] } [.cast "Krang, Utrom Warlord"]
    fun r => [r.has "Mechanized Ninja Cavalry" .flying, r.has "Mechanized Ninja Cavalry" .trample, r.has "Mechanized Ninja Cavalry" .indestructible, r.has "Mechanized Ninja Cavalry" .haste, !r.has "Bear Cub" .flying, !r.has "Goldvein Pick" .flying,
      r.has "Krang, Utrom Warlord" .flying, r.has "Krang, Utrom Warlord" .indestructible, r.has "Krang, Utrom Warlord" .trample, canAttack r "Krang, Utrom Warlord", tappedLands r == 9],
  p "Omni-Cheese Pizza" { hand := ["Omni-Cheese Pizza"] } [.cast "Omni-Cheese Pizza", .resolve, .use "Omni-Cheese Pizza"]
    fun r => [r.handSize 0 == 1, r.life 0 == 23, yard r "Omni-Cheese Pizza" == 1],
  p "Omni-Cheese Pizza makes mana" { field := ["Omni-Cheese Pizza"] } []
    fun r => [manaFrom r "Omni-Cheese Pizza" 0 "white" == [.color .white], manaFrom r "Omni-Cheese Pizza" 0 "red" == [.color .red]],
  p "The Ooze" { field := ["The Ooze", "Bear Cub"], hand := ["Unsummon"], yard := ["Opt"] } (gone ++ [.use "The Ooze", .pick ["Opt"]])
    (fun r => [onField r "Mutagen" == 3, exiled r "Opt" == 1]) (fix := withCounters "Bear Cub" .p1p1 2),
  p "The Ooze and creatures without counters" { field := ["The Ooze", "Bear Cub"], hand := ["Unsummon", "Unsummon"], theirs := ["Savannah Lions"] }
    (gone ++ [.cast "Unsummon", .pick ["Savannah Lions"]]) (fun r => [onField r "Mutagen" == 0]) (fix := withCounters "Savannah Lions" .p1p1 2),
  p "Skateboard" { field := ["Mechanized Ninja Cavalry"], hand := ["Skateboard", "Bear Cub"], theirs := ["Serra Angel"] }
    [.cast "Bear Cub", .resolve, .cast "Skateboard", .pick ["Serra Angel"], .resolve, .use "Skateboard", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.tapped "Serra Angel", r.life 1 == 17, r.has "Bear Cub" .haste],
  p "Technodrome" { field := ["Technodrome", "Goldvein Pick", "Bear Cub"] } [.use "Technodrome", .pick ["Goldvein Pick"]]
    fun r => [r.tapped "Technodrome", yard r "Goldvein Pick" == 1, r.handSize 0 == 1, r.pt "Technodrome" == some (4, 4)],
  p "Technodrome is too weak" { field := ["Technodrome"], theirs := ["Bear Cub"] } [] (fun r => [!canAttack r "Technodrome", !canBlock r "Technodrome" "Bear Cub"])
    (fix := withCounters "Technodrome" .p1p1 2),
  p "Technodrome is strong enough" { field := ["Technodrome"], theirs := ["Bear Cub"] } []
    (fun r => [canAttack r "Technodrome", canBlock r "Technodrome" "Bear Cub", r.has "Technodrome" .reach, r.has "Technodrome" .trample])
    (fix := withCounters "Technodrome" .p1p1 3),
  p "Turtle Blimp" { hand := ["Turtle Blimp"] } [.cast "Turtle Blimp", .resolve, .use "Turtle Blimp", .pick ["Mutant"]]
    fun r => [r.pt "Mutant" == some (2, 2), r.tapped "Mutant", isA r "Turtle Blimp" .creature, r.pt "Turtle Blimp" == some (3, 4)],
  p "Turtle Blimp flies" { field := ["Turtle Blimp", "Bear Cub"] } [.use "Turtle Blimp", .pick ["Bear Cub"], .resolve, .attack ["Turtle Blimp"], .wait .main2]
    fun r => [r.life 1 == 17, r.has "Turtle Blimp" .flying],
  p "Turtle Van" { field := ["Turtle Van", "Bear Cub", "Savannah Lions"] }
    [.use "Turtle Van", .pick ["Bear Cub"], .resolve, .attack ["Turtle Van"], .pick ["Savannah Lions", "Bear Cub"], .wait .main2]
    fun r => [r.life 1 == 16, r.pt "Bear Cub" == some (3, 3), r.pt "Savannah Lions" == some (2, 1)],
  p "Turtle Van and a Mutant" { field := ["Turtle Van", "Slithering Cryptid"] }
    [.use "Turtle Van", .pick ["Slithering Cryptid"], .resolve, .attack ["Turtle Van"], .wait .main2]
    (fun r => [r.life 1 == 16, r.pt "Slithering Cryptid" == some (6, 7)]) (fix := withCounters "Slithering Cryptid" .p1p1 1),
  p "Weather Maker" { field := ["Weather Maker"], hand := ["Forest"] } [.play "Forest"] fun r => [r.counters "Weather Maker" (.named "charge") == 1],
  p "Weather Maker strikes" { field := ["Weather Maker"], hand := ["Forest"], theirs := ["Bear Cub"] }
    [.play "Forest", .resolve, .use "Weather Maker", .pick ["Bear Cub"]]
    (fun r => [yard r "Bear Cub" == 1, r.tapped "Weather Maker", r.counters "Weather Maker" (.named "charge") == 0])
    (fix := withCounters "Weather Maker" (.named "charge") 2),
  p "Weather Maker makes mana of any color" { field := ["Weather Maker"], hand := ["Savannah Lions"], noLands := true } [.cast "Savannah Lions"]
    fun r => [onField r "Savannah Lions" == 1, r.tapped "Weather Maker"],
  p "Weather Maker, two charge counters" { field := ["Weather Maker"] } []
    (fun r => [manaFrom r "Weather Maker" 1 == [.colorless, .colorless], manaFrom r "Weather Maker" 0 "green" == [.color .green]])
    (fix := withCounters "Weather Maker" (.named "charge") 2),
  p "Weather Maker, one charge counter" { field := ["Weather Maker"] } [] (fun r => [manaFrom r "Weather Maker" 1 == []])
    (fix := withCounters "Weather Maker" (.named "charge") 1) ]

/-- Two copies of a dual land pay for a spell of each of its colors, and it enters tapped and gives a life. -/
private def dual (n first second : String) : List Test := [
  p n { hand := [n] } [.play n] fun r => [onField r n == 1, r.tapped n, r.life 0 == 21],
  p s!"{n} makes mana" { field := [n, n], hand := [first, second], noLands := true } [.cast first, .resolve, .cast second] fun r => [inHand r first == 0, inHand r second == 0, allTapped r n] ]

private def lands : List Test := dual "Dimension X" "Savannah Lions" "Fanatical Firebrand" ++ [
  p "Escape Tunnel" { field := ["Escape Tunnel"], library := ["Opt", "Forest"] } [.use "Escape Tunnel", .pick ["Forest"]]
    fun r => [yard r "Escape Tunnel" == 1, landCount r == 16, tappedLands r == 1],
  p "Escape Tunnel, the other way" { field := ["Escape Tunnel", "Bear Cub"], theirs := ["Savannah Lions"] } [.use "Escape Tunnel" 1, .pick ["Bear Cub"]]
    fun r => [yard r "Escape Tunnel" == 1, !canBlock r "Savannah Lions" "Bear Cub"],
  p "Escape Tunnel and larger creatures" { field := ["Escape Tunnel", "Serra Angel"], library := ["Forest"] } [.use "Escape Tunnel" 1]
    (fun r => [onField r "Escape Tunnel" == 1]) |> cannot,
  p "Northampton Farm" { field := ["Northampton Farm", "Bear Cub", "Slithering Cryptid"] }
    ([.use "Northampton Farm", .pick ["Bear Cub"]] ++ nextMain ++ [.use "Northampton Farm", .pick ["Slithering Cryptid"]] ++ nextMain ++ [.use "Northampton Farm", .pick ["Slithering Cryptid"]])
    fun r => [yard r "Northampton Farm" == 1, onField r "Slithering Cryptid" == 1, onField r "Mutagen" == 1, inHand r "Bear Cub" == 1],
  p "Northampton Farm makes mana" { field := ["Northampton Farm", "Northampton Farm"], hand := ["Goldvein Pick"], noLands := true } [.cast "Goldvein Pick"]
    fun r => [onField r "Goldvein Pick" == 1],
  p "Turtle Lair" { field := ["Turtle Lair", "Turtle Lair"], hand := ["Leonardo, Cutting Edge"], noLands := true } [.cast "Leonardo, Cutting Edge"]
    fun r => [onField r "Leonardo, Cutting Edge" == 1],
  p "Turtle Lair and other spells" { field := ["Turtle Lair", "Turtle Lair"], hand := ["Bear Cub"], noLands := true } [.cast "Bear Cub"]
    fun r => [inHand r "Bear Cub" == 1],
  p "Turtle Lair, colorless" { field := ["Turtle Lair", "Turtle Lair"], hand := ["Goldvein Pick"], noLands := true } [.cast "Goldvein Pick"]
    fun r => [onField r "Goldvein Pick" == 1],
  p "Turtle Lair hides a Ninja" { field := ["Turtle Lair", "Leonardo, Cutting Edge", "Bear Cub"], theirs := ["Savannah Lions"] }
    [.use "Turtle Lair", .pick ["Leonardo, Cutting Edge"]] fun r => [!canBlock r "Savannah Lions" "Leonardo, Cutting Edge", r.tapped "Turtle Lair", tappedLands r == 4],
  p "basic lands" { field := ["Plains", "Island", "Swamp", "Mountain", "Forest"], hand := ["Savannah Lions", "Opt", "Stab", "Burst Lightning", "Cowabunga!"], theirs := ["Bear Cub"], noLands := true }
    [.cast "Savannah Lions", .resolve, .cast "Opt", .resolve, .cast "Stab", .pick ["Bear Cub"], .resolve, .cast "Burst Lightning", .no, .pick ["player 1"], .resolve, .cast "Cowabunga!"]
    fun r => [onField r "Savannah Lions" == 1, yard r "Opt" == 1, yard r "Stab" == 1, r.life 1 == 18, yard r "Cowabunga!" == 1] ] ++
  dual "Foot Headquarters" "Savannah Lions" "Dream Beavers" ++ dual "Illegitimate Business" "Dream Beavers" "Cowabunga!" ++ dual "Mutant Town" "Cowabunga!" "Opt" ++ dual "TCRI Building" "Opt" "Fanatical Firebrand"

private def otherRulings : List Test := [
  p "Ruling: Henchbots leave first" { hand := ["Henchbots"], theirs := ["Serra Angel"], theirHand := ["Unsummon"] } [.cast "Henchbots", .pick ["Serra Angel"]]
    (fun r => [onField r "Serra Angel" == 1, inHand r "Henchbots" == 1])
    [.once "Henchbots", .cast "Unsummon", .pick ["Henchbots"]] (tappedAtFirst "Serra Angel"),
  -- the counters it had before the −1/−1 counters arrived count
  -- BUG Ruling: The Ooze and −1/−1 counters
  -- p "Ruling: The Ooze and −1/−1 counters" { field := ["The Ooze", "Bear Cub"], hand := ["Blight Rot"] } [.cast "Blight Rot", .pick ["Bear Cub"]] (fun r => [onField r "Mutagen" == 2, yard r "Bear Cub" == 1]) (fix := withCounters "Bear Cub" .p1p1 2),
  p "Ruling: Technodrome keeps attacking" { field := ["Technodrome"], hand := ["Stab"] }
    [.attack ["Technodrome"], .wait .declareAttackers, .cast "Stab", .pick ["Technodrome"], .wait .endCombat] (fun r => [r.life 1 == 16])
    (fix := withCounters "Technodrome" .p1p1 3),
  -- 1 + 1 counters, and then as many again + 1
  p "Ruling: doubling and Michelangelo" { field := ["Turtle Van", "Slithering Cryptid", "Michelangelo, Weirdness to 11"] }
    [.use "Turtle Van", .pick ["Slithering Cryptid"], .resolve, .attack ["Turtle Van"], .wait .main2] fun r => [r.pt "Slithering Cryptid" == some (7, 8)],
  p "Ruling: Escape Tunnel's creature grows too early" { field := ["Escape Tunnel", "Bear Cub"], hand := ["Giant Growth"], theirs := ["Savannah Lions"] }
    [.use "Escape Tunnel" 1, .pick ["Bear Cub"], .cast "Giant Growth", .pick ["Bear Cub"]] fun r => [canBlock r "Savannah Lions" "Bear Cub", yard r "Escape Tunnel" == 1],
  p "Ruling: Escape Tunnel's creature grows later" { field := ["Escape Tunnel", "Bear Cub"], hand := ["Giant Growth"], theirs := ["Savannah Lions"] }
    [.use "Escape Tunnel" 1, .pick ["Bear Cub"], .resolve, .cast "Giant Growth", .pick ["Bear Cub"]] fun r => [!canBlock r "Savannah Lions" "Bear Cub"],
  p "Ruling: Escape Tunnel is too late for a blocked creature" { field := ["Escape Tunnel", "Bear Cub"], theirs := ["Gleaming Barrier"] }
    [.attack ["Bear Cub"], .wait .declareBlockers, .use "Escape Tunnel" 1, .pick ["Bear Cub"], .wait .main2] (fun r => [r.life 1 == 20])
    [.block [("Gleaming Barrier", "Bear Cub")]],
  p "Ruling: Northampton Farm and a token" { field := ["Bear Cub", "Northampton Farm"], hand := ["Release the Dogs"] }
    ([.cast "Release the Dogs", .resolve, .use "Northampton Farm", .pick ["Dog"]] ++ nextMain ++ [.use "Northampton Farm" 1])
    fun r => [onField r "Dog" == 3, yard r "Northampton Farm" == 1, r.handSize 0 == 2],
  p "Ruling: Turtle Lair is too late for a blocked creature" { field := ["Turtle Lair", "Leonardo, Cutting Edge"], theirs := ["Gleaming Barrier"] }
    [.attack ["Leonardo, Cutting Edge"], .wait .declareBlockers, .use "Turtle Lair", .pick ["Leonardo, Cutting Edge"], .wait .main2]
    (fun r => [r.life 1 == 20, r.life 0 == 21]) [.block [("Gleaming Barrier", "Leonardo, Cutting Edge")]] ]

def other : List Test := other1 ++ lands ++ otherRulings

end MTG.Test.TMT
