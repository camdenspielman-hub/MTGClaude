import MTG.Test.LorwynRulings

/-! # Scenarios for Teenage Mutant Ninja Turtles: white cards -/

namespace MTG.Test.TMT
open MTG.Cards

/-- Attack with this creature; when nothing has blocked it, return it to cast a card from hand for its sneak cost. -/
def sneakIn (n : String) (attacker := "Bear Cub") : List Say := [.attack [attacker], .wait .declareBlockers, .cast n 1]

/-- The script contains something that must not be possible. -/
def cannot (t : Test) : Test := { t with unfinished := true }

/-- Cards that a player owns outside the game. -/
def besides (ns : List String) (g : Game) : Game := ns.foldl (init := g) fun g n => g.addOutside 0 (c n)

/-- How many permanents with this name a player controls. -/
def controls (r : Result) (n : String) (p : PlayerId := 0) : Nat := r.count .battlefield n (some p)

/-- Could something with this name be declared as an attacker, if it were its controller's turn? -/
def canAttack (r : Result) (n : String) : Bool :=
  let e := r.game.env
  (r.named .battlefield n).any fun o => e.canAttack (e.controller o) o

def allTapped (r : Result) (n : String) : Bool := (r.named .battlefield n).all fun o => (r.game.obj o).tapped

private def white1 : List Test := [
  p "Action News Crew" { field := ["Action News Crew"] } [.attack ["Action News Crew"], .wait .main2] fun r => [r.life 1 == 18, !r.tapped "Action News Crew"],
  p "Action News Crew from hand" { field := ["Bear Cub", "Savannah Lions"], hand := ["Action News Crew"], theirs := ["Serra Angel"] } [.use "Action News Crew"]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Savannah Lions" == some (3, 2), r.pt "Serra Angel" == some (4, 4), r.handSize 0 == 1,
      yard r "Action News Crew" == 1, tappedLands r == 6],
  p "Agent Bishop, Man in Black" { field := ["Agent Bishop, Man in Black", "Bear Cub", "Savannah Lions"] }
    [.wait .beginCombat, .pick ["Bear Cub", "Savannah Lions"], .wait .main2]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Savannah Lions" == some (3, 2), r.pt "Agent Bishop, Man in Black" == some (1, 2)],
  p "Agent Bishop chooses nobody" { field := ["Agent Bishop, Man in Black", "Bear Cub"] } [.pick [], .wait .main2]
    fun r => [r.pt "Bear Cub" == some (2, 2), r.pt "Agent Bishop, Man in Black" == some (1, 2)],
  p "Agent Bishop rests in the other turn" { field := ["Bear Cub"], theirs := ["Agent Bishop, Man in Black"] } [.wait .main2]
    fun r => [r.asked.isEmpty, r.pt "Bear Cub" == some (2, 2)],
  p "April O'Neil, Kunoichi Trainee" { hand := ["April O'Neil, Kunoichi Trainee"], library := ["Opt", "Stab", "Unsummon"],
                                       theirs := ["Bear Cub", "Serra Angel", "Rapacious Dragon"] }
    [.cast "April O'Neil, Kunoichi Trainee", .pick ["Opt", "Stab"]]
    fun r => [onTop r 1 == ["Unsummon"], canBlock r "Bear Cub" "April O'Neil, Kunoichi Trainee", !canBlock r "Serra Angel" "April O'Neil, Kunoichi Trainee",
      !canBlock r "Rapacious Dragon" "April O'Neil, Kunoichi Trainee"],
  p "Dimensional Exile" { hand := ["Dimensional Exile"], theirs := ["Serra Angel"] } [.cast "Dimensional Exile", .pick ["Plains"], .pick ["Serra Angel"]]
    fun r => [exiled r "Serra Angel" == 1, onField r "Dimensional Exile" == 1],
  p "Dimensional Exile leaves" { hand := ["Dimensional Exile", "Disenchant"], theirs := ["Serra Angel"] }
    [.cast "Dimensional Exile", .pick ["Plains"], .pick ["Serra Angel"], .resolve, .cast "Disenchant", .pick ["Dimensional Exile"]]
    fun r => [controls r "Serra Angel" 1 == 1, yard r "Dimensional Exile" == 1],
  cannot <| p "Dimensional Exile needs a basic land" { field := ["Azorius Guildgate", "Azorius Guildgate"], hand := ["Dimensional Exile"], theirs := ["Serra Angel"], noLands := true }
    [.cast "Dimensional Exile"] fun r => [inHand r "Dimensional Exile" == 1],
  p "East Wind Avatar" { field := ["East Wind Avatar"], hand := ["Bear Cub", "Savannah Lions"] } [.cast "Bear Cub", .resolve, .cast "Savannah Lions"]
    fun r => [r.pt "East Wind Avatar" == some (4, 4), r.has "East Wind Avatar" .flying, r.has "East Wind Avatar" .vigilance],
  p "East Wind Avatar and somebody else's creature" { field := ["East Wind Avatar"], theirHand := ["Bear Cub"] } []
    (fun r => [onField r "Bear Cub" == 1, r.pt "East Wind Avatar" == some (2, 4)])
    [.cast "Bear Cub"],
  p "East Wind Avatar doesn't notice itself" { hand := ["East Wind Avatar"] } [.cast "East Wind Avatar"] fun r => [r.pt "East Wind Avatar" == some (2, 4)],
  p "Featherbrained Filcher" { field := ["Featherbrained Filcher"], hand := ["Unsummon"] } [.cast "Unsummon", .pick ["Featherbrained Filcher"]]
    fun r => [onField r "Food" == 1, inHand r "Featherbrained Filcher" == 1],
  p "Grounded for Life" { hand := ["Grounded for Life"], theirs := ["Serra Angel"] } [.cast "Grounded for Life", .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, tappedLands r == 5],
  p "Grounded for Life on a tapped creature" { hand := ["Grounded for Life"], theirs := ["Serra Angel"] } [.cast "Grounded for Life", .pick ["Serra Angel"]]
    (fun r => [yard r "Serra Angel" == 1, tappedLands r == 2]) (fix := tappedAtFirst "Serra Angel"),
  p "Hamato Guardian Stance" { field := ["Bear Cub"], hand := ["Hamato Guardian Stance"], library := ["Opt", "Stab"] }
    [.cast "Hamato Guardian Stance", .pick ["Bear Cub"], .pick ["Opt"]] fun r => [r.pt "Bear Cub" == some (3, 5), r.has "Bear Cub" .flying, onTop r 1 == ["Stab"]],
  p "High-Flying Ace" { field := ["High-Flying Ace", "Bear Cub"] } [.use "High-Flying Ace", .pick ["Bear Cub"]] fun r => [r.has "Bear Cub" .flying, tappedLands r == 4],
  cannot <| p "High-Flying Ace needs somebody without flying" { field := ["High-Flying Ace"], theirs := ["Serra Angel"] } [.use "High-Flying Ace"]
    fun r => [tappedLands r == 0],
  p "High-Flying Ace, only as a sorcery" { field := ["High-Flying Ace", "Bear Cub"] }
    [.attack ["Bear Cub"], .wait .declareAttackers, .use "High-Flying Ace", .pick ["Bear Cub"]] fun r => [r.life 1 == 18, r.game.step == .main2],
  p "Jennika, Bad Apple Big Sister" { hand := ["Jennika, Bad Apple Big Sister"] } [.cast "Jennika, Bad Apple Big Sister"]
    fun r => [r.pt "Mutant" == some (2, 2), onField r "Jennika, Bad Apple Big Sister" == 1],
  p "Jennika, plainscycling" { hand := ["Jennika, Bad Apple Big Sister"], library := ["Opt", "Island", "Plains"] }
    [.use "Jennika, Bad Apple Big Sister", .pick ["Plains"]]
    fun r => [inHand r "Plains" == 1, yard r "Jennika, Bad Apple Big Sister" == 1, tappedLands r == 2],
  p "Koya, Death from Above" { hand := ["Koya, Death from Above"], theirs := ["Serra Angel"] } [.cast "Koya, Death from Above", .pick ["Serra Angel"], .no]
    fun r => [controls r "Serra Angel" 1 == 1, r.game.step == .endStep, r.pt "Koya, Death from Above" == some (2, 1)],
  p "Koya, paid" { hand := ["Koya, Death from Above"], theirs := ["Serra Angel"] } [.cast "Koya, Death from Above", .pick ["Serra Angel"], .yes]
    fun r => [exiled r "Serra Angel" == 1, r.game.step == .endStep, tappedLands r == 7],
  p "The Last Ronin's Technique" { hand := ["The Last Ronin's Technique"] } [.cast "The Last Ronin's Technique"]
    fun r => [onField r "Ninja Turtle Spirit" == 3, !r.tapped "Ninja Turtle Spirit", r.pt "Ninja Turtle Spirit" == some (1, 1)],
  p "The Last Ronin's Technique, sneaking" { field := ["Bear Cub"], hand := ["The Last Ronin's Technique"] } (sneakIn "The Last Ronin's Technique" ++ [.wait .endCombat])
    fun r => [onField r "Ninja Turtle Spirit" == 3, allTapped r "Ninja Turtle Spirit", r.life 1 == 17, inHand r "Bear Cub" == 1, tappedLands r == 2],
  p "Leader's Talent" { field := ["Leader's Talent", "Bear Cub", "Savannah Lions"] } [.attack ["Bear Cub", "Savannah Lions"], .pick ["Savannah Lions"], .wait .main2]
    fun r => [r.pt "Savannah Lions" == some (3, 2), r.pt "Bear Cub" == some (2, 2), r.life 1 == 15],
  p "Leader's Talent, level 2" { field := ["Leader's Talent", "Bear Cub", "Savannah Lions"], hand := ["Unsummon", "Unsummon"] }
    [.use "Leader's Talent", .resolve, .cast "Unsummon", .pick ["Savannah Lions"], .resolve, .cast "Unsummon", .pick ["Bear Cub"]]
    (fun r => [inHand r "Bear Cub" == 1, inHand r "Savannah Lions" == 1, r.life 0 == 22]) (fix := withCounters "Bear Cub" .m1m1 1),
  p "Leader's Talent, level 3" { field := ["Leader's Talent", "Bear Cub"], hand := ["Opt"], theirs := ["Serra Angel"] }
    [.use "Leader's Talent", .resolve, .use "Leader's Talent", .resolve, .cast "Opt"]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Serra Angel" == some (4, 4), tappedLands r == 8] ]

private def white2 : List Test := [
  p "Leonardo, Big Brother" { field := ["Leonardo, Big Brother", "Bear Cub", "Savannah Lions"], theirs := ["Serra Angel"] } []
    fun r => [r.pt "Leonardo, Big Brother" == some (3, 3)],
  p "Leonardo, Big Brother, sneaking" { field := ["Bear Cub", "Savannah Lions"], hand := ["Leonardo, Big Brother"] }
    [.attack ["Bear Cub", "Savannah Lions"], .wait .declareBlockers, .cast "Leonardo, Big Brother" 1, .pick ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 16, r.tapped "Leonardo, Big Brother", inHand r "Bear Cub" == 1, r.pt "Leonardo, Big Brother" == some (2, 3), tappedLands r == 1],
  p "Leonardo, Cutting Edge" { field := ["Leonardo, Cutting Edge"] } [.attack ["Leonardo, Cutting Edge"], .wait .main2]
    fun r => [r.life 0 == 21, r.life 1 == 19, r.pt "Leonardo, Cutting Edge" == some (2, 2)],
  p "Leonardo, Cutting Edge, sneaking" { field := ["Bear Cub"], hand := ["Leonardo, Cutting Edge"] } (sneakIn "Leonardo, Cutting Edge" ++ [.wait .main2])
    fun r => [r.life 0 == 21, r.life 1 == 19, r.pt "Leonardo, Cutting Edge" == some (2, 2), r.tapped "Leonardo, Cutting Edge"],
  p "Leonardo, Leader in Blue" { field := ["Bear Cub"], hand := ["Leonardo, Leader in Blue"] }
    [.cast "Leonardo, Leader in Blue", .resolve, .use "Leonardo, Leader in Blue"]
    fun r => [r.pt "Bear Cub" == some (2, 2), r.has "Leonardo, Leader in Blue" .firstStrike, tappedLands r == 3],
  p "Leonardo, Leader in Blue, sneaking" { field := ["Bear Cub", "Savannah Lions"], hand := ["Leonardo, Leader in Blue"] }
    [.attack ["Bear Cub", "Savannah Lions"], .wait .declareBlockers, .cast "Leonardo, Leader in Blue" 1, .pick ["Bear Cub"], .wait .endCombat]
    fun r => [r.pt "Savannah Lions" == some (4, 1), r.life 1 == 12, tappedLands r == 5],
  p "Leonardo, Sewer Samurai" { field := ["Leonardo, Sewer Samurai"] } [.attack ["Leonardo, Sewer Samurai"], .wait .main2] fun r => [r.life 1 == 14],
  p "Leonardo, Sewer Samurai lets the small ones return" { field := ["Leonardo, Sewer Samurai"], yard := ["Savannah Lions"], hand := ["Stab"] }
    [.cast "Savannah Lions", .resolve, .cast "Stab", .pick ["Savannah Lions"]]
    fun r => [exiled r "Savannah Lions" == 1, yard r "Savannah Lions" == 0, tappedLands r == 2],
  cannot <| p "Leonardo, Sewer Samurai, too large" { field := ["Leonardo, Sewer Samurai"], yard := ["Bear Cub"] } [.cast "Bear Cub"] fun r => [yard r "Bear Cub" == 1],
  cannot <| p "Leonardo, Sewer Samurai, not somebody else's" { field := ["Leonardo, Sewer Samurai"], theirYard := ["Savannah Lions"] } [.cast "Savannah Lions"]
    fun r => [yard r "Savannah Lions" == 1],
  p "Leonardo, Sewer Samurai, in your turn only" { field := ["Leonardo, Sewer Samurai"], yard := ["Elementalist Adept"] } (theirMain ++ [.cast "Elementalist Adept"])
    fun r => [r.game.turn == 7, r.counters "Elementalist Adept" .finality == 1],
  p "Leonardo's Technique" { hand := ["Leonardo's Technique"], yard := ["Bear Cub", "Savannah Lions", "Serra Angel"], theirYard := ["Bear Cub"] }
    [.cast "Leonardo's Technique", .pick ["Bear Cub", "Savannah Lions"]]
    fun r => [controls r "Bear Cub" == 1, onField r "Savannah Lions" == 1, yard r "Serra Angel" == 1],
  p "Leonardo's Technique for one, sneaking" { field := ["Bear Cub"], hand := ["Leonardo's Technique"], yard := ["Savannah Lions"] }
    (sneakIn "Leonardo's Technique" ++ [.pick ["Savannah Lions"], .wait .endCombat])
    fun r => [onField r "Savannah Lions" == 1, !r.tapped "Savannah Lions", r.life 1 == 20, tappedLands r == 2],
  cannot <| p "Leonardo's Technique needs a target" { hand := ["Leonardo's Technique"], yard := ["Serra Angel"] } [.cast "Leonardo's Technique"]
    fun r => [inHand r "Leonardo's Technique" == 1],
  p "Lita, Little Orphan Amphibian" { field := ["Lita, Little Orphan Amphibian"], hand := ["Bear Cub", "Savannah Lions", "Healer's Hawk"], library := ["Opt", "Stab"] }
    [.cast "Bear Cub", .pick ["mode 0"], .resolve, .cast "Savannah Lions", .pick ["mode 1"], .resolve, .cast "Healer's Hawk", .pick ["Opt"]]
    fun r => [r.pt "Lita, Little Orphan Amphibian" == some (3, 2), onField r "Food" == 1, onTop r 1 == ["Stab"]],
  p "Lita, not the same again" { field := ["Lita, Little Orphan Amphibian"], hand := ["Bear Cub", "Savannah Lions"] }
    [.cast "Bear Cub", .pick ["mode 0"], .resolve, .cast "Savannah Lions", .pick ["mode 0", "mode 1"]]
    fun r => [r.pt "Lita, Little Orphan Amphibian" == some (3, 2), onField r "Food" == 1],
  p "Lita, a new turn" { field := ["Lita, Little Orphan Amphibian"], hand := ["Bear Cub", "Savannah Lions"] }
    ([.cast "Bear Cub", .pick ["mode 0"]] ++ nextMain ++ [.cast "Savannah Lions", .pick ["mode 0"]]) fun r => [r.pt "Lita, Little Orphan Amphibian" == some (4, 3)],
  p "Mighty Mutanimals" { hand := ["Mighty Mutanimals"] } [.cast "Mighty Mutanimals", .pick ["Mighty Mutanimals"]]
    fun r => [r.pt "Mighty Mutanimals" == some (3, 2), r.pt "Mutant" == some (2, 2)],
  p "Prehistoric Pet" { field := ["Prehistoric Pet"], theirs := ["Bear Cub", "Healer's Hawk"] } []
    fun r => [!canBlock r "Bear Cub" "Prehistoric Pet", canBlock r "Healer's Hawk" "Prehistoric Pet"],
  p "Prehistoric Pet, grown" { field := ["Prehistoric Pet"], hand := ["Giant Growth"], theirs := ["Serra Angel"] } [.cast "Giant Growth", .pick ["Prehistoric Pet"]]
    fun r => [canBlock r "Serra Angel" "Prehistoric Pet"],
  p "Prehistoric Pet returns somebody" { field := ["Prehistoric Pet", "Bear Cub"], theirs := ["Serra Angel"] } [.use "Prehistoric Pet", .pick ["Bear Cub"]]
    fun r => [inHand r "Bear Cub" == 1, r.tapped "Prehistoric Pet"],
  cannot <| p "Prehistoric Pet, only another" { field := ["Prehistoric Pet"], theirs := ["Serra Angel"] } [.use "Prehistoric Pet"] fun r => [!r.tapped "Prehistoric Pet"],
  p "Prehistoric Pet, in your turn only" { field := ["Prehistoric Pet", "Bear Cub"] } (theirMain ++ [.use "Prehistoric Pet", .pick ["Bear Cub"]])
    fun r => [r.game.turn == 7, inHand r "Bear Cub" == 1],
  p "Quintessential Katana" { field := ["Quintessential Katana"], hand := ["Prehistoric Pet"] } [.cast "Prehistoric Pet", .yes]
    fun r => [r.pt "Prehistoric Pet" == some (2, 3)],
  p "Quintessential Katana isn't for everybody" { field := ["Quintessential Katana"], hand := ["Bear Cub"] } [.cast "Bear Cub"]
    fun r => [r.asked.isEmpty, r.pt "Bear Cub" == some (2, 2)],
  p "Quintessential Katana in combat" { field := ["Quintessential Katana", "Bear Cub"] }
    [.use "Quintessential Katana", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 17, r.life 0 == 22, !r.tapped "Bear Cub"],
  p "Quintessential Katana, blocked" { field := ["Quintessential Katana", "Bear Cub"], theirs := ["Gleaming Barrier"] }
    [.use "Quintessential Katana", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat] (fun r => [r.life 1 == 20, r.life 0 == 22, !r.tapped "Bear Cub"])
    [.block [("Gleaming Barrier", "Bear Cub")]],
  p "Sally Pride, Lioness Leader" { field := ["Bear Cub"], hand := ["Release the Dogs", "Sally Pride, Lioness Leader"], theirs := ["Serra Angel"] }
    [.cast "Release the Dogs", .resolve, .cast "Sally Pride, Lioness Leader"] fun r => [onField r "Dog" == 4, onField r "Mutant" == 2, r.pt "Mutant" == some (2, 2)],
  p "Sally Pride attacks" { field := ["Sally Pride, Lioness Leader", "Bear Cub"], theirs := ["Serra Angel"] } [.attack ["Sally Pride, Lioness Leader"], .wait .main2]
    fun r => [r.life 1 == 17, r.pt "Bear Cub" == some (3, 3), r.pt "Sally Pride, Lioness Leader" == some (3, 5), r.pt "Serra Angel" == some (4, 4)],
  p "Triceraton Commander" { hand := ["Triceraton Commander"] } [.cast "Triceraton Commander", .num 3]
    fun r => [onField r "Dinosaur Soldier" == 3, r.pt "Dinosaur Soldier" == some (2, 2), tappedLands r == 8],
  p "Triceraton Commander attacks" { field := ["Triceraton Commander", "Prehistoric Pet", "Bear Cub"] }
    [.attack ["Triceraton Commander", "Prehistoric Pet"], .wait .endCombat]
    fun r => [r.life 1 == 16, r.pt "Prehistoric Pet" == some (2, 3), r.has "Prehistoric Pet" .flying, r.pt "Triceraton Commander" == some (2, 2), !r.has "Bear Cub" .flying],
  p "Turncoat Kunoichi" { hand := ["Turncoat Kunoichi", "Unsummon"], theirs := ["Serra Angel"] }
    [.cast "Turncoat Kunoichi", .pick ["Serra Angel"], .resolve, .cast "Unsummon", .pick ["Turncoat Kunoichi"]] fun r => [controls r "Serra Angel" 1 == 1],
  p "Turncoat Kunoichi, sneaking" { field := ["Bear Cub"], hand := ["Turncoat Kunoichi", "Unsummon"], theirs := ["Serra Angel"] }
    (sneakIn "Turncoat Kunoichi" ++ [.pick ["Serra Angel"], .wait .main2, .cast "Unsummon", .pick ["Turncoat Kunoichi"]])
    fun r => [exiled r "Serra Angel" == 1, inHand r "Turncoat Kunoichi" == 1, r.life 1 == 17],
  p "Turtles Forever, library only" { hand := ["Turtles Forever"], library := ["Opt", "Sally Pride, Lioness Leader", "Super Shredder", "Koya, Death from Above", "Leonardo, Big Brother"] }
    [.cast "Turtles Forever", .pick ["Leonardo, Big Brother"], .pick ["Super Shredder"], .pick ["Koya, Death from Above"], .pick ["Sally Pride, Lioness Leader"]]
    (fun r => [inHand r "Leonardo, Big Brother" == 1, inHand r "Super Shredder" == 1, inLibrary r "Koya, Death from Above" == 1, inLibrary r "Sally Pride, Lioness Leader" == 1, r.handSize 0 == 2])
    [.pick ["Super Shredder", "Leonardo, Big Brother"]],
  p "Turtles Forever finds nothing" { hand := ["Turtles Forever"], library := ["Sally Pride, Lioness Leader", "Super Shredder", "Koya, Death from Above", "Leonardo, Big Brother"] }
    [.cast "Turtles Forever", .pick []] fun r => [r.handSize 0 == 0, inLibrary r "Super Shredder" == 1],
  -- BUG Turtles Forever
  -- p "Turtles Forever" { hand := ["Turtles Forever"], library := ["Opt", "Sally Pride, Lioness Leader", "Super Shredder", "Koya, Death from Above", "Bear Cub"] }
  --   [.cast "Turtles Forever", .pick ["Leonardo, Big Brother"], .pick ["Super Shredder"], .pick ["Koya, Death from Above"], .pick ["Sally Pride, Lioness Leader"]]
  --   (fun r => [inHand r "Leonardo, Big Brother" == 1, inHand r "Super Shredder" == 1, inLibrary r "Koya, Death from Above" == 1, inLibrary r "Sally Pride, Lioness Leader" == 1, r.handSize 0 == 2])
  --   [.pick ["Super Shredder", "Leonardo, Big Brother"]] (besides ["Leonardo, Big Brother"]),
  -- BUG Turtles Forever, outside only
  -- p "Turtles Forever, outside only" { hand := ["Turtles Forever"] }
  --   [.cast "Turtles Forever", .pick ["Leonardo, Big Brother"], .pick ["Super Shredder"], .pick ["Koya, Death from Above"], .pick ["Sally Pride, Lioness Leader"]]
  --   (fun r => [inHand r "Leonardo, Big Brother" == 1, inHand r "Super Shredder" == 1, inLibrary r "Koya, Death from Above" == 1, inLibrary r "Sally Pride, Lioness Leader" == 1])
  --   [.pick ["Super Shredder", "Leonardo, Big Brother"]] (besides ["Leonardo, Big Brother", "Super Shredder", "Koya, Death from Above", "Sally Pride, Lioness Leader"]),
  p "Turtles Forever with only three names" { hand := ["Turtles Forever"], library := ["Super Shredder", "Super Shredder", "Koya, Death from Above", "Bear Cub"] }
    [.cast "Turtles Forever"]
    (fun r => [r.handSize 0 == 0, inLibrary r "Super Shredder" == 2, yard r "Turtles Forever" == 1]) (fix := besides ["Leonardo, Big Brother"]),
  p "Uneasy Alliance" { hand := ["Uneasy Alliance"], field := ["Bear Cub"], theirs := ["Serra Angel"] } [.cast "Uneasy Alliance", .pick ["Serra Angel"]]
    fun r => [!canBlock r "Serra Angel" "Bear Cub", !canAttack r "Serra Angel"],
  p "Uneasy Alliance ends" { hand := ["Uneasy Alliance"], theirs := ["Serra Angel"] } [.cast "Uneasy Alliance", .pick ["Serra Angel"], .resolve, .use "Uneasy Alliance"]
    fun r => [exiled r "Serra Angel" == 1, yard r "Uneasy Alliance" == 1, r.pt "Ninja" == some (1, 1), controls r "Ninja" == 1] ]

private def whiteRulings : List Test := [
  p "Ruling: April O'Neil stays blocked" { field := ["April O'Neil, Kunoichi Trainee"], hand := ["Giant Growth"], theirs := ["Gleaming Barrier"] }
    [.attack ["April O'Neil, Kunoichi Trainee"], .wait .declareBlockers, .cast "Giant Growth", .pick ["Gleaming Barrier"], .wait .main2]
    (fun r => [r.life 1 == 20, yard r "April O'Neil, Kunoichi Trainee" == 1]) [.block [("Gleaming Barrier", "April O'Neil, Kunoichi Trainee")]],
  p "Ruling: Dimensional Exile leaves first" { hand := ["Dimensional Exile"], theirs := ["Serra Angel"], theirHand := ["Disenchant"] }
    [.cast "Dimensional Exile", .pick ["Plains"], .pick ["Serra Angel"]] (fun r => [onField r "Serra Angel" == 1, yard r "Dimensional Exile" == 1])
    [.once "Dimensional Exile", .cast "Disenchant", .pick ["Dimensional Exile"]],
  p "Ruling: Koya is gone at the end step" { hand := ["Koya, Death from Above", "Stab"], theirs := ["Serra Angel"] }
    [.cast "Koya, Death from Above", .pick ["Serra Angel"], .resolve, .cast "Stab", .pick ["Koya, Death from Above"], .no]
    fun r => [yard r "Koya, Death from Above" == 1, controls r "Serra Angel" 1 == 1],
  p "Ruling: Koya and a token" { field := ["Bear Cub"], hand := ["Release the Dogs", "Koya, Death from Above"] }
    [.cast "Release the Dogs", .resolve, .cast "Koya, Death from Above", .pick ["Dog"], .no] fun r => [onField r "Dog" == 3],
  -- the tokens enter attacking, but they were never declared as attackers (508.4)
  p "Ruling: The Last Ronin's Technique isn't an attack" { field := ["Bear Cub", "Leader's Talent"], hand := ["The Last Ronin's Technique"] }
    [.attack ["Bear Cub"], .pick ["Bear Cub"], .wait .declareBlockers, .cast "The Last Ronin's Technique" 1, .wait .endCombat]
    fun r => [r.life 1 == 17, r.pt "Ninja Turtle Spirit" == some (1, 1)],
  p "Ruling: sneaking and planeswalkers" { field := ["Bear Cub"], hand := ["Donatello, Gadget Master"], theirs := ["Ajani, Caller of the Pride"] }
    (sneakIn "Donatello, Gadget Master" "Bear Cub attacks Ajani, Caller of the Pride" ++ [.wait .endCombat])
    (fun r => [r.life 1 == 20, r.counters "Ajani, Caller of the Pride" .loyalty == 2])
    (fix := withCounters "Ajani, Caller of the Pride" .loyalty 5),
  p "Ruling: sneaking takes an unblocked attacker" { field := ["Bear Cub"], hand := ["Leonardo, Cutting Edge"], theirs := ["Gleaming Barrier"] } (sneakIn "Leonardo, Cutting Edge")
    (fun r => [inHand r "Leonardo, Cutting Edge" == 1, onField r "Bear Cub" == 1, tappedLands r == 0]) [.block [("Gleaming Barrier", "Bear Cub")]],
  cannot <| p "Ruling: sneaking comes too late after the damage" { field := ["Bear Cub"], hand := ["Leonardo, Cutting Edge"] }
    [.attack ["Bear Cub"], .wait .combatDamage, .cast "Leonardo, Cutting Edge" 1]
    fun r => [r.life 1 == 18, inHand r "Leonardo, Cutting Edge" == 1],
  cannot <| p "Ruling: no sneaking before the blocks" { field := ["Bear Cub"], hand := ["Leonardo, Cutting Edge"] } [.cast "Leonardo, Cutting Edge" 1]
    fun r => [inHand r "Leonardo, Cutting Edge" == 1],
  p "Ruling: Leader's Talent before the spell" { field := ["Leader's Talent", "Bear Cub"], hand := ["Day of Judgment", "Stab"], theirHand := ["Cancel"] }
    [.use "Leader's Talent", .resolve, .use "Leader's Talent", .resolve, .cast "Stab", .pick ["Bear Cub"]] (fun r => [r.pt "Bear Cub" == some (3, 3), yard r "Stab" == 1])
    [.cast "Cancel"],
  cannot <| p "Ruling: Leader's Talent, no level twice" { field := ["Leader's Talent"] }
    [.use "Leader's Talent", .resolve, .use "Leader's Talent", .resolve, .use "Leader's Talent"]
    fun r => [onField r "Leader's Talent" == 1],
  p "Ruling: two creatures with lifelink" { field := ["Leonardo, Cutting Edge", "Healer's Hawk"] } [.attack ["Leonardo, Cutting Edge", "Healer's Hawk"], .wait .main2]
    fun r => [r.life 0 == 22, r.pt "Leonardo, Cutting Edge" == some (3, 3)],
  p "Ruling: Leonardo's counter comes too late" { field := ["Leonardo, Cutting Edge"], theirs := ["Savannah Lions"] } [.attack ["Leonardo, Cutting Edge"], .wait .main2]
    (fun r => [r.life 0 == 21, yard r "Leonardo, Cutting Edge" == 1, yard r "Savannah Lions" == 1]) [.block [("Savannah Lions", "Leonardo, Cutting Edge")]],
  p "Ruling: finality and other zones" { field := ["Leonardo, Sewer Samurai"], yard := ["Savannah Lions"], hand := ["Unsummon"] }
    [.cast "Savannah Lions", .resolve, .cast "Unsummon", .pick ["Savannah Lions"]] fun r => [inHand r "Savannah Lions" == 1],
  p "Ruling: finality without abilities" { field := ["Leonardo, Sewer Samurai"], yard := ["Savannah Lions"], hand := ["Retro-Mutation", "Stab"] }
    [.cast "Savannah Lions", .resolve, .cast "Retro-Mutation", .pick ["Savannah Lions"], .resolve, .cast "Stab", .pick ["Savannah Lions"]]
    fun r => [exiled r "Savannah Lions" == 1],
  -- another way to cast the card doesn't lose the counter
  p "Ruling: sneaking out of the graveyard" { field := ["Leonardo, Sewer Samurai", "Bear Cub"], yard := ["Leonardo, Cutting Edge"] }
    (sneakIn "Leonardo, Cutting Edge" ++ [.wait .endCombat])
    fun r => [r.counters "Leonardo, Cutting Edge" .finality == 1, r.tapped "Leonardo, Cutting Edge", r.life 1 == 19, tappedLands r == 1],
  p "Ruling: Lita and four at once" { field := ["Lita, Little Orphan Amphibian"], hand := ["Release the Dogs"], library := ["Opt", "Stab"] }
    [.cast "Release the Dogs", .pick ["mode 1"], .pick ["mode 2"], .pick ["mode 0"], .pick ["Opt"]]
    fun r => [onField r "Dog" == 4, r.pt "Lita, Little Orphan Amphibian" == some (3, 2), onField r "Food" == 1, onTop r 1 == ["Stab"]],
  p "Ruling: Prehistoric Pet stays blocked" { field := ["Prehistoric Pet"], hand := ["Giant Growth"], theirs := ["Healer's Hawk"] }
    [.attack ["Prehistoric Pet"], .wait .declareBlockers, .cast "Giant Growth", .pick ["Healer's Hawk"], .wait .main2]
    (fun r => [r.life 1 == 24, yard r "Prehistoric Pet" == 1]) [.block [("Healer's Hawk", "Prehistoric Pet")]],
  p "Ruling: Turncoat Kunoichi leaves first" { hand := ["Turncoat Kunoichi"], theirs := ["Serra Angel"], theirHand := ["Unsummon"] }
    [.cast "Turncoat Kunoichi", .pick ["Serra Angel"]] (fun r => [onField r "Serra Angel" == 1, inHand r "Turncoat Kunoichi" == 1])
    [.once "Turncoat Kunoichi", .cast "Unsummon", .pick ["Turncoat Kunoichi"]],
  p "Ruling: Turncoat Kunoichi leaves first, having sneaked" { field := ["Bear Cub"], hand := ["Turncoat Kunoichi"], theirs := ["Serra Angel"], theirHand := ["Unsummon"] }
    (sneakIn "Turncoat Kunoichi" ++ [.pick ["Serra Angel"], .wait .main2]) (fun r => [exiled r "Serra Angel" == 1, inHand r "Turncoat Kunoichi" == 1, r.life 1 == 20])
    [.once "Turncoat Kunoichi", .cast "Unsummon", .pick ["Turncoat Kunoichi"]] ]

def white : List Test := white1 ++ white2 ++ whiteRulings

end MTG.Test.TMT
