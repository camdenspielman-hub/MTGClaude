import MTG.Test.Foundations

/-!
# A scenario for every other card

Short scenarios for the Foundations cards that the other files don't mention.  What each expects was
taken from the card's printed text.
-/

namespace MTG.Test
open MTG.Cards

/-- What's where at the start, by name.  Both players also have three basic lands of each type. -/
structure Setup where
  field : List String := []
  hand : List String := []
  library : List String := []
  yard : List String := []
  life : Int := 20
  /-- the same for the other player -/
  theirs : List String := []
  theirHand : List String := []
  theirYard : List String := []
  theirLibrary : List String := []
  /-- leave out the basic lands -/
  noLands : Bool := false

def p (name : String) (u : Setup) (script : List Say) (checks : Result → List Bool)
    (their : List Say := []) (fix : Game → Game := id) : Test :=
  let lands := if u.noLands then [] else rainbow
  { name, script := [script, their], checks := fun r => (checks r).zipIdx.map fun (b, i) => (s!"check {i}", b)
    start := fun _ => fix (position [
      { field := u.field.map c ++ lands, hand := u.hand.map c, library := u.library.map c
        graveyard := u.yard.map c, life := u.life },
      { field := u.theirs.map c ++ lands, hand := u.theirHand.map c, graveyard := u.theirYard.map c
        library := u.theirLibrary.map c }]) }

def tappedLands (r : Result) (p : PlayerId := 0) : Nat :=
  let e := r.game.env
  ((e.visible .battlefield).filter fun o =>
    e.controller o == p && (e.chars o).isLand && (r.game.obj o).tapped).length
def landCount (r : Result) (p : PlayerId := 0) : Nat :=
  let e := r.game.env
  ((e.visible .battlefield).filter fun o => e.controller o == p && (e.chars o).isLand).length
def canBlock (r : Result) (b a : String) : Bool :=
  let e := r.game.env
  (r.named .battlefield b).any fun x =>
    e.canBlockAtAll (e.controller x) x && (r.named .battlefield a).any (e.canBlock x)
private def top (r : Result) (p : PlayerId := 0) : String :=
  ((r.game.player p).library.head?.map fun o => (r.game.obj o).card.name).getD ""
def inLibrary (r : Result) (n : String) : Nat := r.count .library n
/-- Something of yours dies. -/
private def aDeath : List Say := [.cast "Stab", .pick ["Savannah Lions"], .resolve]
/-- You attack, and it's your second main phase. -/
private def raid : List Say := [.attack ["Savannah Lions"], .wait .main2]
private def me : List Say := [.pick ["player 1"]]

private def white2 : List Test := [
  p "Sire of Seven Deaths attacks" { field := ["Sire of Seven Deaths"] } [.attack ["Sire of Seven Deaths"], .wait .endCombat]
    fun r => [r.life 1 == 13, r.life 0 == 27, !r.tapped "Sire of Seven Deaths"],
  p "Sire of Seven Deaths, ward" { field := ["Sire of Seven Deaths"], theirHand := ["Hero's Downfall"] } []
    (fun r => [yard r "Sire of Seven Deaths" == 1, r.life 1 == 13]) [.cast "Hero's Downfall", .pick ["Sire of Seven Deaths"], .yes],
  p "Armasaur Guide" { field := ["Armasaur Guide", "Savannah Lions", "Bear Cub"] }
    [.attack ["Armasaur Guide", "Savannah Lions", "Bear Cub"], .pick ["Bear Cub"], .wait .endCombat]
    fun r => [r.counters "Bear Cub" .p1p1 == 1, !r.tapped "Armasaur Guide", r.life 1 == 11],
  p "Dauntless Veteran" { field := ["Dauntless Veteran", "Bear Cub"] } [.attack ["Dauntless Veteran"], .wait .endCombat]
    fun r => [r.life 1 == 17, r.pt "Bear Cub" == some (3, 3)],
  p "Dazzling Angel" { field := ["Dazzling Angel"], hand := ["Bear Cub"] } [.cast "Bear Cub"] fun r => [r.life 0 == 21],
  p "Guarded Heir" { hand := ["Guarded Heir"] } [.cast "Guarded Heir"]
    fun r => [onField r "Knight" == 2, r.pt "Knight" == some (3, 3), r.has "Guarded Heir" .lifelink],
  p "Inspiring Paladin" { field := ["Inspiring Paladin", "Bear Cub", "Savannah Lions"] } []
    (fun r => [r.has "Inspiring Paladin" .firstStrike, r.has "Bear Cub" .firstStrike, !r.has "Savannah Lions" .firstStrike])
    (fix := withCounters "Bear Cub" .p1p1 1),
  p "Inspiring Paladin on the other player's turn" { field := ["Inspiring Paladin", "Bear Cub"] } [.wait .upkeep]
    (fun r => [!r.has "Inspiring Paladin" .firstStrike, !r.has "Bear Cub" .firstStrike]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Joust Through" { field := ["Bear Cub"], hand := ["Joust Through"] }
    [.attack ["Bear Cub"], .wait .declareAttackers, .cast "Joust Through", .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1, r.life 0 == 21],
  p "Prideful Parent" { hand := ["Prideful Parent"] } [.cast "Prideful Parent"] fun r => [r.pt "Cat" == some (1, 1)],
  p "Squad Rallier" { field := ["Squad Rallier"], library := ["Healer's Hawk", "Serra Angel", "Opt", "Opt"] }
    [.use "Squad Rallier", .pick ["Healer's Hawk"]] fun r => [inHand r "Healer's Hawk" == 1, inLibrary r "Opt" == 2, top r == "Wastes"],
  p "Sun-Blessed Healer" { hand := ["Sun-Blessed Healer"], yard := ["Healer's Hawk", "Serra Angel"] }
    [.cast "Sun-Blessed Healer", .yes, .pick ["Healer's Hawk"]] fun r => [onField r "Healer's Hawk" == 1],
  p "Sun-Blessed Healer without kicker" { hand := ["Sun-Blessed Healer"], yard := ["Healer's Hawk"] }
    [.cast "Sun-Blessed Healer", .no] fun r => [yard r "Healer's Hawk" == 1, tappedLands r == 2],
  p "Twinblade Blessing" { field := ["Bear Cub"], hand := ["Twinblade Blessing"] } [.cast "Twinblade Blessing", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 16],
  p "Vanguard Seraph" { field := ["Vanguard Seraph"], hand := ["Moment of Triumph", "Moment of Triumph"], library := ["Opt", "Stab"] }
    [.cast "Moment of Triumph", .pick ["Vanguard Seraph"], .pick ["Opt"], .resolve, .cast "Moment of Triumph", .pick ["Vanguard Seraph"]]
    fun r => [yard r "Opt" == 1, top r == "Stab"],
  p "Ajani's Pridemate" { field := ["Ajani's Pridemate"], hand := ["Moment of Triumph"] } [.cast "Moment of Triumph", .pick ["Ajani's Pridemate"]]
    fun r => [r.pt "Ajani's Pridemate" == some (5, 5)],
  p "Authority of the Consuls" { field := ["Authority of the Consuls"], theirHand := ["Resolute Reinforcements"] } []
    (fun r => [r.tapped "Resolute Reinforcements", r.tapped "Soldier", r.life 0 == 22]) [.cast "Resolute Reinforcements"],
  p "Cathar Commando" { field := ["Cathar Commando"], theirs := ["Goldvein Pick"] } [.use "Cathar Commando", .pick ["Goldvein Pick"]]
    fun r => [yard r "Goldvein Pick" == 1, yard r "Cathar Commando" == 1],
  p "Make Your Move" { hand := ["Make Your Move"], theirs := ["Bear Cub", "Serra Angel"] } [.cast "Make Your Move", .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1],
  p "Mischievous Pup" { field := ["Bear Cub"], hand := ["Mischievous Pup"] } [.cast "Mischievous Pup", .pick ["Bear Cub"]] fun r => [inHand r "Bear Cub" == 1],
  p "Resolute Reinforcements" { hand := ["Resolute Reinforcements"] } [.wait .upkeep, .cast "Resolute Reinforcements"] fun r => [r.pt "Soldier" == some (1, 1)],
  p "Adamant Will" { field := ["Bear Cub"], hand := ["Adamant Will", "Day of Judgment"] }
    [.cast "Adamant Will", .pick ["Bear Cub"], .resolve, .cast "Day of Judgment"] fun r => [r.pt "Bear Cub" == some (4, 4)],
  p "Ancestor Dragon" { field := ["Ancestor Dragon", "Bear Cub"] } [.attack ["Ancestor Dragon", "Bear Cub"], .wait .endCombat] fun r => [r.life 0 == 22, r.life 1 == 13],
  p "Angelic Edict" { hand := ["Angelic Edict"], theirs := ["Phyrexian Arena"] } [.cast "Angelic Edict", .pick ["Phyrexian Arena"]] fun r => [exiled r "Phyrexian Arena" == 1],
  p "Deadly Riposte" { field := ["Bear Cub"], hand := ["Deadly Riposte"] } [.attack ["Bear Cub"], .wait .main2, .cast "Deadly Riposte", .pick ["Bear Cub"]]
    fun r => [yard r "Bear Cub" == 1, r.life 0 == 22],
  p "Elspeth's Smite" { field := ["Bear Cub"], hand := ["Elspeth's Smite"] } [.attack ["Bear Cub"], .wait .declareAttackers, .cast "Elspeth's Smite", .pick ["Bear Cub"]]
    fun r => [exiled r "Bear Cub" == 1],
  p "Herald of Faith" { field := ["Herald of Faith"] } [.attack ["Herald of Faith"], .wait .endCombat] fun r => [r.life 0 == 22, r.life 1 == 16],
  p "Ingenious Leonin" { field := ["Ingenious Leonin", "Ajani's Pridemate"] }
    [.attack ["Ajani's Pridemate"], .wait .declareAttackers, .use "Ingenious Leonin", .pick ["Ajani's Pridemate"], .wait .endCombat]
    fun r => [r.life 1 == 17, r.has "Ajani's Pridemate" .firstStrike],
  p "Ingenious Leonin, not a Cat" { field := ["Ingenious Leonin", "Bear Cub"] }
    [.attack ["Bear Cub"], .wait .declareAttackers, .use "Ingenious Leonin", .pick ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 17, !r.has "Bear Cub" .firstStrike],
  p "Inspiring Overseer" { hand := ["Inspiring Overseer"] } [.cast "Inspiring Overseer"] fun r => [r.life 0 == 21, r.handSize 0 == 1],
  p "Leonin Vanguard" { field := ["Leonin Vanguard", "Bear Cub", "Savannah Lions"] } [.wait .endCombat] fun r => [r.life 0 == 21, r.pt "Leonin Vanguard" == some (2, 2)],
  p "Leonin Vanguard with one friend" { field := ["Leonin Vanguard", "Bear Cub"] } [.wait .endCombat] fun r => [r.game.step == .main2, r.life 0 == 20, r.pt "Leonin Vanguard" == some (1, 1)],
  p "Pacifism" { field := ["Savannah Lions"], hand := ["Pacifism"], theirs := ["Bear Cub", "Swab Goblin"] } [.cast "Pacifism", .pick ["Bear Cub"]]
    fun r => [!canBlock r "Bear Cub" "Savannah Lions", canBlock r "Swab Goblin" "Savannah Lions"],
  p "Prayer of Binding" { hand := ["Prayer of Binding"], theirs := ["Serra Angel"] } [.cast "Prayer of Binding", .pick ["Serra Angel"]]
    fun r => [exiled r "Serra Angel" == 1, r.life 0 == 22],
  p "Twinblade Paladin" { field := ["Twinblade Paladin"], hand := ["Moment of Triumph"], life := 23 }
    [.cast "Moment of Triumph", .pick ["Twinblade Paladin"], .resolve, .attack ["Twinblade Paladin"], .wait .endCombat] fun r => [r.life 0 == 25, r.life 1 == 8],
  p "Archway Angel" { field := ["Azorius Guildgate", "Boros Guildgate"], hand := ["Archway Angel"] } [.cast "Archway Angel"] fun r => [r.life 0 == 24],
  p "Ballyrush Banneret" { field := ["Ballyrush Banneret"], hand := ["Dauntless Veteran"] } [.cast "Dauntless Veteran"] fun r => [tappedLands r == 2, onField r "Dauntless Veteran" == 1],
  p "Dawnwing Marshal" { field := ["Dawnwing Marshal", "Bear Cub"] } [.use "Dawnwing Marshal"] fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Dawnwing Marshal" == some (3, 3)],
  p "Devout Decree" { hand := ["Devout Decree"], theirs := ["Bear Cub", "Swab Goblin"], library := ["Opt"] } [.cast "Devout Decree", .pick ["Swab Goblin"], .pick ["Opt"]]
    fun r => [exiled r "Swab Goblin" == 1, top r == "Wastes"],
  p "Felidar Cub" { field := ["Felidar Cub"], theirs := ["Phyrexian Arena"] } [.use "Felidar Cub", .pick ["Phyrexian Arena"]] fun r => [yard r "Phyrexian Arena" == 1, yard r "Felidar Cub" == 1],
  p "Linden, the Steadfast Queen" { field := ["Linden, the Steadfast Queen", "Savannah Lions", "Bear Cub"] }
    [.attack ["Linden, the Steadfast Queen", "Savannah Lions", "Bear Cub"], .wait .endCombat] fun r => [r.life 0 == 22, r.life 1 == 13],
  p "Mentor of the Meek" { field := ["Mentor of the Meek"], hand := ["Bear Cub", "Serra Angel"] } [.cast "Bear Cub", .yes, .resolve, .cast "Serra Angel"] fun r => [r.handSize 0 == 1],
  p "Stasis Snare" { hand := ["Stasis Snare"], theirs := ["Serra Angel"] } [.wait .upkeep, .cast "Stasis Snare", .pick ["Serra Angel"]] fun r => [exiled r "Serra Angel" == 1],
  p "Syr Alin, the Lion's Claw" { field := ["Syr Alin, the Lion's Claw", "Bear Cub"] } [.attack ["Syr Alin, the Lion's Claw", "Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 13],
  p "Valorous Stance destroys" { hand := ["Valorous Stance"], theirs := ["Bear Cub", "Serra Angel"] } [.cast "Valorous Stance", .pick ["mode 1"], .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1],
  p "Valorous Stance saves" { field := ["Bear Cub"], hand := ["Valorous Stance", "Day of Judgment"] }
    [.cast "Valorous Stance", .pick ["mode 0"], .pick ["Bear Cub"], .resolve, .cast "Day of Judgment"] fun r => [yard r "Day of Judgment" == 1, onField r "Bear Cub" == 1],
  p "Lyra Dawnbringer" { field := ["Lyra Dawnbringer", "Serra Angel"] } [.attack ["Serra Angel"], .wait .endCombat] fun r => [r.life 1 == 15, r.life 0 == 25],
  p "Make a Stand" { field := ["Bear Cub"], hand := ["Make a Stand", "Day of Judgment"] } [.cast "Make a Stand", .resolve, .cast "Day of Judgment"] fun r => [r.pt "Bear Cub" == some (3, 2)] ]

private def blue2 : List Test := [
  p "Arcane Epiphany" { field := ["Micromancer"], hand := ["Arcane Epiphany"] } [.cast "Arcane Epiphany"] fun r => [r.handSize 0 == 3, tappedLands r == 4],
  p "Bigfin Bouncer" { hand := ["Bigfin Bouncer"], theirs := ["Bear Cub"] } [.cast "Bigfin Bouncer", .pick ["Bear Cub"]] fun r => [inHand r "Bear Cub" 1 == 1],
  p "Cephalid Inkmage" { hand := ["Cephalid Inkmage"], library := ["Opt", "Stab", "Bear Cub"], yard := ["Opt", "Opt", "Opt", "Opt", "Opt"], theirs := ["Bear Cub"] }
    [.cast "Cephalid Inkmage", .pick ["Opt", "Stab"]] fun r => [top r == "Bear Cub", !canBlock r "Bear Cub" "Cephalid Inkmage"],
  p "Cephalid Inkmage below threshold" { field := ["Cephalid Inkmage"], yard := ["Opt", "Opt", "Opt", "Opt", "Opt", "Opt"], theirs := ["Bear Cub"] } []
    fun r => [canBlock r "Bear Cub" "Cephalid Inkmage"],
  p "Clinquant Skymage" { field := ["Clinquant Skymage"], hand := ["Quick Study"] } [.cast "Quick Study"] fun r => [r.pt "Clinquant Skymage" == some (3, 3)],
  p "Icewind Elemental" { hand := ["Icewind Elemental", "Bear Cub"], library := ["Opt"] } [.cast "Icewind Elemental", .pick ["Bear Cub"]]
    fun r => [inHand r "Opt" == 1, yard r "Bear Cub" == 1],
  p "Refute" { field := ["Bear Cub"], hand := ["Refute", "Forest"], library := ["Opt"], theirHand := ["Stab"] } [.cast "Refute", .pick ["Stab"], .pick ["Forest"]]
    (fun r => [onField r "Bear Cub" == 1, yard r "Stab" == 1, inHand r "Opt" == 1, yard r "Forest" == 1]) [.cast "Stab", .pick ["Bear Cub"]],
  p "Rune-Sealed Wall" { field := ["Rune-Sealed Wall"], library := ["Opt"] } [.use "Rune-Sealed Wall", .pick ["Opt"]] fun r => [yard r "Opt" == 1, r.tapped "Rune-Sealed Wall"],
  p "Strix Lookout" { field := ["Strix Lookout"], hand := ["Bear Cub"], library := ["Opt"] } [.use "Strix Lookout", .pick ["Bear Cub"]] fun r => [inHand r "Opt" == 1, yard r "Bear Cub" == 1, tappedLands r == 2],
  p "Brineborn Cutthroat" { field := ["Brineborn Cutthroat"], hand := ["Opt", "Opt"] } [.cast "Opt", .wait .upkeep, .cast "Opt"] fun r => [r.counters "Brineborn Cutthroat" .p1p1 == 1],
  p "Essence Scatter" { hand := ["Essence Scatter"], theirHand := ["Resolute Reinforcements"] } [.cast "Essence Scatter", .pick ["Resolute Reinforcements"]]
    (fun r => [yard r "Resolute Reinforcements" == 1, onField r "Soldier" == 0]) [.cast "Resolute Reinforcements"],
  p "Fleeting Distraction" { hand := ["Fleeting Distraction"], theirs := ["Bear Cub"] } [.cast "Fleeting Distraction", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (1, 2), r.handSize 0 == 1],
  p "Lightshell Duo" { hand := ["Lightshell Duo"], library := ["Opt", "Stab"] } [.cast "Lightshell Duo", .pick ["Opt"]] fun r => [yard r "Opt" == 1, top r == "Stab"],
  p "Micromancer" { hand := ["Micromancer"], library := ["Cancel", "Bear Cub", "Opt"] } [.cast "Micromancer", .yes, .pick ["Opt"]] fun r => [inHand r "Opt" == 1],
  p "Mocking Sprite" { field := ["Mocking Sprite"], hand := ["Quick Study"] } [.cast "Quick Study"] fun r => [tappedLands r == 2, r.handSize 0 == 2],
  p "Self-Reflection" { field := ["Bear Cub"], hand := ["Self-Reflection"] } [.cast "Self-Reflection", .pick ["Bear Cub"], .resolve, .cast "Self-Reflection", .pick ["Bear Cub"]]
    fun r => [onField r "Bear Cub" == 3, exiled r "Self-Reflection" == 1, tappedLands r == 10],
  p "Spectral Sailor" { field := ["Spectral Sailor"] } [.use "Spectral Sailor"] fun r => [r.handSize 0 == 1, tappedLands r == 4],
  p "Tolarian Terror" { hand := ["Tolarian Terror"], yard := ["Opt", "Stab", "Quick Study", "Cancel", "Bear Cub"] } [.cast "Tolarian Terror"] fun r => [r.pt "Tolarian Terror" == some (5, 5), tappedLands r == 3],
  p "Burrog Befuddler" { hand := ["Burrog Befuddler"], theirs := ["Bear Cub"] } [.cast "Burrog Befuddler", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (1, 2)],
  p "Corsair Captain" { field := ["Kitesail Corsair"], hand := ["Corsair Captain"] } [.cast "Corsair Captain"]
    fun r => [r.pt "Kitesail Corsair" == some (3, 2), r.pt "Corsair Captain" == some (2, 2), onField r "Treasure" == 1],
  p "Eaten by Piranhas" { hand := ["Eaten by Piranhas"], theirs := ["Serra Angel"] } [.cast "Eaten by Piranhas", .pick ["Serra Angel"]]
    fun r => [r.pt "Serra Angel" == some (1, 1), !r.has "Serra Angel" .flying],
  p "Exclusion Mage" { hand := ["Exclusion Mage"], theirs := ["Bear Cub"] } [.cast "Exclusion Mage", .pick ["Bear Cub"]] fun r => [inHand r "Bear Cub" 1 == 1],
  p "Into the Roil, kicked" { hand := ["Into the Roil"], theirs := ["Goldvein Pick"] } [.cast "Into the Roil", .yes, .pick ["Goldvein Pick"]] fun r => [inHand r "Goldvein Pick" 1 == 1, r.handSize 0 == 1],
  p "Into the Roil, not kicked" { hand := ["Into the Roil"], theirs := ["Goldvein Pick"] } [.cast "Into the Roil", .no, .pick ["Goldvein Pick"]] fun r => [inHand r "Goldvein Pick" 1 == 1, r.handSize 0 == 0],
  p "Kitesail Corsair" { field := ["Kitesail Corsair"] } [.attack ["Kitesail Corsair"], .wait .declareAttackers] fun r => [r.has "Kitesail Corsair" .flying],
  p "Kitesail Corsair at home" { field := ["Kitesail Corsair"] } [] fun r => [!r.has "Kitesail Corsair" .flying],
  p "Mystic Archaeologist" { field := ["Mystic Archaeologist"] } [.use "Mystic Archaeologist"] fun r => [r.handSize 0 == 2, tappedLands r == 5],
  p "Starlight Snare" { hand := ["Starlight Snare"], theirs := ["Serra Angel"] } [.cast "Starlight Snare", .pick ["Serra Angel"], .resolve, .wait .upkeep] fun r => [r.tapped "Serra Angel", r.game.turn == 6],
  p "Storm Fleet Spy" { field := ["Savannah Lions"], hand := ["Storm Fleet Spy"] } (raid ++ [.cast "Storm Fleet Spy"]) fun r => [onField r "Storm Fleet Spy" == 1, r.handSize 0 == 1],
  p "Storm Fleet Spy without an attack" { hand := ["Storm Fleet Spy"] } [.cast "Storm Fleet Spy"] fun r => [r.handSize 0 == 0],
  p "Arcanis the Omnipotent" { field := ["Arcanis the Omnipotent"] } [.use "Arcanis the Omnipotent", .resolve, .use "Arcanis the Omnipotent"] fun r => [r.handSize 0 == 4, inHand r "Arcanis the Omnipotent" == 1],
  p "Chart a Course" { hand := ["Chart a Course"], library := ["Opt", "Stab"] } [.cast "Chart a Course", .pick ["Opt"]] fun r => [inHand r "Stab" == 1, yard r "Opt" == 1],
  p "Chart a Course after attacking" { field := ["Savannah Lions"], hand := ["Chart a Course"] } (raid ++ [.cast "Chart a Course"]) fun r => [r.handSize 0 == 2],
  p "Dictate of Kruphix" { field := ["Dictate of Kruphix"] } [.wait .upkeep, .wait .draw true] fun r => [r.handSize 1 == 2, r.handSize 0 == 2],
  p "Dive Down" { field := ["Bear Cub"], hand := ["Dive Down"] } [.cast "Dive Down", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (2, 5), r.has "Bear Cub" .hexproof],
  p "Flashfreeze" { hand := ["Flashfreeze"], theirs := ["Bear Cub"], theirHand := ["Giant Growth"] } [.cast "Flashfreeze", .pick ["Giant Growth"]]
    (fun r => [r.pt "Bear Cub" == some (2, 2), yard r "Giant Growth" == 1]) [.cast "Giant Growth", .pick ["Bear Cub"]],
  p "Gateway Sneak" { field := ["Gateway Sneak"], hand := ["Azorius Guildgate"], theirs := ["Bear Cub"] } [.play "Azorius Guildgate", .resolve, .attack ["Gateway Sneak"], .wait .endCombat]
    fun r => [!canBlock r "Bear Cub" "Gateway Sneak", r.life 1 == 19, r.handSize 0 == 1],
  p "Mystical Teachings" { hand := ["Mystical Teachings"], library := ["Day of Judgment", "Ambush Wolf", "Opt"] } [.cast "Mystical Teachings", .pick ["Ambush Wolf"]] fun r => [inHand r "Ambush Wolf" == 1],
  p "Shipwreck Dowser" { hand := ["Shipwreck Dowser"], yard := ["Opt", "Bear Cub"] } [.cast "Shipwreck Dowser", .pick ["Opt"]] fun r => [inHand r "Opt" == 1],
  p "Sphinx of the Final Word" { field := ["Sphinx of the Final Word"], hand := ["Quick Study"], theirHand := ["Cancel"] } [.cast "Quick Study"]
    (fun r => [r.handSize 0 == 2, yard r "Cancel" == 1]) [.cast "Cancel", .pick ["Quick Study"]],
  p "Tempest Djinn" { field := ["Tempest Djinn", "Dimir Guildgate"] } [] fun r => [r.pt "Tempest Djinn" == some (3, 4)] ]

private def black2 : List Test := [
  p "Billowing Shriekmass" { hand := ["Billowing Shriekmass"], yard := ["Opt", "Opt", "Opt", "Opt"] } [.cast "Billowing Shriekmass"] fun r => [r.pt "Billowing Shriekmass" == some (4, 4)],
  p "Gutless Plunderer" { field := ["Savannah Lions"], hand := ["Gutless Plunderer"], library := ["Opt", "Stab", "Bear Cub"] } (raid ++ [.cast "Gutless Plunderer", .pick ["Stab"]])
    fun r => [top r == "Stab", yard r "Opt" == 1, yard r "Bear Cub" == 1],
  p "Hungry Ghoul" { field := ["Hungry Ghoul", "Bear Cub"] } [.use "Hungry Ghoul"] fun r => [r.pt "Hungry Ghoul" == some (3, 3), yard r "Bear Cub" == 1],
  p "Sanguine Syphoner" { field := ["Sanguine Syphoner"] } [.attack ["Sanguine Syphoner"], .wait .endCombat] fun r => [r.life 1 == 18, r.life 0 == 21],
  p "Seeker's Folly, discard" { hand := ["Seeker's Folly"], theirHand := ["Opt", "Stab", "Forest"] } [.cast "Seeker's Folly", .pick ["mode 0"]] fun r => [r.handSize 1 == 1],
  p "Seeker's Folly, shrink" { field := ["Healer's Hawk"], hand := ["Seeker's Folly"], theirs := ["Savannah Lions", "Bear Cub"] } [.cast "Seeker's Folly", .pick ["mode 1"]]
    fun r => [yard r "Savannah Lions" == 1, r.pt "Bear Cub" == some (1, 1), onField r "Healer's Hawk" == 1],
  p "Vampire Soulcaller" { hand := ["Vampire Soulcaller"], yard := ["Bear Cub"], theirs := ["Bear Cub"] } [.cast "Vampire Soulcaller", .pick ["Bear Cub"]]
    fun r => [inHand r "Bear Cub" == 1, !canBlock r "Vampire Soulcaller" "Bear Cub"],
  p "Vengeful Bloodwitch" { field := ["Vengeful Bloodwitch", "Savannah Lions"], hand := ["Stab"] } aDeath fun r => [r.life 1 == 19, r.life 0 == 21],
  p "Hero's Downfall" { hand := ["Hero's Downfall"], theirs := ["Serra Angel"] } [.cast "Hero's Downfall", .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1],
  p "Macabre Waltz" { hand := ["Macabre Waltz", "Forest"], yard := ["Bear Cub", "Savannah Lions", "Opt"] } [.cast "Macabre Waltz", .pick ["Bear Cub", "Savannah Lions"], .pick ["Forest"]]
    fun r => [inHand r "Bear Cub" == 1, inHand r "Savannah Lions" == 1, yard r "Forest" == 1],
  p "Marauding Blight-Priest" { field := ["Marauding Blight-Priest"], hand := ["Moment of Triumph"] } [.cast "Moment of Triumph", .pick ["Marauding Blight-Priest"]] fun r => [r.life 1 == 19],
  p "Phyrexian Arena" { field := ["Phyrexian Arena"] } [.wait .upkeep, .wait .draw true] fun r => [r.life 0 == 19, r.handSize 0 == 2],
  p "Rune-Scarred Demon" { hand := ["Rune-Scarred Demon"], library := ["Opt", "Bear Cub", "Stab"] } [.cast "Rune-Scarred Demon", .pick ["Stab"]] fun r => [inHand r "Stab" == 1],
  p "Stromkirk Bloodthief" { field := ["Stromkirk Bloodthief"], hand := ["Boltwave"] } [.cast "Boltwave", .resolve, .pick ["Stromkirk Bloodthief"], .wait .upkeep] fun r => [r.counters "Stromkirk Bloodthief" .p1p1 == 1],
  p "Vampire Nighthawk" { field := ["Vampire Nighthawk"], theirs := ["Serra Angel"] } [.attack ["Vampire Nighthawk"], .wait .endCombat]
    (fun r => [r.life 0 == 22, yard r "Serra Angel" == 1, yard r "Vampire Nighthawk" == 1]) [.block [("Serra Angel", "Vampire Nighthawk")]],
  p "Zombify" { hand := ["Zombify"], yard := ["Serra Angel"] } [.cast "Zombify", .pick ["Serra Angel"]] fun r => [onField r "Serra Angel" == 1],
  p "Bloodtithe Collector" { hand := ["Boltwave", "Bloodtithe Collector"], theirHand := ["Opt"] } [.cast "Boltwave", .resolve, .cast "Bloodtithe Collector"] fun r => [yard r "Opt" == 1],
  p "Bloodtithe Collector without life loss" { hand := ["Bloodtithe Collector"], theirHand := ["Opt"] } [.cast "Bloodtithe Collector"] fun r => [r.handSize 1 == 1, onField r "Bloodtithe Collector" == 1],
  p "Cemetery Recruitment, a Zombie" { hand := ["Cemetery Recruitment"], yard := ["Diregraf Ghoul"] } [.cast "Cemetery Recruitment", .pick ["Diregraf Ghoul"]] fun r => [inHand r "Diregraf Ghoul" == 1, r.handSize 0 == 2],
  p "Cemetery Recruitment, not a Zombie" { hand := ["Cemetery Recruitment"], yard := ["Bear Cub"] } [.cast "Cemetery Recruitment", .pick ["Bear Cub"]] fun r => [inHand r "Bear Cub" == 1, r.handSize 0 == 1],
  p "Crossway Troublemakers attack" { field := ["Crossway Troublemakers", "Vampire Interloper"] } [.attack ["Vampire Interloper"], .wait .endCombat] fun r => [r.life 1 == 18, r.life 0 == 22],
  p "Crossway Troublemakers, a death" { field := ["Crossway Troublemakers", "Vampire Interloper"], hand := ["Stab"] } [.cast "Stab", .pick ["Vampire Interloper"], .yes] fun r => [r.life 0 == 18, r.handSize 0 == 1],
  p "Crow of Dark Tidings" { hand := ["Crow of Dark Tidings", "Stab"], library := ["Opt", "Opt", "Opt", "Opt", "Opt"] } [.cast "Crow of Dark Tidings", .resolve, .cast "Stab", .pick ["Crow of Dark Tidings"]] fun r => [yard r "Opt" == 4],
  p "Deadly Plot returns" { hand := ["Deadly Plot"], yard := ["Maalfeld Twins", "Bear Cub"] } [.cast "Deadly Plot", .pick ["mode 1"], .pick ["Maalfeld Twins"]] fun r => [r.tapped "Maalfeld Twins"],
  p "Deadly Plot destroys" { hand := ["Deadly Plot"], theirs := ["Bear Cub"] } [.cast "Deadly Plot", .pick ["mode 0"], .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1],
  p "Death Baron" { field := ["Death Baron", "Diregraf Ghoul", "Skeleton Archer", "Bear Cub"] } []
    fun r => [r.pt "Death Baron" == some (2, 2), r.pt "Diregraf Ghoul" == some (3, 3), r.pt "Skeleton Archer" == some (4, 4), r.pt "Bear Cub" == some (2, 2), r.has "Diregraf Ghoul" .deathtouch, !r.has "Death Baron" .deathtouch],
  p "Highborn Vampire" { field := ["Highborn Vampire"] } [.attack ["Highborn Vampire"], .wait .endCombat] fun r => [r.life 1 == 16],
  p "Maalfeld Twins" { field := ["Maalfeld Twins"], hand := ["Hero's Downfall"] } [.cast "Hero's Downfall", .pick ["Maalfeld Twins"]] fun r => [onField r "Zombie" == 2, r.pt "Zombie" == some (2, 2)],
  p "Offer Immortality" { field := ["Bear Cub"], hand := ["Offer Immortality", "Day of Judgment"] } [.cast "Offer Immortality", .pick ["Bear Cub"], .resolve, .cast "Day of Judgment"] fun r => [r.has "Bear Cub" .deathtouch],
  p "Skeleton Archer" { hand := ["Skeleton Archer"] } (.cast "Skeleton Archer" :: me) fun r => [r.life 1 == 19],
  p "Suspicious Shambler" { yard := ["Suspicious Shambler"] } [.use "Suspicious Shambler"] fun r => [onField r "Zombie" == 2, exiled r "Suspicious Shambler" == 1, tappedLands r == 6],
  p "Undying Malice" { field := ["Bear Cub"], hand := ["Undying Malice", "Stab"] } [.cast "Undying Malice", .pick ["Bear Cub"], .resolve, .cast "Stab", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3), r.tapped "Bear Cub"],
  p "Untamed Hunger" { field := ["Bear Cub"], hand := ["Untamed Hunger"] } [.cast "Untamed Hunger", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (4, 3), r.has "Bear Cub" .menace],
  p "Vampire Interloper" { field := ["Vampire Interloper"], theirs := ["Healer's Hawk"] } [] fun r => [!canBlock r "Vampire Interloper" "Healer's Hawk", r.has "Vampire Interloper" .flying],
  p "Vampire Spawn" { hand := ["Vampire Spawn"] } [.cast "Vampire Spawn"] fun r => [r.life 1 == 18, r.life 0 == 22],
  p "Deathmark" { hand := ["Deathmark"], theirs := ["Swab Goblin", "Bear Cub"] } [.cast "Deathmark", .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1],
  p "Driver of the Dead" { field := ["Driver of the Dead"], hand := ["Hero's Downfall"], yard := ["Serra Angel", "Bear Cub"] } [.cast "Hero's Downfall", .pick ["Driver of the Dead"], .pick ["Bear Cub"]] fun r => [onField r "Bear Cub" == 1, yard r "Serra Angel" == 1],
  p "Kalastria Highborn" { field := ["Kalastria Highborn", "Vampire Interloper"], hand := ["Stab"] } [.cast "Stab", .pick ["Vampire Interloper"], .pick ["player 1"], .yes] fun r => [r.life 1 == 18, r.life 0 == 22, tappedLands r == 2],
  p "Knight of Malice" { field := ["Knight of Malice"], theirs := ["Savannah Lions"] } [] fun r => [r.pt "Knight of Malice" == some (3, 2)],
  p "Knight of Malice alone" { field := ["Knight of Malice"] } [] fun r => [r.pt "Knight of Malice" == some (2, 2)],
  p "Midnight Reaper" { field := ["Midnight Reaper", "Savannah Lions"], hand := ["Stab"] } aDeath fun r => [r.life 0 == 19, r.handSize 0 == 1],
  p "Nullpriest of Oblivion" { hand := ["Nullpriest of Oblivion"], yard := ["Serra Angel"] } [.cast "Nullpriest of Oblivion", .yes, .pick ["Serra Angel"]] fun r => [onField r "Serra Angel" == 1, tappedLands r == 6],
  p "Pulse Tracker" { field := ["Pulse Tracker"] } [.attack ["Pulse Tracker"], .wait .endCombat] fun r => [r.life 1 == 18],
  p "Sanguine Indulgence" { hand := ["Moment of Triumph", "Vampire Spawn", "Sanguine Indulgence"], yard := ["Bear Cub", "Serra Angel"], field := ["Bear Cub"] }
    [.cast "Moment of Triumph", .pick ["Bear Cub"], .resolve, .cast "Vampire Spawn", .resolve, .cast "Sanguine Indulgence", .pick ["Bear Cub", "Serra Angel"]]
    fun r => [r.handSize 0 == 2, tappedLands r == 5],
  p "Vampiric Rites" { field := ["Vampiric Rites", "Bear Cub"] } [.use "Vampiric Rites"] fun r => [r.life 0 == 21, r.handSize 0 == 1, yard r "Bear Cub" == 1],
  p "Vile Entomber" { hand := ["Vile Entomber"], library := ["Opt", "Serra Angel"] } [.cast "Vile Entomber", .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1],
  p "Gatekeeper of Malakir" { hand := ["Gatekeeper of Malakir"], theirs := ["Bear Cub"] } [.cast "Gatekeeper of Malakir", .yes, .pick ["player 1"]] fun r => [yard r "Bear Cub" == 1, tappedLands r == 3] ]

private def red2 : List Test := [
  p "Battlesong Berserker" { field := ["Battlesong Berserker", "Bear Cub"] } [.attack ["Bear Cub"], .pick ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 17, r.has "Bear Cub" .menace],
  p "Courageous Goblin with a big friend" { field := ["Courageous Goblin", "Serra Angel"] } [.attack ["Courageous Goblin"], .wait .endCombat] fun r => [r.life 1 == 17, r.has "Courageous Goblin" .menace],
  p "Courageous Goblin alone" { field := ["Courageous Goblin"] } [.attack ["Courageous Goblin"], .wait .endCombat] fun r => [r.life 1 == 18],
  p "Crackling Cyclops" { field := ["Crackling Cyclops"], hand := ["Opt", "Bear Cub"] } [.cast "Opt", .resolve, .cast "Bear Cub"] fun r => [r.pt "Crackling Cyclops" == some (3, 4)],
  p "Dragon Trainer" { hand := ["Dragon Trainer"] } [.cast "Dragon Trainer"] fun r => [r.pt "Dragon" == some (4, 4), r.has "Dragon" .flying],
  p "Goblin Boarders" { field := ["Savannah Lions"], hand := ["Goblin Boarders"] } (raid ++ [.cast "Goblin Boarders"]) fun r => [r.pt "Goblin Boarders" == some (4, 3)],
  p "Goblin Boarders without an attack" { hand := ["Goblin Boarders"] } [.cast "Goblin Boarders"] fun r => [r.pt "Goblin Boarders" == some (3, 2)],
  p "Gorehorn Raider" { field := ["Savannah Lions"], hand := ["Gorehorn Raider"] } (raid ++ .cast "Gorehorn Raider" :: me) fun r => [r.life 1 == 16],
  p "Incinerating Blast" { hand := ["Incinerating Blast", "Forest"], library := ["Opt"], theirs := ["Serra Angel"] } [.cast "Incinerating Blast", .pick ["Serra Angel"], .yes]
    fun r => [yard r "Serra Angel" == 1, yard r "Forest" == 1, inHand r "Opt" == 1],
  p "Rite of the Dragoncaller" { field := ["Rite of the Dragoncaller"], hand := ["Opt"] } [.cast "Opt"] fun r => [r.pt "Dragon" == some (5, 5)],
  p "Searslicer Goblin" { field := ["Searslicer Goblin"] } [.attack ["Searslicer Goblin"], .wait .upkeep] fun r => [r.pt "Goblin" == some (1, 1)],
  p "Searslicer Goblin at home" { field := ["Searslicer Goblin"] } [.wait .upkeep] fun r => [onField r "Goblin" == 0, r.game.turn == 6],
  p "Sower of Chaos" { field := ["Sower of Chaos"], theirs := ["Bear Cub"] } [.use "Sower of Chaos", .pick ["Bear Cub"]] fun r => [!canBlock r "Bear Cub" "Sower of Chaos"],
  p "Strongbox Raider" { field := ["Savannah Lions"], hand := ["Strongbox Raider"], library := ["Opt", "Forest"] } (raid ++ [.cast "Strongbox Raider", .pick ["Opt"], .resolve, .cast "Opt"])
    fun r => [yard r "Opt" == 1, exiled r "Forest" == 1],
  p "Abrade a creature" { hand := ["Abrade"], theirs := ["Bear Cub"] } [.cast "Abrade", .pick ["mode 0"], .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1],
  p "Abrade an artifact" { hand := ["Abrade"], theirs := ["Goldvein Pick"] } [.cast "Abrade", .pick ["mode 1"], .pick ["Goldvein Pick"]] fun r => [yard r "Goldvein Pick" == 1],
  p "Axgard Cavalry" { field := ["Axgard Cavalry"], hand := ["Bear Cub"] } [.cast "Bear Cub", .resolve, .use "Axgard Cavalry", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 18],
  p "Brass's Bounty" { hand := ["Brass's Bounty"] } [.cast "Brass's Bounty"] fun r => [onField r "Treasure" == 15],
  p "Fanatical Firebrand" { field := ["Fanatical Firebrand"] } (.use "Fanatical Firebrand" :: me) fun r => [r.life 1 == 19, yard r "Fanatical Firebrand" == 1],
  p "Firebrand Archer" { field := ["Firebrand Archer"], hand := ["Opt", "Bear Cub"] } [.cast "Opt", .resolve, .cast "Bear Cub"] fun r => [r.life 1 == 19],
  p "Frenzied Goblin" { field := ["Frenzied Goblin"], theirs := ["Bear Cub"] } [.attack ["Frenzied Goblin"], .pick ["Bear Cub"], .yes, .wait .endCombat] fun r => [r.life 1 == 19, tappedLands r == 1, !canBlock r "Bear Cub" "Frenzied Goblin"],
  p "Goblin Surprise, power" { field := ["Bear Cub"], hand := ["Goblin Surprise"] } [.cast "Goblin Surprise", .pick ["mode 0"]] fun r => [r.pt "Bear Cub" == some (4, 2)],
  p "Goblin Surprise, Goblins" { hand := ["Goblin Surprise"] } [.cast "Goblin Surprise", .pick ["mode 1"]] fun r => [onField r "Goblin" == 2],
  p "Seismic Rupture" { field := ["Healer's Hawk"], hand := ["Seismic Rupture"], theirs := ["Bear Cub"] } [.cast "Seismic Rupture"] fun r => [onField r "Healer's Hawk" == 1, yard r "Bear Cub" == 1],
  p "Shivan Dragon" { field := ["Shivan Dragon"] } [.use "Shivan Dragon", .resolve, .use "Shivan Dragon"] fun r => [r.pt "Shivan Dragon" == some (7, 5)],
  p "Spitfire Lagac" { field := ["Spitfire Lagac"], hand := ["Forest"] } [.play "Forest"] fun r => [r.life 1 == 19],
  p "Sure Strike" { field := ["Bear Cub"], hand := ["Sure Strike"] } [.cast "Sure Strike", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (5, 2), r.has "Bear Cub" .firstStrike],
  p "Battle-Rattle Shaman" { field := ["Battle-Rattle Shaman", "Bear Cub"] } [.pick ["Bear Cub"], .yes, .attack ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 16],
  p "Dragonlord's Servant" { field := ["Dragonlord's Servant"], hand := ["Shivan Dragon"] } [.cast "Shivan Dragon"] fun r => [onField r "Shivan Dragon" == 1, tappedLands r == 5],
  p "Goblin Oriflamme" { field := ["Goblin Oriflamme", "Bear Cub"] } [.attack ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 17],
  p "Goblin Smuggler" { field := ["Goblin Smuggler", "Bear Cub"], theirs := ["Savannah Lions"] } [.use "Goblin Smuggler", .pick ["Bear Cub"]] fun r => [!canBlock r "Savannah Lions" "Bear Cub"],
  p "Kargan Dragonrider" { field := ["Kargan Dragonrider"] } [] fun r => [!r.has "Kargan Dragonrider" .flying],
  p "Kargan Dragonrider with a Dragon" { field := ["Kargan Dragonrider", "Shivan Dragon"] } [] fun r => [r.has "Kargan Dragonrider" .flying],
  p "Kindled Fury" { field := ["Bear Cub"], hand := ["Kindled Fury"] } [.cast "Kindled Fury", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 2), r.has "Bear Cub" .firstStrike],
  p "Raging Redcap" { field := ["Raging Redcap"] } [.attack ["Raging Redcap"], .wait .endCombat] fun r => [r.life 1 == 18],
  p "Rapacious Dragon" { hand := ["Rapacious Dragon"] } [.cast "Rapacious Dragon"] fun r => [onField r "Treasure" == 2, r.has "Rapacious Dragon" .flying],
  p "Scorching Dragonfire" { hand := ["Scorching Dragonfire"], theirs := ["Bear Cub"] } [.cast "Scorching Dragonfire", .pick ["Bear Cub"]] fun r => [exiled r "Bear Cub" == 1],
  p "Seize the Spoils" { hand := ["Seize the Spoils", "Opt"] } [.cast "Seize the Spoils"] fun r => [yard r "Opt" == 1, r.handSize 0 == 2, onField r "Treasure" == 1],
  p "Skyraker Giant" { field := ["Skyraker Giant"], theirs := ["Serra Angel"] } [] fun r => [canBlock r "Skyraker Giant" "Serra Angel"],
  p "Terror of Mount Velus" { field := ["Bear Cub"], hand := ["Terror of Mount Velus"] } [.cast "Terror of Mount Velus", .resolve, .attack ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 16],
  p "Volley Veteran" { field := ["Swab Goblin"], hand := ["Volley Veteran"], theirs := ["Bear Cub"] } [.cast "Volley Veteran", .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1],
  p "Volley Veteran alone" { hand := ["Volley Veteran"], theirs := ["Bear Cub"] } [.cast "Volley Veteran", .pick ["Bear Cub"]] fun r => [onField r "Volley Veteran" == 1, onField r "Bear Cub" == 1],
  p "Crash Through" { field := ["Bear Cub"], hand := ["Crash Through"] } [.cast "Crash Through"] fun r => [r.has "Bear Cub" .trample, r.handSize 0 == 1],
  p "Dragonmaster Outcast" { field := ["Dragonmaster Outcast"] } [.wait .upkeep, .wait .draw true] fun r => [r.pt "Dragon" == some (5, 5)],
  p "Ghitu Lavarunner" { hand := ["Ghitu Lavarunner"], yard := ["Opt", "Stab"] } [.cast "Ghitu Lavarunner", .resolve, .attack ["Ghitu Lavarunner"], .wait .endCombat] fun r => [r.life 1 == 18],
  p "Lathliss, Dragon Queen" { field := ["Lathliss, Dragon Queen"], hand := ["Shivan Dragon"] } [.cast "Shivan Dragon", .resolve, .use "Lathliss, Dragon Queen"]
    fun r => [onField r "Dragon" == 1, r.pt "Dragon" == some (6, 5), r.pt "Shivan Dragon" == some (6, 5), r.pt "Lathliss, Dragon Queen" == some (7, 6)],
  p "Ravenous Giant" { field := ["Ravenous Giant"] } [.wait .upkeep, .wait .draw true] fun r => [r.life 0 == 19],
  p "Redcap Gutter-Dweller enters" { hand := ["Redcap Gutter-Dweller"], theirs := ["Bear Cub"] } [.cast "Redcap Gutter-Dweller"] fun r => [onField r "Rat" == 2, !canBlock r "Rat" "Bear Cub"],
  p "Redcap Gutter-Dweller at upkeep" { field := ["Redcap Gutter-Dweller", "Bear Cub"], library := ["Opt"] } [.wait .upkeep, .yes, .wait .draw true, .cast "Opt"]
    fun r => [r.counters "Redcap Gutter-Dweller" .p1p1 == 1, yard r "Bear Cub" == 1, yard r "Opt" == 1],
  p "Stromkirk Noble" { field := ["Stromkirk Noble"], theirs := ["Dauntless Veteran", "Bear Cub"] } [.attack ["Stromkirk Noble"], .wait .endCombat]
    fun r => [r.counters "Stromkirk Noble" .p1p1 == 1, !canBlock r "Dauntless Veteran" "Stromkirk Noble", canBlock r "Bear Cub" "Stromkirk Noble"],
  p "Viashino Pyromancer" { hand := ["Viashino Pyromancer"] } (.cast "Viashino Pyromancer" :: me) fun r => [r.life 1 == 18],
  p "Guttersnipe" { field := ["Guttersnipe"], hand := ["Opt"] } [.cast "Opt"] fun r => [r.life 1 == 18],
  p "Impact Tremors" { field := ["Impact Tremors"], hand := ["Resolute Reinforcements"] } [.cast "Resolute Reinforcements"] fun r => [r.life 1 == 18] ]

private def green2 : List Test := [
  p "Ambush Wolf" { hand := ["Ambush Wolf"], theirYard := ["Bear Cub"] } [.wait .upkeep, .cast "Ambush Wolf", .pick ["Bear Cub"]] fun r => [exiled r "Bear Cub" == 1],
  p "Apothecary Stomper, counters" { field := ["Bear Cub"], hand := ["Apothecary Stomper"] } [.cast "Apothecary Stomper", .pick ["mode 0"], .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (4, 4)],
  p "Apothecary Stomper, life" { hand := ["Apothecary Stomper"] } [.cast "Apothecary Stomper", .pick ["mode 1"]] fun r => [r.life 0 == 24],
  p "Beast-Kin Ranger" { field := ["Beast-Kin Ranger"], hand := ["Bear Cub"] } [.cast "Bear Cub"] fun r => [r.pt "Beast-Kin Ranger" == some (4, 3)],
  p "Cackling Prowler" { field := ["Cackling Prowler", "Savannah Lions"], hand := ["Stab"] } (aDeath ++ [.wait .upkeep]) fun r => [r.counters "Cackling Prowler" .p1p1 == 1],
  p "Cackling Prowler without a death" { field := ["Cackling Prowler"] } [.wait .upkeep] fun r => [r.counters "Cackling Prowler" .p1p1 == 0, r.game.turn == 6],
  p "Eager Trufflesnout" { field := ["Eager Trufflesnout"] } [.attack ["Eager Trufflesnout"], .wait .endCombat] fun r => [onField r "Food" == 1, r.life 1 == 16],
  p "Elfsworn Giant" { field := ["Elfsworn Giant"], hand := ["Forest"] } [.play "Forest"] fun r => [r.pt "Elf Warrior" == some (1, 1)],
  p "Elvish Regrower" { hand := ["Elvish Regrower"], yard := ["Opt", "Goldvein Pick"] } [.cast "Elvish Regrower", .pick ["Goldvein Pick"]] fun r => [inHand r "Goldvein Pick" == 1],
  p "Loot, Exuberant Explorer" { field := ["Loot, Exuberant Explorer"], hand := ["Forest", "Island"], library := ["Opt", "Serra Angel"] }
    [.play "Forest", .play "Island", .use "Loot, Exuberant Explorer", .pick ["Serra Angel"]] fun r => [landCount r == 17, onField r "Serra Angel" == 1],
  p "Needletooth Pack" { field := ["Needletooth Pack", "Savannah Lions"], hand := ["Stab"] } (aDeath ++ [.pick ["Needletooth Pack"], .wait .upkeep]) fun r => [r.counters "Needletooth Pack" .p1p1 == 2],
  p "Preposterous Proportions" { field := ["Bear Cub"], hand := ["Preposterous Proportions"] } [.cast "Preposterous Proportions"] fun r => [r.pt "Bear Cub" == some (12, 12), r.has "Bear Cub" .vigilance],
  p "Sylvan Scavenging makes a Raccoon" { field := ["Sylvan Scavenging", "Serra Angel"] } [.pick ["mode 1"], .wait .upkeep] fun r => [r.pt "Raccoon" == some (3, 3)],
  p "Sylvan Scavenging grows" { field := ["Sylvan Scavenging", "Bear Cub"] } [.pick ["mode 0"], .pick ["Bear Cub"], .wait .upkeep] fun r => [r.pt "Bear Cub" == some (3, 3)],
  p "Treetop Snarespinner" { field := ["Treetop Snarespinner", "Bear Cub"] } [.use "Treetop Snarespinner", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3), tappedLands r == 3],
  p "Affectionate Indrik" { hand := ["Affectionate Indrik"], theirs := ["Bear Cub"] } [.cast "Affectionate Indrik", .pick ["Bear Cub"], .yes]
    fun r => [yard r "Bear Cub" == 1, (r.named .battlefield "Affectionate Indrik").any fun o => (r.game.obj o).damage == 2],
  p "Bite Down" { field := ["Serra Angel"], hand := ["Bite Down"], theirs := ["Shivan Dragon", "Bear Cub"] } [.cast "Bite Down", .pick ["Serra Angel"], .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1, (r.named .battlefield "Serra Angel").any fun o => (r.game.obj o).damage == 0],
  p "Blanchwood Armor" { field := ["Bear Cub"], hand := ["Blanchwood Armor", "Forest"] } [.cast "Blanchwood Armor", .pick ["Bear Cub"], .resolve, .play "Forest"] fun r => [r.pt "Bear Cub" == some (6, 6)],
  p "Broken Wings" { hand := ["Broken Wings"], theirs := ["Bear Cub", "Serra Angel"] } [.cast "Broken Wings", .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1],
  p "Dwynen's Elite" { field := ["Elvish Archdruid"], hand := ["Dwynen's Elite"] } [.cast "Dwynen's Elite"] fun r => [r.pt "Elf Warrior" == some (2, 2), r.pt "Dwynen's Elite" == some (3, 3)],
  p "Dwynen's Elite alone" { hand := ["Dwynen's Elite"] } [.cast "Dwynen's Elite"] fun r => [onField r "Elf Warrior" == 0, r.pt "Dwynen's Elite" == some (2, 2)],
  p "Elvish Archdruid" { field := ["Elvish Archdruid", "Dwynen's Elite", "Imperious Perfect"], hand := ["Elvish Archdruid"], noLands := true } [.cast "Elvish Archdruid"] fun r => [onField r "Elvish Archdruid" == 2, r.pt "Dwynen's Elite" == some (5, 5)],
  p "Garruk's Uprising" { field := ["Serra Angel"], hand := ["Garruk's Uprising", "Rampaging Baloths", "Healer's Hawk"] } [.cast "Garruk's Uprising", .resolve, .cast "Rampaging Baloths", .resolve, .cast "Healer's Hawk"]
    fun r => [r.handSize 0 == 2, r.has "Serra Angel" .trample],
  p "Grow from the Ashes, kicked" { hand := ["Grow from the Ashes"], library := ["Opt", "Forest", "Island"] } [.cast "Grow from the Ashes", .yes, .pick ["Forest", "Island"]] fun r => [landCount r == 17, tappedLands r == 5],
  p "Grow from the Ashes, not kicked" { hand := ["Grow from the Ashes"], library := ["Opt", "Forest", "Island"] } [.cast "Grow from the Ashes", .no, .pick ["Island"]] fun r => [landCount r == 16, tappedLands r == 3],
  p "Nessian Hornbeetle" { field := ["Nessian Hornbeetle", "Serra Angel"] } [.wait .endCombat] fun r => [r.counters "Nessian Hornbeetle" .p1p1 == 1],
  p "Nessian Hornbeetle alone" { field := ["Nessian Hornbeetle", "Bear Cub"] } [.wait .endCombat] fun r => [r.game.step == .main2, r.pt "Nessian Hornbeetle" == some (2, 2)],
  p "Overrun" { field := ["Bear Cub"], hand := ["Overrun"] } [.cast "Overrun"] fun r => [r.pt "Bear Cub" == some (5, 5), r.has "Bear Cub" .trample],
  p "Reclamation Sage" { hand := ["Reclamation Sage"], theirs := ["Goldvein Pick"] } [.cast "Reclamation Sage", .pick ["Goldvein Pick"], .yes] fun r => [yard r "Goldvein Pick" == 1],
  p "Wary Thespian" { hand := ["Wary Thespian", "Stab"], library := ["Opt", "Cancel"] } [.cast "Wary Thespian", .pick ["Opt"], .resolve, .cast "Stab", .pick ["Wary Thespian"], .pick ["Cancel"]] fun r => [yard r "Opt" == 1, yard r "Cancel" == 1],
  p "Joraga Invocation" { field := ["Bear Cub"], hand := ["Joraga Invocation"] } [.cast "Joraga Invocation"] fun r => [r.pt "Bear Cub" == some (5, 5)],
  p "New Horizons" { field := ["Bear Cub"], hand := ["New Horizons"] } [.cast "New Horizons", .pick ["Island"], .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), (r.named .battlefield "Island").any fun o => (r.game.env.abilities o).length == 2],
  p "Tajuru Pathwarden" { field := ["Tajuru Pathwarden"] } [.attack ["Tajuru Pathwarden"], .wait .endCombat] fun r => [r.life 1 == 15, !r.tapped "Tajuru Pathwarden"],
  p "Thornweald Archer" { field := ["Thornweald Archer"], theirs := ["Serra Angel"] } [] fun r => [canBlock r "Thornweald Archer" "Serra Angel", r.has "Thornweald Archer" .deathtouch],
  p "Thrashing Brontodon" { field := ["Thrashing Brontodon"], theirs := ["Phyrexian Arena"] } [.use "Thrashing Brontodon", .pick ["Phyrexian Arena"]] fun r => [yard r "Phyrexian Arena" == 1, yard r "Thrashing Brontodon" == 1],
  p "Wildheart Invoker" { field := ["Wildheart Invoker", "Bear Cub"] } [.use "Wildheart Invoker", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (7, 7), r.has "Bear Cub" .trample, tappedLands r == 8],
  p "Circuitous Route" { hand := ["Circuitous Route"], library := ["Opt", "Forest", "Azorius Guildgate"] } [.cast "Circuitous Route", .pick ["Forest", "Azorius Guildgate"]] fun r => [landCount r == 17, tappedLands r == 6],
  p "Fierce Empath" { hand := ["Fierce Empath"], library := ["Bear Cub", "Shivan Dragon"] } [.cast "Fierce Empath", .yes, .pick ["Shivan Dragon"]] fun r => [inHand r "Shivan Dragon" == 1],
  p "Gnarlback Rhino" { field := ["Gnarlback Rhino"], hand := ["Giant Growth"] } [.cast "Giant Growth", .pick ["Gnarlback Rhino"]] fun r => [r.pt "Gnarlback Rhino" == some (7, 7), r.handSize 0 == 1],
  p "Heroes' Bane enters" { hand := ["Heroes' Bane"] } [.cast "Heroes' Bane"] fun r => [r.pt "Heroes' Bane" == some (4, 4)],
  p "Heroes' Bane grows" { field := ["Heroes' Bane"] } [.use "Heroes' Bane"] (fun r => [r.pt "Heroes' Bane" == some (8, 8)]) (fix := withCounters "Heroes' Bane" .p1p1 4),
  p "Mold Adder" { field := ["Mold Adder"], theirHand := ["Opt", "Giant Growth"], theirs := ["Bear Cub"] } [.yes] (fun r => [r.counters "Mold Adder" .p1p1 == 1]) [.cast "Opt", .resolve, .cast "Giant Growth", .pick ["Bear Cub"]],
  p "Primeval Bounty" { field := ["Primeval Bounty"], hand := ["Bear Cub", "Opt", "Forest"] } [.cast "Bear Cub", .resolve, .cast "Opt", .pick ["Bear Cub"], .resolve, .play "Forest"]
    fun r => [r.pt "Beast" == some (3, 3), r.pt "Bear Cub" == some (5, 5), r.life 0 == 23],
  p "Rampaging Baloths" { field := ["Rampaging Baloths"], hand := ["Forest"] } [.play "Forest"] fun r => [r.pt "Beast" == some (4, 4)],
  p "Springbloom Druid" { hand := ["Springbloom Druid"], library := ["Forest", "Island"] } [.cast "Springbloom Druid", .yes, .pick ["Swamp"], .pick ["Forest", "Island"]] fun r => [landCount r == 16, yard r "Swamp" == 1],
  p "Surrak, the Hunt Caller" { field := ["Surrak, the Hunt Caller", "Serra Angel"], hand := ["Bear Cub"] } [.cast "Bear Cub", .resolve, .pick ["Bear Cub"], .attack ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 18],
  p "Imperious Perfect" { field := ["Imperious Perfect"] } [.use "Imperious Perfect"] fun r => [r.pt "Elf Warrior" == some (2, 2)],
  p "Pelakka Wurm" { hand := ["Pelakka Wurm", "Hero's Downfall"] } [.cast "Pelakka Wurm", .resolve, .cast "Hero's Downfall", .pick ["Pelakka Wurm"]] fun r => [r.life 0 == 27, r.handSize 0 == 1] ]

private def other2 : List Test := [
  p "Ashroot Animist" { field := ["Ashroot Animist", "Bear Cub"] } [.attack ["Ashroot Animist", "Bear Cub"], .pick ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 10, r.pt "Bear Cub" == some (6, 6), r.has "Bear Cub" .trample],
  p "Dreadwing Scavenger" { hand := ["Dreadwing Scavenger", "Forest"], library := ["Stab"], yard := ["Opt", "Opt", "Opt", "Opt", "Opt", "Opt"] } [.cast "Dreadwing Scavenger", .pick ["Forest"]]
    fun r => [inHand r "Stab" == 1, r.pt "Dreadwing Scavenger" == some (3, 3), r.has "Dreadwing Scavenger" .deathtouch],
  p "Dreadwing Scavenger attacks" { field := ["Dreadwing Scavenger"], hand := ["Forest"], library := ["Stab"] } [.attack ["Dreadwing Scavenger"], .pick ["Forest"], .wait .endCombat] fun r => [inHand r "Stab" == 1, r.life 1 == 18],
  p "Wardens of the Cycle, a card" { field := ["Wardens of the Cycle", "Savannah Lions"], hand := ["Stab"] } (aDeath ++ [.pick ["mode 1"], .wait .upkeep]) fun r => [r.life 0 == 19, r.handSize 0 == 1],
  p "Wardens of the Cycle, life" { field := ["Wardens of the Cycle", "Savannah Lions"], hand := ["Stab"] } (aDeath ++ [.pick ["mode 0"], .wait .upkeep]) fun r => [r.life 0 == 22, r.handSize 0 == 0],
  p "Scrawling Crawler" { field := ["Scrawling Crawler"] } [.wait .upkeep, .wait .draw true] fun r => [r.life 1 == 18, r.life 0 == 20, r.handSize 0 == 2, r.handSize 1 == 2],
  p "Balmor, Battlemage Captain" { field := ["Balmor, Battlemage Captain", "Bear Cub"], hand := ["Opt"] } [.cast "Opt"] fun r => [r.pt "Bear Cub" == some (3, 2), r.has "Bear Cub" .trample, r.pt "Balmor, Battlemage Captain" == some (2, 3)],
  p "Empyrean Eagle" { field := ["Empyrean Eagle", "Healer's Hawk", "Bear Cub"] } [] fun r => [r.pt "Healer's Hawk" == some (2, 2), r.pt "Bear Cub" == some (2, 2), r.pt "Empyrean Eagle" == some (2, 3)],
  p "Good-Fortune Unicorn" { field := ["Good-Fortune Unicorn"], hand := ["Bear Cub"] } [.cast "Bear Cub"] fun r => [r.counters "Bear Cub" .p1p1 == 1],
  p "Heroic Reinforcements" { field := ["Bear Cub"], hand := ["Heroic Reinforcements"] } [.cast "Heroic Reinforcements", .resolve, .attack ["Soldier", "Soldier", "Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 13],
  p "Lathril, Blade of the Elves attacks" { field := ["Lathril, Blade of the Elves"] } [.attack ["Lathril, Blade of the Elves"], .wait .endCombat] fun r => [r.life 1 == 18, onField r "Elf Warrior" == 2],
  p "Lathril, Blade of the Elves with ten Elves" { field := "Lathril, Blade of the Elves" :: List.replicate 10 "Llanowar Elves" } [.use "Lathril, Blade of the Elves"] fun r => [r.life 1 == 10, r.life 0 == 30, r.tapped "Llanowar Elves"],
  p "Ruby, Daring Tracker" { field := ["Ruby, Daring Tracker", "Serra Angel"] } [.attack ["Ruby, Daring Tracker"], .wait .endCombat] fun r => [r.life 1 == 17],
  p "Tatyova, Benthic Druid" { field := ["Tatyova, Benthic Druid"], hand := ["Forest"] } [.play "Forest"] fun r => [r.life 0 == 21, r.handSize 0 == 1],
  p "Drogskol Reaver" { field := ["Drogskol Reaver"] } [.attack ["Drogskol Reaver"], .wait .endCombat] fun r => [r.life 1 == 14, r.life 0 == 26, r.handSize 0 == 2],
  p "Immersturm Predator" { field := ["Immersturm Predator", "Bear Cub"], theirYard := ["Opt"] } [.attack ["Immersturm Predator"], .pick ["Opt"], .wait .endCombat, .use "Immersturm Predator"]
    fun r => [exiled r "Opt" == 1, r.counters "Immersturm Predator" .p1p1 == 1, yard r "Bear Cub" == 1, r.has "Immersturm Predator" .indestructible],
  p "Mortify" { hand := ["Mortify"], theirs := ["Phyrexian Arena"] } [.cast "Mortify", .pick ["Phyrexian Arena"]] fun r => [yard r "Phyrexian Arena" == 1],
  p "Burnished Hart" { field := ["Burnished Hart"], library := ["Forest", "Opt", "Island"] } [.use "Burnished Hart", .pick ["Forest", "Island"]] fun r => [landCount r == 17, tappedLands r == 5, yard r "Burnished Hart" == 1],
  p "Campus Guide" { hand := ["Campus Guide"], library := ["Opt", "Forest"] } [.cast "Campus Guide", .yes, .pick ["Forest"]] fun r => [top r == "Forest"],
  p "Heraldic Banner" { field := ["Swab Goblin", "Bear Cub"], hand := ["Heraldic Banner"] } [.cast "Heraldic Banner", .pick ["red"]] fun r => [r.pt "Swab Goblin" == some (3, 2), r.pt "Bear Cub" == some (2, 2)],
  p "Meteor Golem" { hand := ["Meteor Golem"], theirs := ["Goldvein Pick"] } [.cast "Meteor Golem", .pick ["Goldvein Pick"]] fun r => [yard r "Goldvein Pick" == 1],
  p "Solemn Simulacrum" { hand := ["Solemn Simulacrum", "Stab"], library := ["Opt", "Forest"] } [.cast "Solemn Simulacrum", .yes, .pick ["Forest"], .resolve, .cast "Stab", .pick ["Solemn Simulacrum"], .yes] fun r => [landCount r == 16, tappedLands r == 6, r.handSize 0 == 1],
  p "Swiftfoot Boots" { field := ["Swiftfoot Boots"], hand := ["Bear Cub"] } [.cast "Bear Cub", .resolve, .use "Swiftfoot Boots", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 18, r.has "Bear Cub" .hexproof],
  p "Goblin Firebomb" { field := ["Goblin Firebomb"], theirs := ["Phyrexian Arena"] } [.use "Goblin Firebomb", .pick ["Phyrexian Arena"]] fun r => [yard r "Phyrexian Arena" == 1, yard r "Goblin Firebomb" == 1, tappedLands r == 7],
  p "Pirate's Cutlass" { field := ["Kitesail Corsair", "Bear Cub"], hand := ["Pirate's Cutlass"] } [.cast "Pirate's Cutlass", .pick ["Kitesail Corsair"]] fun r => [r.pt "Kitesail Corsair" == some (4, 2)],
  p "Basilisk Collar" { field := ["Basilisk Collar", "Bear Cub"] } [.use "Basilisk Collar", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat] fun r => [r.life 0 == 22, r.has "Bear Cub" .deathtouch],
  p "Diamond Mare" { hand := ["Diamond Mare", "Opt", "Bear Cub"] } [.cast "Diamond Mare", .pick ["blue"], .resolve, .cast "Opt", .resolve, .cast "Bear Cub"] fun r => [r.life 0 == 21],
  p "Feldon's Cane" { field := ["Feldon's Cane"], yard := ["Opt", "Stab"] } [.use "Feldon's Cane"] fun r => [yard r "Opt" == 0, inLibrary r "Opt" == 1, inLibrary r "Stab" == 1, exiled r "Feldon's Cane" == 1],
  p "Fireshrieker" { field := ["Fireshrieker", "Bear Cub"] } [.use "Fireshrieker", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 16],
  p "Soul-Guide Lantern" { hand := ["Soul-Guide Lantern"], yard := ["Forest"], theirYard := ["Opt", "Stab"] } [.cast "Soul-Guide Lantern", .pick ["Opt"], .resolve, .use "Soul-Guide Lantern"] fun r => [exiled r "Opt" == 1, exiled r "Stab" == 1, yard r "Forest" == 1],
  p "Soul-Guide Lantern, a card" { field := ["Soul-Guide Lantern"], theirYard := ["Opt"] } [.use "Soul-Guide Lantern" 1] fun r => [yard r "Opt" == 1, r.handSize 0 == 1],
  p "Three Tree Mascot" { field := ["Three Tree Mascot", "Death Baron"] } [] fun r => [r.pt "Three Tree Mascot" == some (3, 2)],
  p "Expedition Map" { field := ["Expedition Map"], library := ["Opt", "Rogue's Passage"] } [.use "Expedition Map", .pick ["Rogue's Passage"]] fun r => [inHand r "Rogue's Passage" == 1],
  p "Gilded Lotus" { field := ["Gilded Lotus"], hand := ["Tempest Djinn"], noLands := true } [.cast "Tempest Djinn"] fun r => [onField r "Tempest Djinn" == 1],
  p "Hedron Archive, mana" { field := ["Hedron Archive"], hand := ["Campus Guide"], noLands := true } [.cast "Campus Guide"] fun r => [onField r "Campus Guide" == 1],
  p "Hedron Archive, cards" { field := ["Hedron Archive"] } [.use "Hedron Archive"] fun r => [r.handSize 0 == 2, yard r "Hedron Archive" == 1],
  p "Cryptic Caves" { field := ["Cryptic Caves"] } [.use "Cryptic Caves"] fun r => [r.handSize 0 == 1, yard r "Cryptic Caves" == 1] ]

/-- A dual land enters tapped, does what it does on entering, and makes mana of both its colors. -/
private def dual (land : String) (a b : Color) (answer : List Say) (onEntry : Result → Bool) : Test :=
  let one : Color → String
    | .white => "Healer's Hawk" | .blue => "Spectral Sailor" | .black => "Pulse Tracker"
    | .red => "Fanatical Firebrand" | .green => "Llanowar Elves"
  p land { field := [land, land], hand := [land, one a, one b], library := ["Opt"], noLands := true }
    ([.cast (one a), .resolve, .cast (one b), .resolve, .play land] ++ answer)
    fun r => [onField r (one a) == 1, onField r (one b) == 1, tappedLands r == 3, onEntry r]

private def duals : List Test :=
  let gain (r : Result) := r.life 0 == 21
  let scry (r : Result) := top r == "Wastes" && inLibrary r "Opt" == 1
  let plain (r : Result) := r.life 0 == 20 && top r == "Opt"
  (([("Bloodfell Caves", .black, .red), ("Blossoming Sands", .green, .white), ("Dismal Backwater", .blue, .black),
    ("Jungle Hollow", .black, .green), ("Rugged Highlands", .red, .green), ("Scoured Barrens", .white, .black),
    ("Swiftwater Cliffs", .blue, .red), ("Thornwood Falls", .green, .blue), ("Tranquil Cove", .white, .blue),
    ("Wind-Scarred Crag", .red, .white)] : List (String × Color × Color)).map fun (n, a, b) => dual n a b [] gain) ++
  (([("Temple of Abandon", .red, .green), ("Temple of Deceit", .blue, .black), ("Temple of Enlightenment", .white, .blue),
    ("Temple of Epiphany", .blue, .red), ("Temple of Malady", .black, .green), ("Temple of Malice", .black, .red),
    ("Temple of Mystery", .green, .blue), ("Temple of Plenty", .green, .white), ("Temple of Silence", .white, .black),
    ("Temple of Triumph", .red, .white)] : List (String × Color × Color)).map fun (n, a, b) => dual n a b [.pick ["Opt"]] scry) ++
  (([("Azorius Guildgate", .white, .blue), ("Boros Guildgate", .red, .white), ("Dimir Guildgate", .blue, .black),
    ("Golgari Guildgate", .black, .green), ("Gruul Guildgate", .red, .green), ("Izzet Guildgate", .blue, .red),
    ("Orzhov Guildgate", .white, .black), ("Rakdos Guildgate", .black, .red), ("Selesnya Guildgate", .green, .white),
    ("Simic Guildgate", .green, .blue)] : List (String × Color × Color)).map fun (n, a, b) => dual n a b [] plain)

/-- Cards that other scenarios use only in passing. -/
private def passing : List Test := [
  p "Gleaming Barrier" { field := ["Gleaming Barrier"], hand := ["Hero's Downfall"] } [.cast "Hero's Downfall", .pick ["Gleaming Barrier"]] fun r => [onField r "Treasure" == 1],
  p "Juggernaut must attack" { field := ["Juggernaut"], theirs := ["Rune-Sealed Wall", "Bear Cub"] } [.wait .endCombat]
    fun r => [r.life 1 == 15, !canBlock r "Rune-Sealed Wall" "Juggernaut", canBlock r "Bear Cub" "Juggernaut"],
  p "Rogue's Passage" { field := ["Rogue's Passage", "Bear Cub"], theirs := ["Savannah Lions"] } [.use "Rogue's Passage", .pick ["Bear Cub"]] fun r => [!canBlock r "Savannah Lions" "Bear Cub", tappedLands r == 5],
  p "Cloudblazer" { hand := ["Cloudblazer"] } [.cast "Cloudblazer"] fun r => [r.life 0 == 22, r.handSize 0 == 2],
  p "Crypt Feaster with threshold" { field := ["Crypt Feaster"], yard := List.replicate 7 "Opt" } [.attack ["Crypt Feaster"], .wait .endCombat] fun r => [r.life 1 == 15],
  p "Crypt Feaster without threshold" { field := ["Crypt Feaster"], yard := List.replicate 6 "Opt" } [.attack ["Crypt Feaster"], .wait .endCombat] fun r => [r.life 1 == 17],
  p "Infestation Sage" { field := ["Infestation Sage"], hand := ["Stab"] } [.cast "Stab", .pick ["Infestation Sage"]] fun r => [r.pt "Insect" == some (1, 1), r.has "Insect" .flying],
  p "Felidar Savior" { field := ["Bear Cub", "Savannah Lions"], hand := ["Felidar Savior"] } [.cast "Felidar Savior", .pick ["Bear Cub", "Savannah Lions"]] fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Savannah Lions" == some (3, 2)],
  p "Giada, Font of Hope" { field := ["Giada, Font of Hope", "Dazzling Angel", "Plains", "Plains", "Plains", "Plains"], hand := ["Serra Angel"], noLands := true }
    [.cast "Serra Angel"] fun r => [r.counters "Serra Angel" .p1p1 == 2, tappedLands r == 4],
  p "Carnelian Orb of Dragonkind" { field := ["Carnelian Orb of Dragonkind", "Dragonlord's Servant", "Swiftwater Cliffs", "Wind-Scarred Crag", "Rugged Highlands", "Bloodfell Caves"], hand := ["Shivan Dragon"], noLands := true }
    [.cast "Shivan Dragon", .resolve, .attack ["Shivan Dragon"], .wait .endCombat] fun r => [r.life 1 == 15],
  p "Aggressive Mammoth" { field := ["Aggressive Mammoth", "Bear Cub"] } [] fun r => [r.has "Bear Cub" .trample, r.has "Aggressive Mammoth" .trample],
  p "Druid of the Cowl" { field := ["Druid of the Cowl"], hand := ["Llanowar Elves"], noLands := true } [.cast "Llanowar Elves"] fun r => [onField r "Llanowar Elves" == 1],
  p "Magnigoth Sentry" { field := ["Magnigoth Sentry"], theirs := ["Serra Angel"] } [] fun r => [canBlock r "Magnigoth Sentry" "Serra Angel"],
  p "Vampire Neonate" { field := ["Vampire Neonate"] } [.use "Vampire Neonate"] fun r => [r.life 1 == 19, r.life 0 == 21, tappedLands r == 2],
  p "Fog Bank" { field := ["Shivan Dragon"], theirs := ["Fog Bank"] } [.attack ["Shivan Dragon"], .wait .endCombat] (fun r => [onField r "Fog Bank" == 1, r.life 1 == 20, r.game.step == .main2, r.tapped "Shivan Dragon"]) [.block [("Fog Bank", "Shivan Dragon")]],
  p "Negate" { field := ["Bear Cub"], hand := ["Negate"], theirHand := ["Stab"] } [.cast "Negate", .pick ["Stab"]] (fun r => [onField r "Bear Cub" == 1, yard r "Stab" == 1]) [.cast "Stab", .pick ["Bear Cub"]],
  p "Elementalist Adept" { field := ["Elementalist Adept"], hand := ["Opt"] } [.cast "Opt"] fun r => [r.pt "Elementalist Adept" == some (3, 2)],
  p "Hinterland Sanctifier" { field := ["Hinterland Sanctifier"], hand := ["Bear Cub"] } [.cast "Bear Cub"] fun r => [r.life 0 == 21],
  p "Erudite Wizard" { field := ["Erudite Wizard"], hand := ["Quick Study"] } [.cast "Quick Study"] fun r => [r.counters "Erudite Wizard" .p1p1 == 1],
  p "Homunculus Horde" { field := ["Homunculus Horde"], hand := ["Quick Study"] } [.cast "Quick Study"] fun r => [onField r "Homunculus Horde" == 2],
  p "Mischievous Mystic" { field := ["Mischievous Mystic"], hand := ["Quick Study"] } [.cast "Quick Study"] fun r => [r.pt "Faerie" == some (1, 1), r.has "Faerie" .flying],
  p "Grappling Kraken" { field := ["Grappling Kraken"], hand := ["Forest"], theirs := ["Bear Cub"] } [.play "Forest", .pick ["Bear Cub"]] fun r => [r.tapped "Bear Cub", r.counters "Bear Cub" .stun == 1],
  p "Mindsparker" { field := ["Mindsparker"], theirHand := ["Opt", "Stab"] } [] (fun r => [r.life 1 == 18, yard r "Opt" == 1]) [.cast "Opt"],
  p "Taurean Mauler" { field := ["Taurean Mauler"], theirHand := ["Opt"] } [.yes] (fun r => [r.counters "Taurean Mauler" .p1p1 == 1]) [.cast "Opt"],
  p "Gratuitous Violence" { field := ["Gratuitous Violence", "Bear Cub"] } [.attack ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 16],
  p "Fynn, the Fangbearer" { field := ["Fynn, the Fangbearer"] } [.attack ["Fynn, the Fangbearer"], .wait .endCombat] fun r => [(r.game.player 1).counters.any fun (k, n) => k == .poison && n == 2],
  p "Zetalpa, Primal Dawn" { field := ["Zetalpa, Primal Dawn"], hand := ["Day of Judgment"] } [.attack ["Zetalpa, Primal Dawn"], .wait .main2, .cast "Day of Judgment"] fun r => [r.life 1 == 12, !r.tapped "Zetalpa, Primal Dawn", yard r "Day of Judgment" == 1, onField r "Zetalpa, Primal Dawn" == 1] ]

def moreCardTests : List Test := white2 ++ blue2 ++ black2 ++ red2 ++ green2 ++ other2 ++ passing ++ duals

end MTG.Test
