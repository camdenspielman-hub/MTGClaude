import MTG.Events

/-!
# Dungeons (309)

A dungeon card is a series of rooms.  Each room has a triggered ability, "When you move your venture
marker into this room, …", and arrows to the rooms below it.  The four dungeon cards that exist are
part of the rules: a player who ventures needs one of them.
-/

namespace MTG

@[cr "309.4" "309.4b" "309.4c"]
structure DungeonRoom where
  name : String
  body : Body
  /-- where the arrows lead, as positions in the list of rooms; none for the bottommost room -/
  next : List Nat
  deriving Inhabited

@[cr "309.1" "309.4"]
structure Dungeon where
  name : String
  /-- the topmost room comes first -/
  rooms : List DungeonRoom
  deriving Inhabited

namespace Dungeon

private def room (name : String) (e : Effect) (next : List Nat) (targets : List TargetSpec := []) :
    DungeonRoom := { name, body := Body.of e targets, next }
private def creature : Filter := .type .creature
private def targetCreature : List TargetSpec := [{ filter := some creature }]
private def t : Sel := .ref (.target 0)

def lostMine : Dungeon := { name := "Lost Mine of Phandelver", rooms := [
  room "Cave Entrance" (.scry 1) [1, 2],
  room "Goblin Lair" (.create .you 1 (Token.creature "Goblin" [.red] [.goblin] 1 1)) [3, 4],
  room "Mine Tunnels" (.create .you 1 Token.treasure) [4, 5],
  room "Storeroom" (.putCounters t .p1p1 1) [6] targetCreature,
  room "Dark Pool" (.loseLife .opponents 1 >> .gainLife .you 1) [6],
  room "Fungi Cavern" (.modify t [.modPT (-4) 0] .untilYourNextTurn) [6] targetCreature,
  room "Temple of Dumathoin" (.draw .you 1) []] }

def madMage : Dungeon := { name := "Dungeon of the Mad Mage", rooms := [
  room "Yawning Portal" (.gainLife .you 1) [1],
  room "Dungeon Level" (.scry 1) [2, 3],
  room "Goblin Bazaar" (.create .you 1 Token.treasure) [4],
  room "Twisted Caverns" (.modify t [.quality .cantAttack] .untilYourNextTurn) [4] targetCreature,
  room "Lost Level" (.scry 2) [5, 6],
  room "Runestone Caverns"
    (.exileTop .you 2 >> .mayPlay (.ref .it) { zone := .exile, lands := true } .forever) [7],
  room "Muiral's Graveyard" (.create .you 2 (Token.creature "Skeleton" [.black] [.skeleton] 1 1)) [7],
  room "Deep Mines" (.scry 3) [8],
  room "Mad Wizard's Lair" (.draw .you 3 >> .castFree (.ref .it) 1) []] }

private def theAtropal : Face :=
  let t := Token.creature "The Atropal" [.black] [.god, .horror] 4 4
  { t with line := { t.line with supertypes := [.legendary] }
           abilities := [.keyword { kind := .deathtouch }] }

def tomb : Dungeon := { name := "Tomb of Annihilation", rooms := [
  room "Trapped Entry" (.loseLife .each 1) [1, 2],
  room "Veils of Fear"
    (.eachPlayer .each (.mayDo .current (.discard .current 1) .skip (.loseLife .current 2))) [3],
  room "Oubliette" (.discard .you 1 >> .sacrifice .you 1 (.type .artifact) >>
    .sacrifice .you 1 creature >> .sacrifice .you 1 (.type .land)) [4],
  room "Sandfall Cell" (.eachPlayer .each (.mayPay .current
    [.sacrifice 1 (.type .artifact ||| creature ||| .type .land)] .skip (.loseLife .current 2))) [4],
  room "Cradle of the Death God" (.create .you 1 theAtropal) []] }

/-- This dungeon can be entered only by venturing into it by name, which is what the initiative
does. -/
def undercity : Dungeon := { name := "Undercity", rooms := [
  room "Secret Entrance" (.search .you (.supertype .basic &&& .type .land) 1 .hand) [1, 2],
  room "Forge" (.putCounters t .p1p1 2) [3, 4] targetCreature,
  room "Lost Well" (.scry 2) [4, 5],
  room "Trap!" (.loseLife (.target 0) 5) [6] [{ players := some .each }],
  room "Arena" (.goad t) [6, 7] targetCreature,
  room "Stash" (.create .you 1 Token.treasure) [7],
  room "Archives" (.draw .you 1) [8],
  room "Catacombs" (.create .you 1
    { Token.creature "Skeleton" [.black] [.skeleton] 4 1 with
      abilities := [.keyword { kind := .menace }] }) [8],
  room "Throne of the Dead Three"
    (.consider (.top .you 10) >> .note 0 >>
      .chooseObjects .you .library (creature &&& .is (.noted 0)) 0 1 >>
      .toBattlefield (.ref .it) (counters := [(.p1p1, 3)]) >>
      .modify (.ref .it) [.addAbility (.keyword { kind := .hexproof })] .untilYourNextTurn >>
      .shuffle .you) []] }

def all : List Dungeon := [lostMine, madMage, tomb, undercity]

/-- The dungeon a dungeon card represents. -/
def ofCard (c : Card) : Option Dungeon :=
  if c.front.line.types.contains .dungeon then all.find? (·.name == c.name) else none

/-- The object for a dungeon, put into the command zone when a player starts it. -/
@[cr "309.2" "309.2a" "309.2b" "309.2c"]
def card (d : Dungeon) : Card := { front := { name := d.name, line := { types := [.dungeon] } } }

end Dungeon

end MTG
