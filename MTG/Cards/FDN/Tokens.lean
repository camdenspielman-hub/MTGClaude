import MTG.Cards.Registry

/-! # Creature tokens made by Foundations cards -/

namespace MTG.Cards.FDN

def cat11 := tok "Cat" [.white] [.cat] 1 1
def cat22 := tok "Cat" [.white] [.cat] 2 2
def knight33 := tok "Knight" [.white] [.knight] 3 3
def rabbit11 := tok "Rabbit" [.white] [.rabbit] 1 1
def soldier11 := tok "Soldier" [.white] [.soldier] 1 1
def human11 := tok "Human" [.white] [.human] 1 1
def spirit11 := tok "Spirit" [.white] [.spirit] 1 1 [.flying]
def drake22 := tok "Drake" [.blue] [.drake] 2 2 [.flying]
def faerie11 := tok "Faerie" [.blue] [.faerie] 1 1 [.flying]
def fish11 := tok "Fish" [.blue] [.fish] 1 1
def ninja21 := tok "Ninja" [.blue] [.ninja] 2 1
def scionOfTheDeep : Face :=
  let t := tok "Scion of the Deep" [.blue] [.octopus] 8 8
  { t with line := { t.line with supertypes := [.legendary] } }
def komasCoil := tok "Koma's Coil" [.blue] [.serpent] 3 3
def rat11 := tok "Rat" [.black] [.rat] 1 1
def zombie22 := tok "Zombie" [.black] [.zombie] 2 2
def insect11 := tok "Insect" [.black, .green] [.insect] 1 1 [.flying]
def goblin11 := tok "Goblin" [.red] [.goblin] 1 1
def dragon44 := tok "Dragon" [.red] [.dragon] 4 4 [.flying]
def dragon55 := tok "Dragon" [.red] [.dragon] 5 5 [.flying]
def elfWarrior11 := tok "Elf Warrior" [.green] [.elf, .warrior] 1 1
def raccoon33 := tok "Raccoon" [.green] [.raccoon] 3 3

end MTG.Cards.FDN
