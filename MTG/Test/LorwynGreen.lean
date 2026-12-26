import MTG.Test.LorwynRed

/-! # Scenarios for Lorwyn Eclipsed: green cards -/

namespace MTG.Test
open MTG.Cards

def lorwynGreen : List Test := [
  p "Assert Perfection" { field := ["Bear Cub"], hand := ["Assert Perfection"], theirs := ["Diregraf Ghoul", "Serra Angel"] } [.cast "Assert Perfection", .pick ["Bear Cub"], .pick ["Serra Angel"]]
    fun r => [r.pt "Bear Cub" == some (3, 2), (r.named .battlefield "Serra Angel").all fun o => (r.game.obj o).damage == 3],
  p "Aurora Awakener" { field := ["Serra Angel"], hand := ["Aurora Awakener"], library := ["Opt", "Bear Cub", "Stab", "Forest", "Savannah Lions"] } [.cast "Aurora Awakener", .pick ["Bear Cub", "Forest"]]
    fun r => [onField r "Bear Cub" == 1, landCount r == 16, onTop r 1 == ["Savannah Lions"], inLibrary r "Opt" == 1, inLibrary r "Stab" == 1],
  p "Bloom Tender" { field := ["Bloom Tender", "Savannah Lions", "Swab Goblin", "Glamermite"], hand := ["Mistmeadow Council"], noLands := true } [.cast "Mistmeadow Council"]
    fun r => [inHand r "Mistmeadow Council" == 1],
  p "Bloom Tender, four colors" { field := ["Bloom Tender", "Savannah Lions", "Swab Goblin", "Glamermite"], hand := ["Doran, Besieged by Time", "Thoughtweft Lieutenant"], noLands := true } [.cast "Thoughtweft Lieutenant"]
    fun r => [onField r "Thoughtweft Lieutenant" == 1, r.tapped "Bloom Tender"],
  p "Blossoming Defense" { field := ["Bear Cub"], hand := ["Blossoming Defense"] } [.cast "Blossoming Defense", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (4, 4), r.has "Bear Cub" .hexproof],
  p "Bristlebane Battler" { hand := ["Bristlebane Battler", "Bear Cub"] } [.cast "Bristlebane Battler", .resolve, .cast "Bear Cub"] fun r => [r.pt "Bristlebane Battler" == some (2, 2)],
  p "Bristlebane Outrider" { field := ["Bristlebane Outrider"], hand := ["Bear Cub"], theirs := ["Savannah Lions", "Serra Angel"] } [.cast "Bear Cub"]
    fun r => [r.pt "Bristlebane Outrider" == some (5, 5), !canBlock r "Savannah Lions" "Bristlebane Outrider", canBlock r "Serra Angel" "Bristlebane Outrider"],
  p "Bristlebane Outrider alone" { hand := ["Bristlebane Outrider"] } [.cast "Bristlebane Outrider"] fun r => [r.pt "Bristlebane Outrider" == some (3, 5)],
  p "Celestial Reunion" { hand := ["Celestial Reunion"], library := ["Serra Angel", "Bear Cub", "Opt"] } [.cast "Celestial Reunion", .no, .num 2, .pick ["Bear Cub"]] fun r => [inHand r "Bear Cub" == 1, tappedLands r == 3],
  p "Celestial Reunion with kin" { field := ["Swab Goblin"], hand := ["Celestial Reunion", "Bile-Vial Boggart"], library := ["Serra Angel", "Boggart Prankster", "Opt"] }
    [.cast "Celestial Reunion", .yes, .num 2, .pick ["Boggart Prankster"]] fun r => [onField r "Boggart Prankster" == 1, inHand r "Bile-Vial Boggart" == 1],
  p "Celestial Reunion with other kin" { field := ["Swab Goblin"], hand := ["Celestial Reunion", "Bile-Vial Boggart"], library := ["Serra Angel", "Bear Cub", "Opt"] }
    [.cast "Celestial Reunion", .yes, .num 2, .pick ["Bear Cub"]] fun r => [inHand r "Bear Cub" == 1, onField r "Bear Cub" == 0],
  p "Champions of the Perfect" { hand := ["Champions of the Perfect", "Scarblade Scout", "Bear Cub", "Opt"] } [.cast "Champions of the Perfect", .pick ["Scarblade Scout"], .resolve, .cast "Bear Cub", .resolve]
    fun r => [exiled r "Scarblade Scout" == 1, r.handSize 0 == 2],
  p "Chomping Changeling" { hand := ["Chomping Changeling"], theirs := ["Phyrexian Arena"] } [.cast "Chomping Changeling", .pick ["Phyrexian Arena"]] fun r => [yard r "Phyrexian Arena" == 1],
  p "Crossroads Watcher" { field := ["Crossroads Watcher"], hand := ["Bear Cub"] } [.cast "Bear Cub"] fun r => [r.pt "Crossroads Watcher" == some (4, 3)],
  p "Dawn's Light Archer" { hand := ["Dawn's Light Archer"], theirs := ["Serra Angel"] } (theirMain ++ [.cast "Dawn's Light Archer"]) fun r => [r.has "Dawn's Light Archer" .reach, r.game.turn == 6],
  p "Dundoolin Weaver" { field := ["Bear Cub", "Savannah Lions"], hand := ["Dundoolin Weaver"], yard := ["Opt", "Phyrexian Arena"] } [.cast "Dundoolin Weaver", .pick ["Phyrexian Arena"]] fun r => [inHand r "Phyrexian Arena" == 1],
  p "Dundoolin Weaver with two creatures" { field := ["Bear Cub"], hand := ["Dundoolin Weaver"], yard := ["Phyrexian Arena"] } [.cast "Dundoolin Weaver"] fun r => [yard r "Phyrexian Arena" == 1],
  p "Formidable Speaker" { hand := ["Formidable Speaker", "Opt"], library := ["Forest", "Serra Angel"] } [.cast "Formidable Speaker", .yes, .pick ["Serra Angel"]] fun r => [yard r "Opt" == 1, inHand r "Serra Angel" == 1],
  p "Formidable Speaker untaps" { field := ["Formidable Speaker", "Bear Cub"] } [.use "Formidable Speaker", .pick ["Bear Cub"]] (fun r => [!r.tapped "Bear Cub", r.tapped "Formidable Speaker"]) (fix := tappedAtFirst "Bear Cub"),
  p "Gilt-Leaf's Embrace" { field := ["Bear Cub"], hand := ["Gilt-Leaf's Embrace"] } [.cast "Gilt-Leaf's Embrace", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (4, 2), r.has "Bear Cub" .trample, r.has "Bear Cub" .indestructible],
  p "Great Forest Druid" { field := ["Great Forest Druid", "Forest", "Forest"], hand := ["Glamermite"], noLands := true } [.cast "Glamermite"] fun r => [onField r "Glamermite" == 1],
  p "Luminollusk" { field := ["Serra Angel"], hand := ["Luminollusk"] } [.cast "Luminollusk"] fun r => [r.life 0 == 22],
  p "Lys Alana Dignitary" { field := ["Lys Alana Dignitary"], hand := ["Bear Cub"], yard := ["Scarblade Scout"], noLands := true } [.cast "Bear Cub"] fun r => [onField r "Bear Cub" == 1],
  p "Lys Alana Dignitary without an Elf card" { field := ["Lys Alana Dignitary"], hand := ["Bear Cub"], noLands := true } [.cast "Bear Cub"] fun r => [inHand r "Bear Cub" == 1],
  p "Lys Alana Dignitary beholds" { hand := ["Lys Alana Dignitary", "Scarblade Scout"] } [.cast "Lys Alana Dignitary", .pick ["mode 0"], .pick ["Scarblade Scout"]] fun r => [tappedLands r == 2, inHand r "Scarblade Scout" == 1],
  p "Lys Alana Informant" { hand := ["Lys Alana Informant", "Hero's Downfall"], library := ["Opt", "Stab"] } [.cast "Lys Alana Informant", .pick ["Opt"], .resolve, .cast "Hero's Downfall", .pick ["Lys Alana Informant"], .pick ["Stab"]]
    fun r => [yard r "Opt" == 1, yard r "Stab" == 1],
  p "Midnight Tilling" { hand := ["Midnight Tilling"], library := ["Opt", "Bear Cub", "Forest", "Stab"] } [.cast "Midnight Tilling", .pick ["Opt", "Bear Cub", "Forest", "Stab"], .yes, .pick ["Bear Cub"]]
    fun r => [inHand r "Bear Cub" == 1, yard r "Forest" == 1, yard r "Opt" == 1],
  p "Mistmeadow Council" { field := ["Goldmeadow Nomad"], hand := ["Mistmeadow Council"] } [.cast "Mistmeadow Council"] fun r => [tappedLands r == 4, r.handSize 0 == 1],
  p "Moon-Vigil Adherents" { field := ["Moon-Vigil Adherents", "Bear Cub"], yard := ["Serra Angel", "Opt"] } [.resolve] fun r => [r.pt "Moon-Vigil Adherents" == some (3, 3)],
  p "Morcant's Eyes" { field := ["Morcant's Eyes"], yard := ["Scarblade Scout"] } [.use "Morcant's Eyes"] fun r => [onField r "Elf" == 2],
  p "Mutable Explorer" { hand := ["Mutable Explorer"] } [.cast "Mutable Explorer"] fun r => [r.tapped "Mutavault", landCount r == 16],
  p "Mutavault" { field := ["Swab Goblin"], hand := ["Mutable Explorer"] } ([.cast "Mutable Explorer"] ++ nextMain ++ [.use "Mutavault", .resolve, .attack ["Mutavault"], .wait .endCombat])
    fun r => [r.life 1 == 18, hasType r "Mutavault" .goblin, landCount r == 16],
  p "Pitiless Fists" { field := ["Bear Cub"], hand := ["Pitiless Fists"], theirs := ["Serra Angel"] } [.cast "Pitiless Fists", .pick ["Bear Cub"], .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1, yard r "Bear Cub" == 1],
  p "Prismabasher" { field := ["Serra Angel", "Bear Cub"], hand := ["Prismabasher"] } [.cast "Prismabasher", .pick ["Serra Angel", "Bear Cub"]] fun r => [r.pt "Serra Angel" == some (6, 6), r.pt "Bear Cub" == some (4, 4), r.pt "Prismabasher" == some (6, 6)],
  p "Prismatic Undercurrents" { field := ["Serra Angel"], hand := ["Prismatic Undercurrents"], library := ["Opt", "Forest", "Island", "Swamp"] }
    [.cast "Prismatic Undercurrents", .pick ["Forest", "Island"], .resolve, .play "Forest", .play "Island"] fun r => [landCount r == 17, inLibrary r "Swamp" == 1],
  p "Pummeler for Hire" { field := ["Brambleback Brute"], hand := ["Pummeler for Hire"] } [.cast "Pummeler for Hire"] (fun r => [r.life 0 == 26]) (fix := withCounters "Brambleback Brute" .p1p1 2),
  p "Safewright Cavalry" { field := ["Safewright Cavalry"], theirs := ["Serra Angel", "Bear Cub"] } [.use "Safewright Cavalry", .pick ["Safewright Cavalry"], .resolve, .attack ["Safewright Cavalry"], .wait .endCombat]
    (fun r => [r.pt "Safewright Cavalry" == some (6, 6), onField r "Serra Angel" + onField r "Bear Cub" == 1]) [.block [("Serra Angel", "Safewright Cavalry"), ("Bear Cub", "Safewright Cavalry")], .block [("Serra Angel", "Safewright Cavalry")]],
  p "Sapling Nursery" { hand := ["Sapling Nursery", "Forest"] } [.cast "Sapling Nursery", .resolve, .play "Forest", .resolve, .use "Sapling Nursery"]
    fun r => [r.pt "Treefolk" == some (3, 4), r.has "Treefolk" .indestructible, r.has "Forest" .indestructible, !r.has "Plains" .indestructible, exiled r "Sapling Nursery" == 1, tappedLands r == 7],
  p "Selfless Safewright" { field := ["Bear Cub", "Swab Goblin"], hand := ["Selfless Safewright"] } [.cast "Selfless Safewright", .pick [], .pick ["Bear"]] fun r => [r.has "Bear Cub" .hexproof, r.has "Bear Cub" .indestructible, !r.has "Swab Goblin" .hexproof],
  p "Shimmerwilds Growth" { field := ["Forest", "Forest"], hand := ["Shimmerwilds Growth", "Glamermite"], noLands := true } ([.cast "Shimmerwilds Growth", .pick ["Forest"], .pick ["blue"]] ++ nextMain ++ [.cast "Glamermite"])
    fun r => [onField r "Glamermite" == 1, (r.named .battlefield "Forest").any fun o => (r.game.env.chars o).colors == [.blue]],
  p "Spry and Mighty" { field := ["Bear Cub", "Serra Angel", "Swab Goblin"], hand := ["Spry and Mighty"] } [.cast "Spry and Mighty", .pick ["Bear Cub", "Serra Angel"]]
    fun r => [r.handSize 0 == 2, r.pt "Bear Cub" == some (4, 4), r.pt "Serra Angel" == some (6, 6), r.has "Bear Cub" .trample],
  p "Spry and Mighty with one creature" { field := ["Bear Cub"], hand := ["Spry and Mighty"] } [.cast "Spry and Mighty"] fun r => [r.handSize 0 == 0, r.pt "Bear Cub" == some (2, 2)],
  p "Surly Farrier" { field := ["Surly Farrier", "Bear Cub"] } [.use "Surly Farrier", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Bear Cub" .vigilance],
  p "Tend the Sprigs" { hand := ["Tend the Sprigs"], library := ["Opt", "Forest"] } [.cast "Tend the Sprigs", .pick ["Forest"]] fun r => [landCount r == 16, onField r "Treefolk" == 1],
  p "Tend the Sprigs with few lands" { field := ["Forest", "Forest", "Forest"], hand := ["Tend the Sprigs"], library := ["Opt", "Forest"], noLands := true } [.cast "Tend the Sprigs", .pick ["Forest"]] fun r => [landCount r == 4, onField r "Treefolk" == 0],
  p "Thoughtweft Charge" { field := ["Bear Cub"], hand := ["Thoughtweft Charge"] } [.cast "Thoughtweft Charge", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (5, 5), r.handSize 0 == 0],
  p "Thoughtweft Charge after a creature" { hand := ["Bear Cub", "Thoughtweft Charge"] } [.cast "Bear Cub", .resolve, .cast "Thoughtweft Charge", .pick ["Bear Cub"]] fun r => [r.handSize 0 == 1],
  p "Trystan, Callous Cultivator" { hand := ["Trystan, Callous Cultivator"], library := ["Scarblade Scout", "Opt", "Stab"] } [.cast "Trystan, Callous Cultivator"] fun r => [r.life 0 == 22, yard r "Opt" == 1],
  p "Trystan turns" { field := ["Trystan, Callous Cultivator"], library := ["Opt", "Scarblade Scout", "Bear Cub", "Stab"] } (nextMain ++ [.yes, .pick ["Scarblade Scout", "Bear Cub", "Stab"], .yes, .pick ["Scarblade Scout"]])
    fun r => [r.life 1 == 18, exiled r "Scarblade Scout" == 1, onField r "Trystan, Penitent Culler" == 1],
  p "Unforgiving Aim, flying" { hand := ["Unforgiving Aim"], theirs := ["Serra Angel", "Phyrexian Arena"] } [.cast "Unforgiving Aim", .pick ["mode 0"], .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1],
  p "Unforgiving Aim, enchantment" { hand := ["Unforgiving Aim"], theirs := ["Serra Angel", "Phyrexian Arena"] } [.cast "Unforgiving Aim", .pick ["mode 1"], .pick ["Phyrexian Arena"]] fun r => [yard r "Phyrexian Arena" == 1],
  p "Unforgiving Aim, token" { hand := ["Unforgiving Aim"] } [.cast "Unforgiving Aim"] fun r => [onField r "Elf" == 1],
  p "Vinebred Brawler" { field := ["Vinebred Brawler", "Scarblade Scout"], theirs := ["Serra Angel"] } [.attack ["Vinebred Brawler"], .pick ["Scarblade Scout"], .wait .endCombat]
    fun r => [r.pt "Scarblade Scout" == some (4, 3), yard r "Vinebred Brawler" == 1, yard r "Serra Angel" == 1],
  p "Virulent Emissary" { field := ["Virulent Emissary"], hand := ["Bear Cub"] } [.cast "Bear Cub"] fun r => [r.life 0 == 21],
  p "Wildvine Pummeler" { field := ["Serra Angel", "Bear Cub", "Swab Goblin"], hand := ["Wildvine Pummeler"] } [.cast "Wildvine Pummeler"] fun r => [tappedLands r == 4] ]

end MTG.Test
