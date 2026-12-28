import MTG.Cards.FDN.Gold
import MTG.Cards.TMT.Tokens

/-! # Teenage Mutant Ninja Turtles: colorless cards and lands -/

namespace MTG.Cards.TMT
open Filter Ability

defcard 172 "Chrome Dome" "{2}" "Artifact Creature — Robot Ninja" 1/3 [
  teamGets (.artifact &&& .mine &&& .other) 1 0,
  act [.mana (mana! "{5}")] (.createCopy .you 1 .target >> .note 0 >> .modify it [.has .haste] .forever >>
    .delayed (.begins .endStep .each) (Body.of (.sacrificeThose (.ref (.noted 0)))))
    [tgt (.artifact &&& .yours &&& .other)]]
defcard 173 "Everything Pizza" "{2}" "Artifact — Food" [etb (.search .you .basicLand 1 .hand),
  act [.mana (mana! "{2}{W}{U}{B}{R}{G}"), .tap, .sacrificeSelf]
    (.gainLife .target 3 >> .draw .target 1 >> .discard .opponents 1 >> damageAny 3 (slot := 1) >>
      grow (.ref (.target 2)) 3)
    [tgtPlayer, anyTarget, upTo 1 .creature]]
defcard 174 "Henchbots" "{4}" "Artifact Creature — Robot" 2/3 [etb (.exileUntilLeaves T) [tgt (.enemy &&& .tapped)]]
defcard 175 "Krang, Utrom Warlord" "{9}" "Legendary Artifact Creature — Utrom Robot" 9/9 [
  .flying, .trample, .indestructible, .haste,
  teamHas (.artifact &&& .mine &&& .other) [.has .flying, .has .trample, .has .indestructible, .has .haste]]
defcard 176 "Omni-Cheese Pizza" "{2}" "Artifact — Food" [etb (.draw .you 1),
  act [.mana (mana! "{1}"), .tap, .sacrificeSelf] (.addMana (.anyOneColor 1)), eatIt]
defcard 177 "The Ooze" "{2}" "Legendary Artifact" [
  whenever (.leaves (.mine &&& .withP1P1)) (make (.counters .p1p1 .event) mutagen),
  act [.tap] (.exile T >> make 1 mutagen) [tgtIn .graveyard .any]]
defcard 178 "Skateboard" "{1}" "Artifact — Equipment" [etb (.tap T) [tgt .any],
  attachedGets 1 0 [.has .haste], .equip (mana! "{1}")]
defcard 179 "Technodrome" "{2}" "Artifact Creature — Construct" 3/3 [.reach, .trample,
  selfHas [.quality .cantAttack, .quality .cantBlock] (cond := .cmp (.stat .power .self) .lt 6),
  act [.tap, .sacrifice 1 (.artifact &&& .other)] (.draw .you 1 >> grow me)]
defcard 180 "Turtle Blimp" "{5}" "Artifact — Vehicle" 3/4 [.flying, etb (make 1 mutant22), .crew 2]
defcard 181 "Turtle Van" "{3}" "Artifact — Vehicle" 4/4 [
  attacks (grow T >> .whenC (.isA .target mutantNinjaTurtle) (.doubleCounters T (some .p1p1)))
    [tgt (.creature &&& .did .crew (some .self))],
  .crew 1]
defcard 182 "Weather Maker" "{3}" "Artifact" [landfall (.putCounters me (.named "charge") 1), tapForAny,
  act [.tap, .removeCounters (.named "charge") 2] (.addMana (.exactly [.colorless, .colorless])),
  act [.tap, .removeCounters (.named "charge") 3] (damageAny 3) [anyTarget]]

defcard 183 "Dimension X" "" "Land" (FDN.gainLand .red .white)
defcard 184 "Escape Tunnel" "" "Land" [
  act [.tap, .sacrificeSelf] (.search .you .basicLand 1 .battlefield (tapped := true)),
  act [.tap, .sacrificeSelf] (gain T [.quality .cantBeBlocked]) [tgt (.creature &&& .powerLE 2)]]
defcard 185 "Foot Headquarters" "" "Land" (FDN.gainLand .white .black)
defcard 186 "Illegitimate Business" "" "Land" (FDN.gainLand .black .green)
defcard 187 "Mutant Town" "" "Land" (FDN.gainLand .green .blue)
defcard 188 "Northampton Farm" "" "Land" [tapFor [.colorless],
  act [.mana (mana! "{1}"), .tap] (.exile T) [tgt (.creature &&& .owned)],
  act [.mana (mana! "{2}"), .tap, .sacrificeSelf]
    (.chooseObjects .you .exile (.creature &&& .exiledWith .self) 1 1 >> .note 0 >>
      .toBattlefield it (underYou := true) >> .toHand (.all .exile (.exiledWith .self &&& ~~~.is (.noted 0))))]
defcard 189 "TCRI Building" "" "Land" (FDN.gainLand .blue .red)
defcard 190 "Turtle Lair" "" "Land" [tapFor [.colorless],
  act [.tap] (.addMana (.anyOneColor 1) { onlyCast := some ninjaOrTurtle }),
  act [.mana (mana! "{3}"), .tap] (gain T [.quality .cantBeBlocked]) [tgt ninjaOrTurtle]]
reprint 191 "Plains"
reprint 192 "Island"
reprint 193 "Swamp"
reprint 194 "Mountain"
reprint 195 "Forest"

end MTG.Cards.TMT
