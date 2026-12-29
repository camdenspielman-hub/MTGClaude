import MTG.Cards.Registry
import MTG.Cards.FDN.Gold
import MTG.Cards.FRA.Tokens

/-! # Reality Fracture: colorless cards and lands -/

namespace MTG.Cards.FRA
open Filter Ability

defcard 1 "Emrakul, the Exigent Doom" "{10}" "Legendary Creature — Eldrazi" 12/12 [
  .triggered { event := .casts .you .self, zones := [.stack], body := Body.of (.untap (field (.land &&& .yours))) },
  .flying, .trample, .ward [.sacrifice 3 .any],
  .activated { cost := [.mana (mana! "{3}"), .exileSelf], zone := .hand
               body := Body.of (.modify T [.addAbility (tapFor [.colorless, .colorless])] .untilCast >>
                 .mayPlay (.ref .selfCard) { zone := .exile } .forever) [tgt .land] }]
defcard 166 "Afterthought Sentry" "{2}" "Artifact Creature — Gargoyle" 2/2 [
  act [.mana (mana! "{2}")] (gain me [.has .flying]), attacks (.exile T) [tgtIn .graveyard .any 0 1]]
defcard 167 "Archive Arbiter" "{6}" "Artifact Creature — Sphinx" 4/4 [.flying,
  wheneverModes (.enters .self) [mode (.destroy T) [tgt (.noncreature &&& .nonland)], mode (.gainLife .you 4)]]
defcard 168 "Codie, Ravenous Codex" "{3}" "Legendary Artifact Creature — Book Construct" 1/4 [
  whenever (.casts .you .prepareSpell) (.copySpell .event 1),
  act [.mana (mana! "{W}{U}{B}{R}{G}"), .tap] (.designate (field .mine) "prepared")]
defcard 169 "The Echoverse Fulcrum" "{2}" "Legendary Artifact" [etb loot,
  actSorcery [.mana (mana! "{5}"), .tap, .exileSelf] (.destroy (field .creature))]
defcard 170 "Eye of Jace" "{1}" "Artifact" [
  atYour .upkeep (surveil 1 >> .whenC threshold
    (.sacrificeThose me >> damageEach .opponents 2 >> .gainLife .you 2))]
defcard 171 "Keeper of the Quiet Hour" "{3}" "Artifact Creature — Chimera" 3/2 [etb (Act.empowerJace 2)]
defcard 172 "Living Library" "{2}" "Artifact Creature — Book Illusion" 0/4 [
  act [.mana (mana! "{6}"), .sacrificeSelf] (.toLibrary T .shuffled) [tgt (cp &&& .theirs)]]
defcard 173 "Medic's Kitesail" "{2}" "Artifact — Equipment" [
  attachedGets 1 0 [.has .flying, .addAbility (attacks (.gainLife .you 1))], .equip (mana! "{2}")]
defcard 174 "Murmuring Volume" "{3}" "Artifact — Book" [tapForAny,
  act [.mana (mana! "{2}"), .tap, .discard 1 .any] (.draw .you 1)]
defcard 175 "Dedicated Commons" "" "Land" (walkerLand [.red, .white])
defcard 176 "Deserted Beach" "" "Land" (slowLand [.white, .blue])
defcard 177 "Fatehold Annex" "" "Land" (walkerLand [.white, .blue])
defcard 178 "Formidable Commons" "" "Land" (walkerLand [.black, .green])
defcard 179 "Hall of Echoes" "" "Land" [tapFor [.colorless],
  act [.mana (mana! "{5}")] (.becomeCopy me (.target 0) [] .endOfTurn >> .playerGets .you .noLegendRule .endOfTurn)
    [tgt .mine]]
defcard 180 "Haunted Ridge" "" "Land" (slowLand [.black, .red])
defcard 181 "Hexhaven Dueling Arena" "" "Land" [tapFor [.colorless],
  actSorcery [.mana (mana! "{2}"), .tap] (.designate T "prepared") [tgt (.creature &&& .designated "attacked this turn")],
  act [.mana (mana! "{4}"), .tap] (.designate T "prepared") [tgt .creature]]
defcard 182 "Innovative Commons" "" "Land" (walkerLand [.blue, .red])
defcard 183 "Konstrari Annex" "" "Land" (walkerLand [.red, .green])
defcard 184 "Meticulous Commons" "" "Land" (walkerLand [.white, .black])
defcard 185 "Overgrown Farmland" "" "Land" (slowLand [.green, .white])
defcard 186 "Rockfall Vale" "" "Land" (slowLand [.red, .green])
defcard 187 "Roiling Canopy" "" "Land" [entersTapped,
  whenever (.enters (landType .forest &&& .yours)) (pump T 3 3) [tgt .mine]
    (cond := youControl (landType .forest &&& ~~~(.is .event)) 5),
  tapFor [.color .green]]
defcard 188 "Room of Refuge" "" "Land" [entersTapped, static (.replacement (.asEnters .color)),
  act [.tap] (.addMana .chosenColor),
  actSorcery [.mana (mana! "{5}"), .tap, .sacrificeSelf] (grow T 2) [tgt .creature]]
defcard 189 "Shipwreck Marsh" "" "Land" (slowLand [.blue, .black])
defcard 190 "Stingerquill Annex" "" "Land" (walkerLand [.black, .red])
defcard 191 "Theorist's Sanctum" "" "Land — Island" [
  static (.replacement (.entersTappedUnless [.behold isJace])), act [.mana (mana! "{2}{U}"), .tap] (Act.empowerJace 2)]
defcard 192 "Theorix Annex" "" "Land" (walkerLand [.blue, .black])
defcard 193 "Transformative Commons" "" "Land" (walkerLand [.green, .blue])
defcard 194 "Vigorbloom Annex" "" "Land" (walkerLand [.green, .white])
defcard 279 "Karn, Argent Defender" "{2}" "Legendary Artifact Creature — Golem" 1/3 [
  static (.quietArrival (.artifact ||| .creature))]
defcard 280 "Traxos, Scourge Eternal" "{4}" "Legendary Artifact Creature — Dragon Construct" 5/4 [.trample,
  selfHas [.quality .staysTapped], whenever (.casts .you (.artifact ||| .creature)) (.untap me)]
reprint 281 "Plains"
reprint 283 "Island"
reprint 285 "Swamp"
reprint 287 "Mountain"
reprint 289 "Forest"

end MTG.Cards.FRA
