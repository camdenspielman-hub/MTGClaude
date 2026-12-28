import MTG.Cards.Registry
import MTG.Cards.FDN.Gold
import MTG.Cards.FRA.Tokens

/-! # Reality Fracture: colorless cards and lands -/

namespace MTG.Cards.FRA
open Filter Ability

-- GAP 1 Emrakul, the Exigent Doom
defcard 166 "Afterthought Sentry" "{2}" "Artifact Creature — Gargoyle" 2/2 [
  act [.mana (mana! "{2}")] (gain me [.has .flying]), attacks (.exile T) [tgtIn .graveyard .any 0 1]]
defcard 167 "Archive Arbiter" "{6}" "Artifact Creature — Sphinx" 4/4 [.flying,
  wheneverModes (.enters .self) [mode (.destroy T) [tgt (.noncreature &&& .nonland)], mode (.gainLife .you 4)]]
-- GAP 168 Codie, Ravenous Codex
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
-- GAP 179 Hall of Echoes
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
-- GAP 191 Theorist's Sanctum
defcard 192 "Theorix Annex" "" "Land" (walkerLand [.blue, .black])
defcard 193 "Transformative Commons" "" "Land" (walkerLand [.green, .blue])
defcard 194 "Vigorbloom Annex" "" "Land" (walkerLand [.green, .white])
-- GAP 279 Karn, Argent Defender
defcard 280 "Traxos, Scourge Eternal" "{4}" "Legendary Artifact Creature — Dragon Construct" 5/4 [.trample,
  selfHas [.quality .staysTapped], whenever (.casts .you (.artifact ||| .creature)) (.untap me)]
reprint 281 "Plains"
reprint 283 "Island"
reprint 285 "Swamp"
reprint 287 "Mountain"
reprint 289 "Forest"

end MTG.Cards.FRA
