import MTG.Cards.ECL.Gold
import MTG.Cards.TRK.Tokens

/-! # Star Trek: colorless cards and lands -/

namespace MTG.Cards.TRK
open Filter Ability

/-- The Planets that give 1 life and tap for one of two colors -/
def homeworld (a b : Color) : List Ability := [entersTapped, etb (.gainLife .you 1), tapForOneOf [a, b]]

/-- The Anomalies: a sacrificed land does something and leaves a New Planet behind. -/
def anomaly (m : ManaCost) (e : Effect) (targets : List TargetSpec := []) : List Ability := [
  tapFor [.colorless], act [.mana m, .tap, .sacrificeSelf] (e >> make 1 newPlanet true) targets]

/-- Lands that enter tapped at first, and give a choice between something and surveil 1 later in the game -/
def outpost (c : Color) (m : Mode) : List Ability := [
  entersTapped (~~~youControl (.other &&& .land) 2),
  .triggered { event := .enters .self, whenever := .isA .self (~~~.tapped), body := Body.chooseOne [m, mode (surveil 1)] },
  tapForOneOf [c]]

defcard 259 "Class-F Shuttlecraft" "{3}" "Artifact — Spacecraft" ([tapForAny] ++ ship 6 2 4 [.flying, .vigilance])
defcard 260 "Combadge" "{3}" "Artifact — Communicator Equipment" [
  .triggered { event := .casts .you .self, zones := [.stack], body := Body.of (.copySpell .self 1) },
  attachedHas [.addAbility (attacks (gain me [.quality .cantBeBlocked])
    (given := youControl (.other &&& .creature &&& .hasAttached (.subtype (.artifact .communicator)))))], .equip (mana! "{2}")]
defcard 261 "Crystalline Entity" "{8}" "Artifact Creature — Elemental" 7/7 [.flying,
  etb (.destroy (field (.creature &&& ~~~.artifact))) (cond := .wasCast)]
defcard 262 "Cybernetic Specialist" "{2}" "Artifact Creature — Human Scientist" 2/1 [etb (surveil 1),
  act [.mana (mana! "{1}"), .tap] (.toLibrary T .bottom) [tgtIn .graveyard .owned]]
defcard 263 "Deep Space 9" "{9}" "Legendary Artifact — Spacecraft" [
  whenever (.either (.enters .self) (.begins .upkeep .you)) (.exileTop .you 4 >> .toBattlefield (.only it .permanentCard)),
  .kw .station, .stationed 9 [teamGets .mine 3 3]]
defcard 264 "Engineered Explosives" "{X}" "Artifact" [.kw .sunburst,
  act [.mana (mana! "{2}"), .sacrificeSelf] (.destroy (field (.nonland &&& .stat .manaValue .eq (.counters charge .self))))]
defcard 265 "The Holodeck" "{7}" "Legendary Artifact" [
  static (.permission { zone := .graveyard, filter := .owned &&& .permanentCard, lands := true, oncePerTurn := true, cond := .yourTurn }),
  static (.permission { zone := .outside, filter := .owned &&& .permanentCard, lands := true, oncePerTurn := true, cond := .yourTurn })]
defcard 266 "Isolinear Processor" "{2}" "Artifact" [
  act [.tap] (.addMana (.exactly [.colorless]) { onlyCast := some .artifact, orActivate := some .artifact }),
  act [.mana (mana! "{2}"), .tap] loot]
defcard 267 "Replicator" "{2}" "Artifact" [etb (make 1 food),
  act [.mana (mana! "{2}"), .tap] (.createCopy .you 1 (.target 0) (tapped := true)) [tgt (.token &&& .yours)]]
defcard 268 "Sickbay" "{5}" "Artifact" [whenever (.enters .mine) (.gainLife .you 1),
  atYour .beginCombat (grow T (1 + .thisTurn .lifeGained .you)) [tgt .mine]]
defcard 269 "Tea, Earl Grey, Hot" "{2}" "Artifact — Food" [etb (.draw .you 1),
  .activated { cost := [.mana (mana! "{2}"), .tap, .sacrificeSelf]
               body := Body.chooseOne [mode (.damage .self none (some (.target 0)) 2) [tgtOpponent], mode (.gainLife .you 3)] }]
defcard 270 "Tricorder" "{1}" "Artifact — Equipment" [
  attachedGets 1 1, whenever (.attacks (.is .attached)) (surveil 1), .equip (mana! "{1}")]
defcard 271 "Type-2 Phaser" "{2}" "Artifact — Equipment" [
  etb (stun T) [tgt .enemy], attachedGets 3 0, .equip (mana! "{3}")]
defcard 272 "U.S.S. Cerritos, Following Up" "{5}" "Legendary Artifact — Spacecraft" ([etb (make 2 officer11)] ++ ship 6 4 4)
defcard 273 "U.S.S. Enterprise-D, Galaxy-Class" "{3}" "Legendary Artifact — Spacecraft" ([
  whenever (.countersPut .each (some charge) .self) (impulse 1 .endOfTurn) (perTurn := some 1)] ++
  ship 7 4 5 [.flying, .vigilance])
defcard 274 "Warp Core" "{2}" "Artifact" [etb (.may (.search .you .basicLand 1 .hand)),
  actSorcery [.mana (mana! "{1}"), .tap] (.putCounters T charge 2) [tgt spacecraft]]
defcard 275 "Andoria" "" "Land — Planet" (homeworld .blue .red)
defcard 276 "Artificial Anomaly" "" "Land" (anomaly (mana! "{3}{B}") (drain 2))
defcard 277 "Bajor" "" "Land — Planet" (homeworld .red .white)
reprint 278 "Blood Crypt"
defcard 279 "Breeding Pool" "" "Land — Forest Island" ECL.shockland
defcard 280 "Cardassia Prime" "" "Land — Planet" (homeworld .white .black)
defcard 281 "Earth, Sector 001" "" "Land — Planet" (homeworld .green .blue)
defcard 282 "Federation Outpost" "" "Land" (outpost .white (mode (.gainLife .you 2)))
defcard 283 "Ferenginar" "" "Land — Planet" (homeworld .black .green)
defcard 284 "Gaseous Anomaly" "" "Land" (anomaly (mana! "{5}{U}") (.draw .you 2))
defcard 285 "Godless Shrine" "" "Land — Plains Swamp" ECL.shockland
reprint 286 "Hallowed Fountain"
defcard 287 "Ni'Var Science Academy" "" "Land" (outpost .blue (mode (gain T [.has .flying]) [tgt .creature]))
defcard 288 "Orion" "" "Land — Planet" (homeworld .red .green)
reprint 289 "Overgrown Tomb"
defcard 290 "Q Continuum" "" "Land" (outpost .green (mode (pump T 1 1 [.has .vigilance]) [tgt .creature]))
defcard 291 "Qo'noS" "" "Land — Planet" (homeworld .black .red)
defcard 292 "Quark's Bar" "" "Land" (outpost .red (mode (damageEach .opponents 1)))
defcard 293 "Risa" "" "Land — Planet" (homeworld .green .white)
defcard 294 "Romulus" "" "Land — Planet" (homeworld .blue .black)
defcard 295 "Sacred Foundry" "" "Land — Mountain Plains" ECL.shockland
defcard 296 "Spatial Anomaly" "" "Land" (anomaly (mana! "{4}{R}") (damageTo T 2) [tgt .creature])
defcard 297 "Starfleet Academy" "" "Legendary Land" [tapFor [.colorless],
  act [.mana (mana! "{5}"), .tap] (.addMana (.anyOneColor federation))]
reprint 298 "Steam Vents"
defcard 299 "Stomping Ground" "" "Land — Mountain Forest" ECL.shockland
defcard 300 "Subspace Anomaly" "" "Land" (anomaly (mana! "{4}{W}") (make 2 officer11))
reprint 301 "Temple Garden"
defcard 302 "Temporal Anomaly" "" "Land"
  (anomaly (mana! "{3}{G}") (.mill .you 4 >> ECL.fromAmong .permanentCard (.toHand it)))
defcard 303 "Unexplored Territory" "" "Land" [tapFor [.colorless],
  act [.mana (mana! "{1}"), .tap, .sacrificeSelf] (.search .you .basicLand 1 .battlefield (tapped := true))]
defcard 304 "The Unicomplex" "" "Land" (outpost .black (mode (.toLibrary T .top) [ECL.fromYard .creature]))
defcard 305 "Vulcan" "" "Land — Planet" (homeworld .white .blue)
defcard 306 "Watery Grave" "" "Land — Island Swamp" ECL.shockland
reprint 307 "Plains"
reprint 308 "Island"
reprint 309 "Swamp"
reprint 310 "Mountain"
reprint 311 "Forest"

end MTG.Cards.TRK
