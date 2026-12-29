import MTG.Cards.FDN.Gold
import MTG.Cards.SOS.Tokens

/-! # Secrets of Strixhaven: colorless cards and lands -/

namespace MTG.Cards.SOS
open Filter Ability
open ECL (fromYard)

defcard 1 "The Dawning Archaic" "{10}" "Legendary Creature — Avatar" 7/7 [
  costsLess (countYard .instantOrSorcery), .reach,
  attacks (.castFree T 1 >> .shield it (.goesElsewhere .self none .graveyard .exile .top) .forever)
    [fromYard .instantOrSorcery]]
defcard 2 "Rancorous Archaic" "{5}" "Creature — Avatar" 2/2 [.reach, .trample, entersWith .colorsSpent]
defcard 3 "Sundering Archaic" "{6}" "Creature — Avatar" 3/3 [
  etb (.exile T) [tgt (.nonland &&& .theirs &&& .mvLE .colorsSpent)],
  act [.mana (mana! "{2}")] (.toLibrary T .bottom) [tgtIn .graveyard .any]]
defcard 4 "Together as One" "{6}" "Sorcery" [
  spell (.draw .target .colorsSpent >> damageAny .colorsSpent 1 >> .gainLife .you .colorsSpent) [tgtPlayer, anyTarget]]
defcard 5 "Transcendent Archaic" "{7}" "Creature — Avatar" 6/6 [.vigilance,
  etb (.may (.draw .you .colorsSpent) (.discard .you 2))]
defcard 247 "Biblioplex Tomekeeper" "{4}" "Artifact Creature — Construct" 3/4 [
  .triggered { event := .enters .self
               body := { lo := 0, hi := 1, modal := true
                         modes := [mode (.designate T "prepared") [tgt .creature],
                           mode (.undesignate T "prepared") [tgt .creature]] } }]
defcard 248 "Diary of Dreams" "{2}" "Artifact — Book" [
  whenever (.casts .you .instantOrSorcery) (.putCounters me (.named "page") 1),
  act [.generic (5 - .counters (.named "page") .self), .tap] (.draw .you 1)]
defcard 249 "Mage Tower Referee" "{2}" "Artifact Creature — Construct" 2/1 [whenever (.casts .you .multicolored) (grow me)]
defcard 250 "Page, Loose Leaf" "{2}" "Legendary Artifact Creature — Construct" 0/2 [tapFor [.colorless],
  act [.discard 1 (.named "Page, Loose Leaf")] (.revealUntil .you .instantOrSorcery .hand .library)]
defcard 251 "Potioner's Trove" "{3}" "Artifact" [tapForAny,
  .activated { cost := [.tap], body := Body.of (.gainLife .you 2)
               cond := .cmp (.thisTurn .instantsAndSorceriesCast .you) .ge 1 }]
defcard 252 "Strixhaven Skycoach" "{3}" "Artifact — Vehicle" 3/2 [.flying,
  etb (.may (.search .you .basicLand 1 .hand)), .crew 2]
defcard 253 "Deathcap Glade" "" "Land" (slowLand .black .green)
defcard 254 "Dreamroot Cascade" "" "Land" (slowLand .green .blue)
defcard 255 "Fields of Strife" "" "Land" (campusLand .red .white)
defcard 256 "Forum of Amity" "" "Land" (campusLand .white .black)
defcard 257 "Great Hall of the Biblioplex" "" "Land" [tapFor [.colorless],
  act [.tap, .life 1] (.addMana (.anyOneColor 1) forSpells),
  act [.mana (mana! "{5}")] (.whenC (~~~(.isA .self .creature))
    (.modify me [.addTypes [.creature], .addSubtypes [.creature .wizard], .setPT (some 2) (some 4),
      .addAbility (whenever (.casts .you .instantOrSorcery) (pump me 1 0))] .forever))]
defcard 258 "Paradox Gardens" "" "Land" (campusLand .green .blue)
defcard 259 "Petrified Hamlet" "" "Land" [etb (.nameCard .land), static (.cantActivate .chosenName true),
  teamHas (.land &&& .chosenName) [.addAbility (tapFor [.colorless])], tapFor [.colorless]]
defcard 260 "Shattered Sanctum" "" "Land" (slowLand .white .black)
defcard 261 "Skycoach Waypoint" "" "Land" [tapFor [.colorless],
  act [.mana (mana! "{3}"), .tap] (.designate T "prepared") [tgt .creature]]
defcard 262 "Spectacle Summit" "" "Land" (campusLand .blue .red)
defcard 263 "Stormcarved Coast" "" "Land" (slowLand .blue .red)
defcard 264 "Sundown Pass" "" "Land" (slowLand .red .white)
defcard 265 "Terramorphic Expanse" "" "Land" [
  act [.tap, .sacrificeSelf] (.search .you .basicLand 1 .battlefield (tapped := true))]
defcard 266 "Titan's Grave" "" "Land" (campusLand .black .green)
reprint 267 "Plains"
reprint 268 "Island"
reprint 269 "Swamp"
reprint 270 "Mountain"
reprint 271 "Forest"

end MTG.Cards.SOS
