import MTG.Cards.FDN.Tokens

/-! # Foundations: multicolored cards, artifacts, lands and Sire of Seven Deaths (main set) -/

namespace MTG.Cards.FDN

defcard 1 "Sire of Seven Deaths" "{7}" "Creature — Eldrazi" 7/7 [.reach, .firstStrike, .vigilance,
  .menace, .trample, .lifelink, .ward [.life 7]]
defcard 115 "Alesha, Who Laughs at Fate" "{1}{B}{R}" "Legendary Creature — Human Warrior" 2/2 [
  .firstStrike, attacks (grow me),
  atYour .endStep (.toBattlefield T)
    [tgtIn .graveyard (.creature &&& .owned &&& .mvLE (.stat .power .self))] .youAttackedThisTurn]
defcard 116 "Anthem of Champions" "{G}{W}" "Enchantment" [teamGets .mine 1 1]
defcard 117 "Ashroot Animist" "{2}{R}{G}" "Creature — Lizard Druid" 4/4 [.trample,
  attacks (pump T (.stat .power .self) (.stat .power .self) [.has .trample]) [tgt (.mine &&& .other)]]
defcard 118 "Dreadwing Scavenger" "{1}{U}{B}" "Creature — Nightmare Bird" 2/2 [.flying,
  whenever (.either (.enters .self) (.attacks .self)) loot,
  selfGets 1 1 [.has .deathtouch] threshold]
defcard 119 "Elenda, Saint of Dusk" "{2}{W}{B}" "Legendary Creature — Vampire Knight" 4/4 [
  .lifelink, .hexproofFrom .instant,
  selfGets 1 1 [.has .menace] (.cmp (.life .you) .gt (.startingLife .you)),
  selfGets 5 5 [] (.cmp (.life .you) .ge (.startingLife .you + 10))]
defcard 120 "Fiendish Panda" "{2}{W}{B}" "Creature — Bear Demon" 3/2 [
  whenever (.gainsLife .you) (grow me),
  dies (.toBattlefield T) [tgtIn .graveyard (.creature &&& .owned &&& ~~~(.tribe .bear) &&&
    .mvLE (.stat .power .event) &&& ~~~(.is .eventCard))]]
defcard 121 "Koma, World-Eater" "{3}{G}{G}{U}{U}" "Legendary Creature — Serpent" 8/12 [
  cantBeCountered, .trample, .ward [.mana (mana! "{4}")], hitsPlayer (make 4 komasCoil)]
defcard 122 "Kykar, Zephyr Awakener" "{2}{W}{U}" "Legendary Creature — Bird Wizard" 3/4 [.flying,
  wheneverModes (.casts .you .noncreature) [
    mode (.exile T >> .note 0 >> .delayed (.begins .endStep .each)
      (Body.of (.toBattlefield (.ref (.noted 0))))) [tgt (.mine &&& .other)],
    mode (make 1 spirit11)]]
defcard 123 "Niv-Mizzet, Visionary" "{4}{U}{R}" "Legendary Creature — Dragon Wizard" 5/5 [.flying,
  static (.player .you .noMaxHandSize),
  whenever (.dealsDamage .yours none (some .opponents) (some false)) (.draw .you .eventAmount)]
defcard 124 "Perforating Artist" "{1}{B}{R}" "Creature — Devil" 3/2 [.deathtouch,
  atYour .endStep (.eachPlayer .opponents (.mayPay .current
      [.either (.sacrifice 1 .nonland) (.discard 1 .any)] .skip (.loseLife .current 3)))
    (cond := .youAttackedThisTurn)]
defcard 125 "Wardens of the Cycle" "{1}{B}{G}{G}" "Creature — Elf Warlock" 3/4 [
  wheneverModes (.begins .endStep .you)
    [mode (.gainLife .you 2), mode (.draw .you 1 >> .loseLife .you 1)] .creatureDiedThisTurn]
defcard 126 "Zimone, Paradox Sculptor" "{2}{G}{U}" "Legendary Creature — Human Wizard" 1/4 [
  atYour .beginCombat (grow T) [upTo 2 .mine],
  act [.mana (mana! "{G}{U}"), .tap] (.doubleCounters T none)
    [upTo 2 ((.creature ||| .artifact) &&& .yours)]]
defcard 127 "Banner of Kinship" "{5}" "Artifact" [
  static (.replacement (.asEnters .creatureType)),
  entersWith (countField (.mine &&& .chosenType)) (.named "fellowship"),
  teamGets (.mine &&& .chosenType) (.counters (.named "fellowship") .self)
    (.counters (.named "fellowship") .self)]
defcard 128 "Fishing Pole" "{1}" "Artifact — Equipment" [
  attachedHas [.addAbility (act [.mana (mana! "{1}"), .tap, .tapGranter]
    (.putCounters (.ref .granter) (.named "bait") 1))],
  whenever (.untaps (.is .attached))
    (.removeCounters me (.named "bait") 1 >> .whenC (.cmp .thatMuch .ge 1) (make 1 fish11)),
  .equip (mana! "{2}")]
defcard 129 "Leyline Axe" "{4}" "Artifact — Equipment" [
  staticIn [.hand] .beginOnBattlefield,
  attachedGets 1 1 [.has .doubleStrike, .has .trample], .equip (mana! "{3}")]
defcard 130 "Quick-Draw Katana" "{2}" "Artifact — Equipment" [
  attachedGets 2 0 [.has .firstStrike] .yourTurn, .equip (mana! "{2}")]
defcard 131 "Ravenous Amulet" "{2}" "Artifact" [
  actSorcery [.mana (mana! "{1}"), .tap, .sacrifice 1 .creature]
    (.draw .you 1 >> .putCounters me (.named "soul") 1),
  act [.mana (mana! "{4}"), .tap, .sacrificeSelf]
    (.loseLife .opponents (.counters (.named "soul") .self))]
defcard 132 "Scrawling Crawler" "{3}" "Artifact Creature — Phyrexian Construct" 3/2 [
  atYour .upkeep (.draw .each 1), whenever (.draws .opponents) (.loseLife .event 1)]
defcard 133 "Soulstone Sanctuary" "" "Land" [tapFor [.colorless],
  act [.mana (mana! "{4}")] (.modify me
    [.addTypes [.creature], .allCreatureTypes, .setPT (some 3) (some 3), .has .vigilance] .forever)]

/-- "This land enters tapped.  When it enters, you gain 1 life.  {T}: Add {a} or {b}." -/
def gainLand (a b : Color) : List Ability :=
  [entersTapped, etb (.gainLife .you 1), tapForOneOf [a, b]]

defcard 237 "Balmor, Battlemage Captain" "{U}{R}" "Legendary Creature — Bird Wizard" 1/3 [.flying,
  whenever (.casts .you .instantOrSorcery) (pump (field .mine) 1 0 [.has .trample])]
defcard 238 "Consuming Aberration" "{3}{U}{B}" "Creature — Horror" 0/0 [
  let n := .count (.all .graveyard (.ownedBy .opponents))
  staticIn everywhere (.defines [.setPT (some n) (some n)]),
  whenever (.casts .you .any) (.revealUntil .opponents .land .graveyard .graveyard)]
defcard 239 "Empyrean Eagle" "{1}{W}{U}" "Creature — Bird Spirit" 2/3 [.flying,
  teamGets (.mine &&& .other &&& .flying) 1 1]
defcard 240 "Good-Fortune Unicorn" "{1}{G}{W}" "Creature — Unicorn" 2/2 [
  whenever (.enters (.mine &&& .other)) (grow (.ref .event))]
defcard 241 "Heroic Reinforcements" "{2}{R}{W}" "Sorcery" [
  spell (make 2 soldier11 >> pump (field .mine) 1 1 [.has .haste])]
defcard 242 "Lathril, Blade of the Elves" "{2}{B}{G}" "Legendary Creature — Elf Noble" 2/3 [.menace,
  hitsPlayer (make .eventAmount elfWarrior11),
  act [.tap, .tapOthers 10 (.tribe .elf)] (.loseLife .opponents 10 >> .gainLife .you 10)]
defcard 243 "Muldrotha, the Gravetide" "{3}{B}{G}{U}" "Legendary Creature — Elemental Avatar" 6/6 [
  static (.permission { zone := .graveyard, filter := .owned &&& .permanentCard, lands := true
                        oncePerType := true }) .yourTurn]
defcard 244 "Progenitus" "{W}{W}{U}{U}{B}{B}{R}{R}{G}{G}" "Legendary Creature — Hydra Avatar" 10/10 [
  .protection .any,
  staticIn everywhere (.replacement (.goesElsewhere .self none .graveyard .library .shuffled))]
defcard 245 "Ruby, Daring Tracker" "{R}{G}" "Legendary Creature — Human Scout" 1/2 [.haste,
  attacks (pump me 2 2) (given := youControl (.creature &&& .powerGE 4)),
  tapForOneOf [.red, .green]]
defcard 246 "Swiftblade Vindicator" "{R}{W}" "Creature — Human Soldier" 1/1 [
  .doubleStrike, .vigilance, .trample]
defcard 247 "Tatyova, Benthic Druid" "{3}{G}{U}" "Legendary Creature — Merfolk Druid" 3/3 [
  landfall (.gainLife .you 1 >> .draw .you 1)]
defcard 248 "Thousand-Year Storm" "{4}{U}{R}" "Enchantment" [
  whenever (.casts .you .instantOrSorcery) (.copySpell .event (.spellsBefore .event))]
defcard 249 "Adventuring Gear" "{1}" "Artifact — Equipment" [
  landfall (pump (.ref .attached) 2 2), .equip (mana! "{1}")]
defcard 250 "Burnished Hart" "{3}" "Artifact Creature — Elk" 2/2 [
  act [.mana (mana! "{3}"), .sacrificeSelf]
    (.search .you .basicLand 2 .battlefield (tapped := true))]
defcard 251 "Campus Guide" "{2}" "Artifact Creature — Golem" 2/1 [etb (.may (.searchToTop .basicLand))]
defcard 252 "Gleaming Barrier" "{2}" "Artifact Creature — Wall" 0/4 [.defender, dies (make 1 treasure)]
defcard 253 "Goldvein Pick" "{2}" "Artifact — Equipment" [attachedGets 1 1,
  whenever (.dealsDamage (.is .attached) none (some .each) (some true)) (make 1 treasure),
  .equip (mana! "{1}")]
defcard 254 "Heraldic Banner" "{3}" "Artifact" [static (.replacement (.asEnters .color)),
  teamGets (.mine &&& .chosenColor) 1 0, act [.tap] (.addMana .chosenColor)]
defcard 255 "Juggernaut" "{4}" "Artifact Creature — Juggernaut" 5/3 [
  selfHas [.quality .mustAttack], selfHas [.quality (.cantBeBlockedBy (.tribe .wall))]]
defcard 256 "Meteor Golem" "{7}" "Artifact Creature — Golem" 3/3 [
  etb (.destroy T) [tgt (.nonland &&& .theirs)]]
defcard 257 "Solemn Simulacrum" "{4}" "Artifact Creature — Golem" 2/2 [
  etb (.may (.search .you .basicLand 1 .battlefield (tapped := true))), dies (.may (.draw .you 1))]
defcard 258 "Swiftfoot Boots" "{2}" "Artifact — Equipment" [
  attachedHas [.has .hexproof, .has .haste], .equip (mana! "{1}")]
defcard 259 "Bloodfell Caves" "" "Land" (gainLand .black .red)
defcard 260 "Blossoming Sands" "" "Land" (gainLand .green .white)
defcard 261 "Dismal Backwater" "" "Land" (gainLand .blue .black)
defcard 262 "Evolving Wilds" "" "Land" [
  act [.tap, .sacrificeSelf] (.search .you .basicLand 1 .battlefield (tapped := true))]
defcard 263 "Jungle Hollow" "" "Land" (gainLand .black .green)
defcard 264 "Rogue's Passage" "" "Land" [tapFor [.colorless],
  act [.mana (mana! "{4}"), .tap] (gain T [.quality .cantBeBlocked]) [tgt .creature]]
defcard 265 "Rugged Highlands" "" "Land" (gainLand .red .green)
defcard 266 "Scoured Barrens" "" "Land" (gainLand .white .black)
defcard 267 "Secluded Courtyard" "" "Land" [static (.replacement (.asEnters .creatureType)),
  tapFor [.colorless],
  act [.tap] (.addMana (.anyOneColor 1) { onlyCast := some (.creature &&& .chosenType)
                                          orActivate := some (.creature &&& .chosenType) })]
defcard 268 "Swiftwater Cliffs" "" "Land" (gainLand .blue .red)
defcard 269 "Thornwood Falls" "" "Land" (gainLand .green .blue)
defcard 270 "Tranquil Cove" "" "Land" (gainLand .white .blue)
defcard 271 "Wind-Scarred Crag" "" "Land" (gainLand .red .white)
defcard 272 "Plains" "" "Basic Land — Plains"
defcard 274 "Island" "" "Basic Land — Island"
defcard 276 "Swamp" "" "Basic Land — Swamp"
defcard 278 "Mountain" "" "Basic Land — Mountain"
defcard 280 "Forest" "" "Basic Land — Forest"

end MTG.Cards.FDN
