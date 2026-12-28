import MTG.Cards.FDN.Gold
import MTG.Cards.ECL.Tokens

/-! # Lorwyn Eclipsed: multicolored cards, artifacts and lands -/

namespace MTG.Cards.ECL

/-- "each creature target player controls" -/
def theirCreatures : Sel := field (.creature &&& .controlledBy .target)

/-- "Create a token that's a copy of target [type] you control." -/
def copyMode (t : CreatureType) : Mode := mode (.createCopy .you 1 .target) [tgt (.tribe t &&& .yours)]

/-- "Whenever this creature or another [type] you control enters" -/
def joins (ts : Filter) : Trigger := .enters (.self ||| (ts &&& .yours))

/-- Look at the top four cards; a creature of the type or a land of either kind may go to your hand. -/
def eclipsed (t : CreatureType) (a b : LandType) : Ability :=
  etb (.dig 4 (.tribe t ||| landType a ||| landType b) 1)

/-- The creature types that Lorwyn Eclipsed is about. -/
def lorwynTypes : List CreatureType := [.elemental, .elf, .faerie, .giant, .goblin, .kithkin, .merfolk, .treefolk]

/-- "becomes a Kithkin [type] with base power and toughness …" -/
def growsInto (t : CreatureType) (p tough : Int) (more : List Mod := []) : Effect :=
  .modify me (.setSubtypes [.creature .kithkin, .creature t] :: .setPT (some (.lit p)) (some (.lit tough)) :: more)
    .forever

defcard 204 "Abigale, Eloquent First-Year" "{W/B}{W/B}" "Legendary Creature — Bird Bard" 1/1 [
  .flying, .firstStrike, .lifelink,
  etb (.modify T [.loseAllAbilities] .forever >> .putCounters T (.keyword .flying) 1 >>
    .putCounters T (.keyword .firstStrike) 1 >> .putCounters T (.keyword .lifelink) 1)
    [upTo 1 (.creature &&& .other)]]
defcard 205 "Ashling's Command" "{3}{U}{R}" "Kindred Instant — Elemental" [
  spellModes [copyMode .elemental, mode (.draw .target 2) [tgtPlayer], mode (damageTo theirCreatures 2) [tgtPlayer],
    mode (.create .target 2 treasure) [tgtPlayer]] 2 2]
defcard 206 "Boggart Cursecrafter" "{B}{R}" "Creature — Goblin Warlock" 2/3 [.deathtouch,
  whenever (.dies (.tribe .goblin &&& .yours &&& .other)) (damageEach .opponents 1)]
defcard 207 "Bre of Clan Stoutarm" "{2}{R}{W}" "Legendary Creature — Giant Warrior" 4/4 [
  act [.mana (mana! "{1}{W}"), .tap] (gain T [.has .flying, .has .lifelink]) [tgt (.mine &&& .other)],
  atYour .endStep (.turnOver .you (.cmp (.count (.only it .nonland)) .ge 1) (exile := true) >>
      .consider (.only it .nonland) >> .note 0 >>
      .castFree it 1 { cost := .free, filter := .mvLE (.thisTurn .lifeGained .you) } >>
      .toHand (.all .exile (.is (.noted 0))))
    (cond := .cmp (.thisTurn .lifeGained .you) .ge 1)]
defcard 208 "Brigid's Command" "{1}{G}{W}" "Kindred Sorcery — Kithkin" [
  spellModes [copyMode .kithkin, mode (.create .target 1 kithkin11) [tgtPlayer], mode (pump T 3 3) [tgt .mine],
    mode (.fight .target (.target 1)) [tgt .mine, tgt .enemy]] 2 2]
defcard 209 "Catharsis" "{4}{R/W}{R/W}" "Creature — Elemental Incarnation" 3/4 [
  etbPaidWith .white (make 2 kithkin11), etbPaidWith .red (pump (field .mine) 1 1 [.has .haste]),
  evoke (mana! "{R/W}{R/W}")]
defcard 210 "Chaos Spewer" "{2}{B/R}" "Creature — Goblin Warlock" 5/4 [
  etb (.mayPay .you [.mana (mana! "{2}")] .skip (Act.blight 2))]
defcard 211 "Chitinous Graspling" "{3}{G/U}" "Creature — Shapeshifter" 3/4 [changeling, .reach]
defcard 212 "Deceit" "{4}{U/B}{U/B}" "Creature — Elemental Incarnation" 5/5 [
  etbPaidWith .blue (.toHand T) [upTo 1 (.nonland &&& .other)],
  etbPaidWith .black (.revealHand .target >> .discard .target 1 .nonland .youChoose) [tgtOpponent],
  evoke (mana! "{U/B}{U/B}")]
defcard 213 "Deepchannel Duelist" "{W}{U}" "Creature — Merfolk Soldier" 2/2 [
  atYour .endStep (.untap T) [tgt (.tribe .merfolk &&& .yours)],
  teamGets (.tribe .merfolk &&& .yours &&& .other) 1 1]
defcard 214 "Deepway Navigator" "{W}{U}" "Creature — Merfolk Wizard" 2/2 [.flash,
  etb (.untap (field (.tribe .merfolk &&& .yours &&& .other))),
  teamGets (.tribe .merfolk &&& .yours) 1 0 (cond := .cmp (.attackedWith .you .merfolk) .ge 3)]
defcard 215 "Doran, Besieged by Time" "{1}{W}{B}{G}" "Legendary Creature — Treefolk Druid" 0/5 [
  static (.spellCost .you (.creature &&& .stat .toughnessMinusPower .ge 1) (.less 1)),
  whenever (.either (.attacks .mine) (.blocks .mine))
    (pump (.ref .event) (.difference (.stat .power .event) (.stat .toughness .event))
      (.difference (.stat .power .event) (.stat .toughness .event)))]
defcard 216 "Dream Harvest" "{5}{U/B}{U/B}" "Sorcery" [
  spell (.turnOver .opponents (.cmp (.total .manaValue it) .ge 5) (exile := true) >>
    .mayPlay it { zone := .exile, cost := .free } .endOfTurn)]
defcard 217 "Eclipsed Boggart" "{B/R}{B/R}{B/R}" "Creature — Goblin Scout" 2/3 [eclipsed .goblin .swamp .mountain]
defcard 218 "Eclipsed Elf" "{B/G}{B/G}{B/G}" "Creature — Elf Scout" 3/2 [eclipsed .elf .swamp .forest]
defcard 219 "Eclipsed Flamekin" "{1}{U/R}{U/R}" "Creature — Elemental Scout" 1/4 [
  eclipsed .elemental .island .mountain]
defcard 220 "Eclipsed Kithkin" "{G/W}{G/W}" "Creature — Kithkin Scout" 2/1 [eclipsed .kithkin .forest .plains]
defcard 221 "Eclipsed Merrow" "{W/U}{W/U}{W/U}" "Creature — Merfolk Scout" 2/3 [eclipsed .merfolk .plains .island]
defcard 222 "Emptiness" "{4}{W/B}{W/B}" "Creature — Elemental Incarnation" 3/5 [
  etbPaidWith .white (.toBattlefield T) [fromYard (.creature &&& .mvLE 3)],
  etbPaidWith .black (.putCounters T .m1m1 3) [upTo 1 .creature], evoke (mana! "{W/B}{W/B}")]
defcard 223 "Feisty Spikeling" "{1}{R/W}" "Creature — Shapeshifter" 2/1 [changeling,
  selfHas [.has .firstStrike] (cond := .yourTurn)]
defcard 224 "Figure of Fable" "{G/W}" "Creature — Kithkin" 1/1 [
  act [.mana (mana! "{G/W}")] (growsInto .scout 2 3),
  act [.mana (mana! "{1}{G/W}{G/W}")] (.whenC (.isA .self (.tribe .scout)) (growsInto .soldier 4 5)),
  act [.mana (mana! "{3}{G/W}{G/W}{G/W}")] (.whenC (.isA .self (.tribe .soldier))
    (growsInto .avatar 7 8 [.addAbility (.protection .theirs)]))]
defcard 225 "Flaring Cinder" "{1}{U/R}{U/R}" "Creature — Elemental Sorcerer" 3/2 [
  whenever (.either (.enters .self) castsBig) rummage]
defcard 226 "Gangly Stompling" "{2}{R/G}" "Creature — Shapeshifter" 4/2 [changeling, .trample]
defcard 227 "Glister Bairn" "{2}{G/U}{G/U}{G/U}" "Creature — Ouphe" 1/4 [
  atYour .beginCombat (pump T vivid vivid) [tgt (.mine &&& .other)]]
defcard 228 "Grub's Command" "{3}{B}{R}" "Kindred Sorcery — Goblin" [
  spellModes [copyMode .goblin, mode (pump theirCreatures 1 1 [.has .haste]) [tgtPlayer],
    mode (.destroy T) [tgt (.artifact ||| .creature)],
    mode (.mill .target 5 >> .toHand (.only it (.tribe .goblin))) [tgtPlayer]] 2 2]
defcard 229 "High Perfect Morcant" "{2}{B}{G}" "Legendary Creature — Elf Noble" 4/4 [
  whenever (joins (.tribe .elf)) (.as .opponents (Act.blight 1)),
  actSorcery [.tapOthers 3 (.tribe .elf)] .proliferate]
defcard 230 "Hovel Hurler" "{3}{R/W}{R/W}" "Creature — Giant Warrior" 6/7 [entersWith 2 .m1m1,
  actSorcery [.mana (mana! "{R/W}{R/W}"), removeCounter] (pump T 1 0 [.has .flying]) [tgt (.mine &&& .other)]]
defcard 231 "Kirol, Attentive First-Year" "{1}{R/W}{R/W}" "Legendary Creature — Vampire Cleric" 3/3 [
  .activated { cost := [.tapOthers 2 .creature], perTurn := some 1
               body := Body.of (.copySpell .target 1) [tgtIn .stack (.triggered &&& .yours)] }]
defcard 232 "Lluwen, Imperfect Naturalist" "{B/G}{B/G}" "Legendary Creature — Elf Druid" 1/3 [
  etb (.mill .you 4 >> fromAmong (.creature ||| .land) (.toLibrary it .top)),
  act [.mana (mana! "{2}{B/G}{B/G}{B/G}"), .tap, .discard 1 .land] (make (countYard .land) worm11)]
defcard 233 "Maralen, Fae Ascendant" "{2}{B}{G}{U}" "Legendary Creature — Elf Faerie Noble" 4/5 [.flying,
  whenever (joins (.tribe .elf ||| .tribe .faerie)) (.exileTop .target 2) [tgtOpponent],
  static (.permission {
    zone := .exile, cost := .free, oncePerTurn := true
    filter := .exiledWith .self &&& .arrivedThisTurn &&&
      .mvLE (countField (.yours &&& (.tribe .elf ||| .tribe .faerie))) })]
defcard 234 "Merrow Skyswimmer" "{3}{W/U}{W/U}" "Creature — Merfolk Soldier" 2/2 [convoke, .flying, .vigilance,
  etb (make 1 merfolk11)]
defcard 235 "Mischievous Sneakling" "{1}{U/B}" "Creature — Shapeshifter" 2/2 [changeling, .flash]
defcard 236 "Morcant's Loyalist" "{1}{B}{G}" "Creature — Elf Warrior" 3/2 [
  teamGets (.tribe .elf &&& .yours &&& .other) 1 1,
  dies (.toHand T) [fromYard (.tribe .elf &&& ~~~.is .selfCard)]]
defcard 237 "Noggle Robber" "{1}{R/G}{R/G}" "Creature — Noggle Rogue" 3/3 [
  whenever (.either (.enters .self) (.dies .self)) (make 1 treasure)]
defcard 238 "Prideful Feastling" "{2}{W/B}" "Creature — Shapeshifter" 2/3 [changeling, .lifelink]
defcard 239 "Raiding Schemes" "{3}{R}{G}" "Enchantment" [
  static (.modifyIn .stack (.spell &&& .yours &&& .noncreature) [.has .conspire])]
defcard 240 "Reaping Willow" "{1}{W/B}{W/B}{W/B}" "Creature — Treefolk Cleric" 3/6 [.lifelink,
  entersWith 2 .m1m1,
  actSorcery [.mana (mana! "{1}{W/B}"), removeCounter 2] (.toBattlefield T) [fromYard (.creature &&& .mvLE 3)]]
defcard 241 "Sanar, Innovative First-Year" "{2}{U/R}{U/R}" "Legendary Creature — Goblin Sorcerer" 2/4 [
  atYour .main1 (.turnOver .you (.cmp (.count (.only it .nonland)) .ge vivid) >> .note 0 >>
    Color.all.foldr (fun c rest =>
        .whenC (youControl (.color c)) (.chooseObjects .you .library (.is (.noted 0) &&& .color c) 0 1 >>
          .exile it >> .mayPlay it { zone := .exile } .endOfTurn) >> rest)
      (.shuffle .you))]
defcard 242 "Shadow Urchin" "{2}{B/R}" "Creature — Ouphe" 3/4 [attacks (Act.blight 1),
  whenever (.dies (.mine &&& .anyCounter))
    (.exileTop .you (.allCounters .event) >> .mayPlay it playIt .untilYourNextEndStep)]
defcard 243 "Stoic Grove-Guide" "{4}{B/G}" "Creature — Elf Druid" 5/4 [
  .activated { cost := [.mana (mana! "{1}{B/G}"), .exileSelf], zone := .graveyard, sorcerySpeed := true
               body := Body.of (make 1 elf22) }]
defcard 244 "Sygg's Command" "{1}{W}{U}" "Kindred Sorcery — Merfolk" [
  spellModes [copyMode .merfolk, mode (gain theirCreatures [.has .lifelink]) [tgtPlayer],
    mode (.draw .target 1) [tgtPlayer], mode (.tap T >> .putCounters T .stun 1) [tgt .creature]] 2 2]
defcard 245 "Tam, Mindful First-Year" "{1}{G/U}" "Legendary Creature — Gorgon Wizard" 2/2 [
  teamHas (.mine &&& .other) [.addAbility (.hexproofFrom (.sharesColorWith .self))],
  act [.tap] (gain T [.setColors Color.all]) [tgt .mine]]
defcard 246 "Thoughtweft Lieutenant" "{G}{W}" "Creature — Kithkin Soldier" 2/2 [
  whenever (joins (.tribe .kithkin)) (pump T 1 1 [.has .trample]) [tgt .mine]]
defcard 247 "Trystan's Command" "{4}{B}{G}" "Kindred Sorcery — Elf" [
  spellModes [copyMode .elf, mode (.toHand T) [{ fromYard .permanentCard with hi := 2 }],
    mode (.destroy T) [tgt (.creature ||| .enchantment)],
    mode (pump theirCreatures 3 3 >> .untap theirCreatures) [tgtPlayer]] 2 2]
defcard 248 "Twinflame Travelers" "{2}{U}{R}" "Creature — Elemental Sorcerer" 3/3 [.flying,
  static (.extraTrigger none (.tribe .elemental &&& .yours &&& .other))]
defcard 249 "Vibrance" "{3}{R/G}{R/G}" "Creature — Elemental Incarnation" 4/4 [
  etbPaidWith .red (damageAny 3) [anyTarget],
  etbPaidWith .green (.search .you .land 1 .hand >> .gainLife .you 2), evoke (mana! "{R/G}{R/G}")]
defcard 250 "Voracious Tome-Skimmer" "{U/B}{U/B}{U/B}" "Creature — Faerie Rogue" 2/3 [.flying,
  whenever (.casts .you .any) (.mayPay .you [.life 1] (.draw .you 1) .skip) (given := ~~~.yourTurn)]
defcard 251 "Wary Farmer" "{1}{G/W}{G/W}" "Creature — Kithkin Citizen" 3/3 [
  atYour .endStep (surveil 1) (cond := .cmp (.creaturesEntered .you true) .ge 1)]
defcard 252 "Wistfulness" "{3}{G/U}{G/U}" "Creature — Elemental Incarnation" 6/5 [
  etbPaidWith .green (.exile T) [tgt (.theirs &&& (.artifact ||| .enchantment))],
  etbPaidWith .blue (.draw .you 2 >> .discard .you 1), evoke (mana! "{G/U}{G/U}")]

defcard 253 "Chronicle of Victory" "{6}" "Legendary Artifact" [static (.replacement (.asEnters .creatureType)),
  teamGets (.mine &&& .chosenType) 2 2 [.has .firstStrike, .has .trample],
  whenever (.casts .you .chosenType) (.draw .you 1)]
defcard 254 "Dawn-Blessed Pennant" "{1}" "Artifact" [
  static (.replacement (.asEnters (.creatureTypeAmong lorwynTypes))),
  whenever (.enters (.yours &&& .chosenType)) (.gainLife .you 1),
  act [.mana (mana! "{2}"), .tap, .sacrificeSelf] (.toHand T) [fromYard .chosenType]]
defcard 255 "Firdoch Core" "{3}" "Kindred Artifact — Shapeshifter" [changeling, tapForAny,
  act [.mana (mana! "{4}")] (gain me [.addTypes [.artifact, .creature], .setPT (some 4) (some 4)])]
defcard 256 "Foraging Wickermaw" "{2}" "Artifact Creature — Scarecrow" 1/3 [etb (surveil 1),
  .activated { cost := [.mana (mana! "{1}")], perTurn := some 1
               body := Body.of (.chooseValue .color >> .addMana .chosenColor >> gain me [.isChosenColor]) }]
defcard 257 "Gathering Stone" "{4}" "Artifact" [static (.replacement (.asEnters .creatureType)),
  static (.spellCost .you .chosenType (.less 1)),
  whenever (.either (.enters .self) (.begins .upkeep .you))
    (.lookAt (.top .you 1) >> .note 0 >>
      .ite (.isA .it .chosenType)
        (.mayDo .you (.reveal it >> .toHand (.ref (.noted 0))) .skip (.may (.toGraveyard (.ref (.noted 0)))))
        (.may (.toGraveyard (.ref (.noted 0)))))]
defcard 258 "Mirrormind Crown" "{4}" "Artifact — Equipment" [
  static (.replacement (.tokensAreCopies .attached))
    (cond := .isA .attached .creature &&& .cmp (.thisTurn .tokensCreated .you) .eq 0),
  .equip (mana! "{2}")]
defcard 259 "Puca's Eye" "{2}" "Artifact" [
  etb (.draw .you 1 >> .chooseValue .color >> .modify me [.isChosenColor] .forever),
  .activated { cost := [.mana (mana! "{3}"), .tap], body := Body.of (.draw .you 1), cond := .cmp vivid .eq 5 }]
defcard 260 "Springleaf Drum" "{1}" "Artifact" [
  act [.tap, .tapOthers 1 .creature] (.addMana (.anyOneColor 1))]
defcard 261 "Stalactite Dagger" "{2}" "Artifact — Equipment" [etb (make 1 shapeshifter11),
  attachedGets 1 1 [.allCreatureTypes], .equip (mana! "{2}")]

/-- "As this land enters, you may pay 2 life.  If you don't, it enters tapped." -/
def shockland : List Ability := [static (.replacement (.entersTappedUnless [.life 2]))]

defcard 262 "Blood Crypt" "" "Land — Swamp Mountain" shockland
defcard 263 "Eclipsed Realms" "" "Land" [
  static (.replacement (.asEnters (.creatureTypeAmong lorwynTypes))), tapFor [.colorless],
  act [.tap] (.addMana (.anyOneColor 1) { onlyCast := some .chosenType, orActivate := some .chosenType })]
reprint 264 "Evolving Wilds"
defcard 265 "Hallowed Fountain" "" "Land — Plains Island" shockland
defcard 266 "Overgrown Tomb" "" "Land — Swamp Forest" shockland
defcard 267 "Steam Vents" "" "Land — Island Mountain" shockland
defcard 268 "Temple Garden" "" "Land — Forest Plains" shockland
reprint 269 "Plains"
reprint 270 "Island"
reprint 271 "Swamp"
reprint 272 "Mountain"
reprint 273 "Forest"

end MTG.Cards.ECL
