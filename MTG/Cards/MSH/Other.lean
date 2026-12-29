import MTG.Cards.Registry
import MTG.Cards.FDN.Gold
import MTG.Cards.MSH.Tokens

/-! # Marvel Super Heroes: colorless cards and lands -/

namespace MTG.Cards.MSH
open Filter Ability

defcard 242 "A.I.M. Synthoids" "{2}" "Artifact Creature — Robot Villain" 1/3 [etb (surveil 2)]
defcard 243 "Arc Reactor" "{5}" "Artifact" [.kw .improvise, entersTapped,
  tapFor [.colorless, .colorless, .colorless]]
defcard 244 "Captain America's Shield" "{2}" "Legendary Artifact — Equipment" [.indestructible,
  attachedGets 0 8 [.has .vigilance],
  whenever (.attacks (.is .attached)) (.tap T) [tgt (.creature &&& .controlledBy .event)],
  .equip (mana! "{2}")]
defcard 245 "Cosmic Cube" "{5}" "Artifact" [ward2,
  whenever (.playerAttacks .you .creature 1) (.lookAt (.top .you 6) >> .note 0 >>
    .castFree it 1 { cost := .free, filter := .mvLE (.greatest .power (field (.mine &&& .attacking))) } >>
    .toLibrary (.all .library (.is (.noted 0))) .bottomRandom)]
defcard 246 "Dependable Quinjet" "{3}" "Artifact — Vehicle" 3/3 [.flying, tapForAny, .crew 4]
defcard 247 "H.E.R.B.I.E. Scout Unit" "{4}" "Artifact Creature — Robot Scout" 2/1 [.flying,
  etb (.draw .you 1 >> .chooseObjects .you .hand (.land &&& .owned) 0 1 >> .toBattlefield it (tapped := true))]
defcard 248 "Iron Man Armor" "{3}" "Artifact — Equipment" [etb (.attach .self .target) [tgt .mine],
  attachedGets 2 1 [.has .flying],
  let n := countField (.artifact &&& .yours)
  act [.mana (mana! "{2}")] (.whenC (~~~(.isA .self .creature)) (gain me [.addTypes [.artifact, .creature],
    .setSubtypes [.creature .construct, .creature .hero], .setPT (some 0) (some 0), .has .flying,
    .addAbility (selfGets n n)])),
  .equip (mana! "{2}")]
defcard 249 "S.H.I.E.L.D. Helicarrier" "{4}" "Artifact — Vehicle" 4/5 [.flying, etb (make 2 soldier11), .crew 6]
defcard 250 "Super-Adaptoid" "{2}" "Legendary Artifact Creature — Robot Villain" 0/2 [
  staticIn everywhere (.defines [.setPT (some (countField (.legendary &&& .mine))) none]),
  let learn (k : KeywordKind) : Effect := .whenC (.isA .target (.keyword k) &&& ~~~(.isA .self (.keyword k)))
    (.putCounters me (.keyword k) 1)
  whenever (.either (.enters .self) (.attacks .self)) (.all ([.haste, .flying, .firstStrike, .doubleStrike,
    .deathtouch, .indestructible, .lifelink, .menace, .reach, .trample, .vigilance].map learn))
    [tgt (.creature &&& .other)]]
defcard 251 "The Ten Rings" "{8}" "Legendary Artifact" [static (.player .you (.maxHandSize 10)),
  let hand : Amount := .count (.all .hand .owned)
  atYour .endStep (.draw .you (10 - hand)) (cond := .cmp hand .lt 10)]
defcard 252 "Ultron, Artificial Malevolence" "{3}" "Legendary Artifact Creature — Robot Villain" 2/4 [
  whenever (.enters (.artifact &&& .nontoken &&& .yours &&& .other)) (.mayPay .you [.mana (mana! "{2}")]
    (.createCopy .you 1 .event >> .modify (.only it .noncreature) [.addTypes [.creature],
      .addSubtypes [.creature .robot, .creature .villain], .setPT (some 2) (some 2)] .forever) .skip)]
defcard 253 "Ultron Drone" "{3}" "Artifact Creature — Robot Villain" 2/3 [
  powers (mana! "{6}") (grow me 2 >> make 1 robot22)]
defcard 254 "Vibranium Energy Daggers" "{1}" "Artifact — Equipment" [.indestructible, attachedGets 2 2,
  .equip (mana! "{3}")]
defcard 255 "The Vision" "{4}" "Legendary Artifact Creature — Robot Hero" 2/5 [.flying, .vigilance,
  .triggered { event := .casts .you .noncreature
               body := { modal := true, unchosenThisTurn := true
                         modes := [mode (gain me [.has .doubleStrike]), mode (gain me [.has .indestructible]),
                           mode (.draw .you 1)] } }]
defcard 256 "Viv Vision, Teen Synthezoid" "{3}" "Legendary Artifact Creature — Robot Hero" 2/2 [.flying,
  attacks (.whenC (.cmp (.stat .power .self) .ge 4) (.draw .you 1)), powers (mana! "{7}") (grow me 2)]
defcard 257 "A.I.M. Labs" "" "Land" (gainLand .blue .black)
defcard 258 "Asgardian Citadel" "" "Land" (gainLand .red .white)
defcard 259 "Avengers Hangar" "" "Land" (gainLand .white .blue)
defcard 260 "Avengers Tower" "" "Land" [tapFor [.colorless],
  act [.tap] (.addMana (.anyOneColor 1) { onlyCast := some hero, orActivate := some hero }),
  act [.mana (mana! "{4}"), .tap] (.dig 3 hero 1 (pos := .bottom))]
defcard 261 "Baxter Building" "" "Land" [tapFor [.colorless],
  act [.mana (mana! "{4}"), .tap] (.times 4 (.addMana (.anyOneColor 1))),
  .activated { cost := [.mana (mana! "{4}"), .tap], body := Body.of (.draw .you 1)
               cond := youControl (.creature &&& .stat .toughness .ge 4) }]
defcard 262 "Birnin Zana Plaza" "" "Land" (gainLand .green .white)
defcard 263 "Castle Doom" "" "Land" [tapFor [.colorless],
  act [.tap] (.addMana (.anyOneColor 1) { onlyCast := some .artifact }),
  actSorcery [.mana (mana! "{3}"), .tap, .sacrifice 1 .artifact] (make 1 doombot)]
defcard 264 "Dark Fortress" "" "Land" (fastLand .black .red)
defcard 265 "Fisk Tower" "" "Land" (gainLand .white .black)
defcard 266 "Gathering Place" "" "Land" (fastLand .green .white)
defcard 267 "Gleaming Bastion" "" "Land" (fastLand .white .blue)
defcard 268 "Hell's Kitchen" "" "Land" (gainLand .black .red)
defcard 269 "Hidden Lair" "" "Land" (fastLand .blue .black)
defcard 270 "Los Diablos Missile Base" "" "Land" (gainLand .red .green)
defcard 271 "Pym Technologies" "" "Land" (gainLand .green .blue)
defcard 272 "Stark Industries" "" "Land" (gainLand .blue .red)
defcard 273 "Subterranean Cavern" "" "Land" (gainLand .black .green)
defcard 274 "Surveillance Room" "" "Land" [etb (surveil 1), tapFor [.colorless],
  act [.mana (mana! "{1}"), .tap] (.addMana (.anyOneColor 1))]
defcard 275 "Training Compound" "" "Land" (fastLand .red .green)
defcard 276 "Villainous Hideout" "" "Land" [tapFor [.colorless],
  act [.tap] (.addMana (.anyOneColor 1) { onlyCast := some villain, orActivate := some villain }),
  actSorcery [.mana (mana! "{3}"), .tap] (Act.connive .target) [tgt (villain &&& .yours)]]
reprint 277 "Plains"
reprint 279 "Island"
reprint 281 "Swamp"
reprint 283 "Mountain"
reprint 285 "Forest"

end MTG.Cards.MSH
