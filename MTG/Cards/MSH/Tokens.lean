import MTG.Cards.ECL.Tokens

/-! # Marvel Super Heroes: tokens, and shorthand that several cards share -/

namespace MTG.Cards.MSH
open Filter Ability

/-! ## Tokens -/

private def legend (f : Face) : Face := { f with line := { f.line with supertypes := [.legendary] } }
private def attacksIfAble : Ability := selfHas [.quality .mustAttack]

/-- a colorless artifact creature token -/
def robot (name : String) (p t : Int) : Face :=
  let f := tok name [] [.robot, .villain] p t
  { f with line := { f.line with types := [.artifact, .creature] } }
def robot22 := robot "Robot Villain" 2 2
def doombot := robot "Doombot" 3 3

def hero32 := tok "Hero" [.white] [.hero] 3 2 [.vigilance]
def villain21 := tok "Villain" [.black] [.villain] 2 1 [.menace]
def soldier11 := tok "Soldier" [.white] [.soldier] 1 1
def merfolk11 := tok "Merfolk" [.blue] [.merfolk] 1 1
def insect11 := tok "Insect" [.green] [.insect] 1 1
def squirrel11 := tok "Squirrel" [.green] [.squirrel] 1 1
def wall04 := tok "Wall" [] [.wall] 0 4 [.defender]
def leviathan65 := tok "Leviathan" [.blue] [.leviathan] 6 5 [.hexproof]
def alien11 := tok "Alien" [.red] [.alien] 1 1 [.haste] [attacksIfAble]
/-- It may mill a card as it attacks. -/
def moloid := tok "Moloid" [.green] [.minion] 1 1 [] [attacks (.may (.mill .you 1))]
def redwing := legend (tok "Redwing" [.blue] [.bird, .scout] 1 1 [.flying] [attacks (surveil 1)])
def theVoid := legend (tok "The Void" [.black] [.horror, .villain] 5 5 [.flying, .indestructible] [attacksIfAble])
def zabu := legend (tok "Zabu" [.green] [.cat] 2 2 [] [landfall (grow me)])
def tigerGod := legend (tok "The Tiger God" [.green] [.cat, .god] 4 4 []
  [selfHas [.quality (.cantBeBlockedByMoreThan 1)]])
def galactus := legend (tok "Galactus" [.black] [.elder, .alien] 16 16 [.flying, .trample]
  [attacks (.destroy T) [tgt .land]])
def sturdyShield : Face :=
  { name := "Sturdy Shield", line := { types := [.artifact], subtypes := [.artifact .equipment] }
    abilities := [attachedGets 1 2, .equip (mana! "{2}")] }

/-! ## Descriptions -/

def hero : Filter := .tribe .hero
def villain : Filter := .tribe .villain
def equipment : Filter := .subtype (.artifact .equipment)
def vehicle : Filter := .subtype (.artifact .vehicle)
def planCard : Filter := .subtype (.enchantment .plan)

/-- everything while `c` holds, and nothing otherwise -/
def onlyIf (c : Cond) : Filter := .stat .manaValue .ge (.ite c 0 1000000)

/-- the only attacking creature there is (506.5) -/
def aloneInCombat : Filter := .attacking &&& onlyIf (.cmp (countField .attacking) .eq 1)

/-- "two or more creature cards are in your graveyard" -/
def twoDead : Cond := .cmp (countYard .creature) .ge 2

/-- "if the first … entered this turn or you control a basic land" -/
def freshOrBasic : Cond := .isA .self .arrivedThisTurn ||| youControl .basicLand

/-! ## Abilities -/

/-- "Power-up — [mana]: …" -/
def powers (m : ManaCost) (e : Effect) (targets : List TargetSpec := []) : Ability :=
  .powerUp { cost := [.mana m], body := Body.of e targets }

/-- "[mana]: Transform this.  Activate only as a sorcery." -/
def turns (m : ManaCost) : Ability := actSorcery [.mana m] (.transform me)

def basicLandcycling : Ability := .cycling (mana! "{2}") .basicLand

/-- "Whenever this is dealt damage, …": once, however many sources deal it -/
def enrage (e : Effect) : Ability :=
  whenever (.oneOrMore (.dealsDamage .any (some .self) none none)) e

/-- "Whenever you draw your second card each turn, …" -/
def onSecondDraw (e : Effect) (targets : List TargetSpec := []) : Ability :=
  whenever (.draws .you) e targets (given := secondDraw)

def ward1 : Ability := .ward [.mana (mana! "{1}")]
def ward2 : Ability := .ward [.mana (mana! "{2}")]

/-! ### Teamwork -/

def teamwork (n : Nat) : Ability := .kwN .teamwork n

/-- "if this spell was cast using teamwork" -/
def team : Cond := .paid "teamwork"

/-- The same in a description of targets.  A card that isn't on the stack yet could still be cast that way,
so the wider choice counts there. -/
def teamTargets : Cond := team ||| ~~~(.isA .self .spell)

/-- one mode, or both of them with teamwork -/
def teamModes (ms : List Mode) : Ability := spellModes ms (.ite team 2 1) (.ite team 2 1)

/-! ### Plans -/

/-- "put a plan counter on this enchantment" -/
def plan : Effect := .putCounters me (.named "plan") 1

/-- "When the `n`th plan counter is put on this enchantment, sacrifice it and …" -/
def planThen (n : Nat) (e : Effect) : Ability :=
  whenever (.nthCounter (.named "plan") n .self) (.sacrificeThose me >> e)

/-- "…, sacrifice it.  When you do, …" -/
def planWhenDone (n : Nat) (e : Effect) (targets : List TargetSpec := []) : Ability :=
  planThen n (.whenC (.isA .it .any) (.whenYouDo (Body.of e targets)))

/-! ### Everything else -/

/-- "Exile the top `n` cards of your library.  You may play them." -/
def impulse (n : Amount) (d : Duration) : Effect := .exileTop .you n >> .mayPlay it playIt d

/-- "Exile target ….  Return it at the beginning of the next end step." -/
def backLater : Effect := .exile T >> .note 0 >>
  .delayed (.begins .endStep .each) (Body.of (.toBattlefield (.ref (.noted 0))))

/-- "any other target" -/
def anyOtherTarget : TargetSpec :=
  { filter := some ((.creature ||| .planeswalker ||| .type .battle) &&& .other), players := some .each }

/-- "sacrifice an artifact or discard …" -/
def scrapOrDiscard (f : Filter := .any) : Cost := .either (.sacrifice 1 .artifact) (.discard 1 f)

/-- a land that enters tapped, gains its controller 1 life, and taps for either color -/
def gainLand (a b : Color) : List Ability := [entersTapped, etb (.gainLife .you 1), tapForOneOf [a, b]]

/-- a land that taps for {C}, or for either color while it's new or there is a basic land -/
def fastLand (a b : Color) : List Ability := [tapFor [.colorless],
  .activated { cost := [.tap], cond := freshOrBasic, body := Body.of (.addMana (.oneOf [.color a, .color b])) }]

end MTG.Cards.MSH
