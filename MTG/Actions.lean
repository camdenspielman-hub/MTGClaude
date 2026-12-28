import MTG.Events

/-!
# Keyword actions and keyworded abilities as shorthand

Rule 701 defines most keyword actions as longer instructions, and rule 702 defines some keywords as
restrictions on the ability that follows them.  They are written here in the card language, next to
the rule that defines them.  Actions that need the engine's help (scry, proliferate, fight, …) are
constructors of `Effect` instead.
-/

namespace MTG

/-! ## Predefined tokens (111.10) that aren't in `MTG.Events` -/

namespace Token

private def artifact (t : ArtifactType) (name : String) (abilities : List Ability) : Face :=
  { name, line := { types := [.artifact], subtypes := [.artifact t] }, abilities }

private def onlyArtifacts : ManaRider := { notCast := some (~~~(.type .artifact)) }

@[cr "111.10d"]
def walker : Face := creature "Walker" [.black] [.zombie] 2 2

@[cr "111.10e"]
def shard : Face :=
  { name := "Shard", line := { types := [.enchantment], subtypes := [.enchantment .shard] }
    abilities := [.activated { cost := [.mana [.generic 2], .sacrificeSelf]
                               body := Body.of (.scry 1 >> .draw .you 1) }] }

@[cr "111.10i" "701.53b"]
def incubator : Face := artifact .incubator "Incubator"
  [.activated { cost := [.mana [.generic 2]], body := Body.of (.transform (.ref .self)) }]

/-- The back of an Incubator token. -/
@[cr "111.10i" "701.53b"]
def phyrexian : Face :=
  { name := "Phyrexian Token", power := some 0, toughness := some 0
    line := { types := [.artifact, .creature], subtypes := [.creature .phyrexian] } }

/-- A Role token: an Aura with enchant creature. -/
def role (name : String) (abilities : List Ability) : Face :=
  { name, line := { types := [.enchantment], subtypes := [.enchantment .aura, .enchantment .role] }
    abilities := .keyword { kind := .enchant, quality := .type .creature } :: abilities }

private def enchanted (mods : List Mod) : Ability := .static (.modifyAttached mods)

@[cr "111.10j"]
def cursed : Face := role "Cursed" [enchanted [.setPT (some 1) (some 1)]]
@[cr "111.10k"]
def monster : Face := role "Monster" [enchanted [.modPT 1 1, .addAbility (.keyword { kind := .trample })]]
@[cr "111.10m"]
def royal : Face := role "Royal"
  [enchanted [.modPT 1 1, .addAbility (.keyword { kind := .ward, cost := [.mana [.generic 1]] })]]
@[cr "111.10n"]
def sorcerer : Face := role "Sorcerer" [enchanted [.modPT 1 1,
  .addAbility (.triggered { event := .attacks .self, body := Body.of (.scry 1) })]]
@[cr "111.10p"]
def virtuous : Face :=
  let n : Amount := .count (.all .battlefield (.type .enchantment &&& .controlledBy .you))
  role "Virtuous" [enchanted [.modPT n n]]
@[cr "111.10q"]
def wicked : Face := role "Wicked" [enchanted [.modPT 1 1],
  .triggered { event := .dies .self, body := Body.of (.loseLife .opponents 1) }]
@[cr "111.10r"]
def youngHero : Face := role "Young Hero" [enchanted [.addAbility (.triggered {
  event := .attacks .self, cond := .cmp (.stat .toughness .self) .le 3
  body := Body.of (.putCounters (.ref .self) .p1p1 1) })]]

@[cr "111.10t"]
def junk : Face := artifact .junk "Junk" [.activated {
  cost := [.tap, .sacrificeSelf], sorcerySpeed := true
  body := Body.of (.exileTop .you 1 >>
    .mayPlay (.ref .it) { zone := .exile, lands := true } .endOfTurn) }]
@[cr "111.10u"]
def lander : Face := artifact .lander "Lander" [.activated {
  cost := [.mana [.generic 2], .tap, .sacrificeSelf]
  body := Body.of (.search .you (.type .land &&& .supertype .basic) 1 .battlefield (tapped := true)) }]
@[cr "111.10v"]
def mutagen : Face := artifact .mutagen "Mutagen" [.activated {
  cost := [.mana [.generic 1], .tap, .sacrificeSelf], sorcerySpeed := true
  body := Body.of (.putCounters (.ref (.target 0)) .p1p1 1) [{ filter := some (.type .creature) }] }]
@[cr "111.10w"]
def vibranium : Face := artifact .vibranium "Vibranium" [.keyword { kind := .indestructible },
  .activated { cost := [.tap], body := Body.of (.addMana (.exactly [.colorless]) onlyArtifacts) }]
@[cr "111.10x"]
def heartwood : Face := { artifact .heartwood "Heartwood" [.activated {
    cost := [.tap], body := Body.of (.addMana (.oneOf [.color .red, .color .green])) }] with
  colorIndicator := [.red, .green] }

end Token

/-! ## Keyword actions (701) -/

namespace Act

private def yours : Filter := .controlledBy .you
private def creature : Filter := .type .creature
private def mine : Sel := .all .battlefield (creature &&& yours)
private def has (k : KeywordKind) : Mod := .addAbility (.keyword { kind := k })

/-- `n` cards looked at from the top of your library, remembered as note 0. -/
private def lookAt (n : Amount) : Effect := .lookAt (.top .you n) >> .note 0
/-- those of them that are still in the library -/
private def looked : Sel := .all .library (.is (.noted 0))

@[cr "701.16a"]
def investigate (n : Amount := 1) : Effect := .create .you n Token.clue

/-- Convert is what some cards call transforming (701.28). -/
@[cr "701.28a" "701.28b" "701.28c"]
def convert (s : Sel) : Effect := .transform s

/-- Look at the top `n` cards of an opponent's library, and put any number on the bottom. -/
@[cr "701.29a"]
def fateseal (n : Amount) : Effect := .fateseal n

@[cr "701.35a"]
def detain (s : Sel) : Effect :=
  .modify s [.quality .cantAttack, .quality .cantBlock, .quality .cantActivate] .untilYourNextTurn

@[cr "701.36a" "701.36b"]
def populate : Effect :=
  .chooseObjects .you .battlefield (creature &&& .token &&& yours) 1 1 >>
    .whenC (.isA .it .any) (.createCopy .you 1 .it)

/-- X is noted, so that other abilities can refer to it with `Amount.notedNumber` (701.37c). -/
@[cr "701.37a" "701.37b" "701.37c"]
def monstrosity (n : Amount) : Effect := .whenC (~~~(.designated "monstrous"))
  (.noteNumber .self n >> .putCounters (.ref .self) .p1p1 n >> .designate (.ref .self) "monstrous")

@[cr "701.39a"]
def bolster (n : Amount) : Effect :=
  .chooseObjects .you .battlefield
      (creature &&& yours &&& .stat .toughness .le (.least .toughness mine)) 1 1 >>
    .putCounters (.ref .it) .p1p1 n

private def faceDown (s : Sel) (mark : String) : Effect :=
  .putOnto s { underYou := true, faceDown := true, marks := [mark] }

@[cr "701.40a"]
def manifest (s : Sel) : Effect := faceDown s "manifested"
/-- "Manifest the top `n` cards of your library", one at a time. -/
@[cr "701.40e"]
def manifestTop (n : Amount := 1) : Effect := .times n (manifest (.top .you 1))
@[cr "701.58a"]
def cloak (s : Sel) : Effect := faceDown s "cloaked"
@[cr "701.58e"]
def cloakTop (n : Amount := 1) : Effect := .times n (cloak (.top .you 1))
@[cr "701.62a" "701.62b"]
def manifestDread : Effect :=
  lookAt 2 >> .chooseObjects .you .library (.is (.noted 0)) 1 1 >> manifest (.ref .it) >>
    .toGraveyard looked >> .deed .manifestDread .self none

/-- The targets of "support `n`"; on a permanent it says "other". -/
@[cr "701.41a"]
def supportTargets (n : Amount) (onPermanent : Bool) : TargetSpec :=
  { filter := some (if onPermanent then creature &&& ~~~.self else creature), lo := 0, hi := n }
@[cr "701.41a"]
def support : Effect := .putCounters (.ref (.target 0)) .p1p1 1

@[cr "701.44a" "701.44b" "701.44c"]
def explore (r : Ref) : Effect := .as (.controller r) (
  .reveal (.top .you 1) >> .note 0 >> .ite (.isA (.noted 0) (.type .land)) (.toHand looked)
    (.putCounters (.ref r) .p1p1 1 >> .may (.toGraveyard looked)))

@[cr "701.46a"]
def adapt (n : Amount) : Effect :=
  .whenC (~~~(.isA .self (.counter .p1p1))) (.putCounters (.ref .self) .p1p1 n)

/-- The word for a creature type. -/
def _root_.MTG.CreatureType.printed (t : CreatureType) : String :=
  ((CreatureType.table.find? (·.2 == t)).map (·.1)).getD ""

@[cr "701.47a" "701.47b" "701.47c"]
def amass (t : CreatureType) (n : Amount) : Effect :=
  let army : Filter := .subtype (.creature .army) &&& creature &&& yours
  .whenC (.cmp (.count (.all .battlefield army)) .eq 0)
      (.create .you 1 (Token.creature (t.printed ++ " Army") [.black] [t, .army] 0 0)) >>
    .chooseObjects .you .battlefield army 1 1 >> .putCounters (.ref .it) .p1p1 n >>
    .modify (.ref .it) [.addSubtypes [.creature t]] .forever

/-- "You may discard a card. If you do, draw a card. If you didn't, you may reveal a Lesson card you own
from outside the game and put it into your hand." -/
@[cr "701.48a"]
def learn : Effect := .mayDo .you (.discard .you 1) (.draw .you 1)
  (.wish .you (.subtype (.spell .lesson)) 1 .hand)

@[cr "701.50a" "701.50b" "701.50d" "701.50e"]
def connive (r : Ref) (n : Amount := 1) : Effect := .whenC (.cmp n .ge 1) (.as (.controller r) (
  .wouldDo .connive r (.draw .you n >> .discard .you n >> .note 1 >>
    .putCounters (.ref r) .p1p1 (.count (.only (.ref (.noted 1)) (~~~(.type .land)))))))

@[cr "701.53a"]
def incubate (n : Amount) : Effect := .createDoubleFaced .you 1 Token.incubator Token.phyrexian n

private def ringBearer : Filter := .designated "ring-bearer" &&& yours
private def ringCount : Amount := .playerCounters (.named "the Ring") .you

/-- The Ring: each ability after the first is there once the Ring has tempted you often enough. -/
@[cr "701.54c"]
def theRing : List Ability := [
  .static (.modify ringBearer [.addSupertypes [.legendary],
    .addAbility (.static (.modifySelf
      [.quality (.cantBeBlockedBy (.stat .power .gt (.stat .power .self)))]))]),
  .triggered { event := .attacks ringBearer, whenever := .cmp ringCount .ge 2
               body := Body.of (.draw .you 1 >> .discard .you 1) },
  .triggered { event := .becomesBlockedBy ringBearer creature, whenever := .cmp ringCount .ge 3
               body := Body.of (.consider (.ref .eventSource) >>
                 .delayed (.begins .endCombat .each) (Body.of (.sacrificeThose (.ref .it)))) },
  .triggered { event := .dealsDamage ringBearer none (some .each) (some true)
               whenever := .cmp ringCount .ge 4, body := Body.of (.loseLife .opponents 3) }]

/-- "The Ring tempts you." -/
@[cr "701.54a" "701.54b" "701.54c" "701.54d" "701.54e"]
def ringTempts : Effect :=
  .whenC (.cmp ringCount .eq 0) (.emblem .you theRing) >>
    .playerCounters .you (.named "the Ring") 1 >>
    .chooseObjects .you .battlefield (creature &&& yours) 1 1 >>
    .whenC (.isA .it .any) (.note 0 >> .undesignate (.all .battlefield ringBearer) "ring-bearer" >>
      .designate (.ref (.noted 0)) "ring-bearer")

@[cr "701.55a" "701.55b" "701.55c" "701.55d"]
def villainousChoice (w : Who) (la : String) (a : Effect) (lb : String) (b : Effect) : Effect :=
  .eachPlayer w (.dilemma (.choose .current la a lb b))

@[cr "701.57a"]
def discover (n : Amount) : Effect := .exileUntilCheaper n true true

/-- Suspected creatures have menace and can't block. -/
@[cr "701.60a" "701.60b" "701.60c" "701.60d"]
def suspect (s : Sel) : Effect := .consider (.only s (~~~(.designated "suspected"))) >>
  .designate (.ref .it) "suspected" >>
    .modify (.ref .it) [.addAbility (.static (.modifySelf [has .menace, .quality .cantBlock])
      (.designated "suspected"))] .forever
@[cr "701.60a"]
def unsuspect (s : Sel) : Effect := .undesignate s "suspected"

@[cr "701.61a"]
def forage : Cost := .either (.exileFrom .graveyard 3 .any) (.sacrifice 1 (.subtype (.artifact .food)))

@[cr "701.63a" "701.63b"]
def endure (r : Ref) (n : Nat) : Effect := if n == 0 then .skip else
  .choose (.controller r) "put counters on it" (.putCounters (.ref r) .p1p1 n)
    "create a Spirit" (.create (.controller r) 1 (Token.creature "Spirit" [.white] [.spirit] n n))

@[cr "701.64a" "701.64b"]
def harness : Effect := .designate (.ref .self) "harnessed"

@[cr "701.65a" "701.65b"]
def airbend (s : Sel) : Effect := .eachObject s (.exile (.ref .current) >>
  .as (.owner .current) (.mayPlay (.ref .it)
    { zone := .exile, cost := .alternative [.mana [.generic 2]] } .forever)) >>
  .whenC (.isA .it .any) (.deed .airbend .self none)

/-- Earthbend targets a land you control. -/
@[cr "701.66a"]
def earthbendTarget : TargetSpec := { filter := some (.type .land &&& yours) }
@[cr "701.66a" "701.66b"]
def earthbend (n : Amount) : Effect :=
  let land : Sel := .ref (.target 0)
  .modify land [.addTypes [.creature], .setPT (some 0) (some 0), has .haste] .forever >>
    .putCounters land .p1p1 n >>
    .delayed (.either (.dies (.is (.target 0))) (.exiled (.is (.target 0))))
      (Body.of (.toBattlefield (.ref .eventCard) (underYou := true) (tapped := true))) >>
    .deed .earthbend .self (some (.target 0))

@[cr "701.68a" "701.68d"]
def blight (n : Amount) : Effect :=
  .chooseObjects .you .battlefield (creature &&& yours) 1 1 >> .putCounters (.ref .it) .m1m1 n >>
    .deed .blight .self (some .it)
/-- "You may blight `n`" as a cost. -/
@[cr "701.68b"]
def blightCost (n : Amount) : Cost := .blight n

@[cr "701.70a"]
def recruit : Effect := .draw .you 1 >> .discard .you 1 >>
  .whenC (.isA .it (~~~(.type .land)))
    (.create .you 1 (Token.creature "Human Soldier" [.white] [.human, .soldier] 1 1))

def jaceToken : Face :=
  { name := "Jace", colorIndicator := [.blue], loyalty := some 0
    line := { types := [.planeswalker], subtypes := [.planeswalker .jace] }
    abilities := [.activated { cost := [.loyalty (-1)], body := Body.of (.surveil 1) },
      .activated { cost := [.loyalty (-3)], body := Body.of (.draw .you 1) }] }

@[cr "701.71a"]
def empowerJace (n : Amount) : Effect :=
  let jace : Filter := .token &&& .subtype (.planeswalker .jace) &&& yours
  .whenC (.cmp (.count (.all .battlefield jace)) .eq 0) (.create .you 1 jaceToken) >>
    .chooseObjects .you .battlefield jace 1 1 >> .putCounters (.ref .it) .loyalty n

private def borg : List Mod := [.addTypes [.artifact, .creature], .setSubtypes [.creature .borg]]

@[cr "701.72a" "701.72c"]
def assimilate (s : Sel) : Effect :=
  .modify s (.control .you :: borg) .forever >> .putCounters s .p1p1 1 >>
    .deed .assimilate .self (some .it)
/-- … a card in another zone -/
@[cr "701.72b"]
def assimilateCard (s : Sel) : Effect :=
  .toBattlefield s (underYou := true) (counters := [(.p1p1, 1)]) (mods := borg) >>
    .deed .assimilate .self (some .it)

/-- A card in exile becomes plotted, though nobody took the plot special action (702.170c). -/
@[cr "702.170c"]
def becomePlotted (s : Sel) : Effect := .eachObject s (.designate (.ref .current) "plotted" >>
  .as (.owner .current) (.mayPlay (.ref .current)
    { zone := .exile, cost := .free, sorcerySpeed := true, laterTurns := true } .forever))

/-- A card in exile becomes foretold, perhaps with a foretell cost (702.143d). -/
@[cr "702.143d"]
def becomeForetold (s : Sel) (cost : List Cost) : Effect :=
  .eachObject s (.designate (.ref .current) "foretold" >>
    .as (.owner .current) (.mayPlay (.ref .current)
      { zone := .exile, cost := .alternative cost, laterTurns := true, tag := "foretold" } .forever))

end Act

/-! ## Keywords in front of an ability -/

namespace Ability

private def anyTime : List ZoneKind := [.battlefield]

/-- "As long as …, this has [ability]" -/
def whileC (c : Cond) (as : List Ability) : Ability := .static (.modifySelf (as.map .addAbility)) c

/-- "Forecast — [ability]": activated from hand during your upkeep. -/
@[cr "702.57a" "702.57b"]
def forecast (cost : List Cost) (e : Effect) (targets : List TargetSpec := []) : Ability :=
  .activated { cost := cost ++ [.revealSelf], body := Body.of e targets, zone := .hand
               cond := .step .upkeep, yourTurnOnly := true, perTurn := some 1 }

@[cr "702.142a"]
def boast (a : Activated) : Ability :=
  .activated { a with cond := a.cond &&& .designated "attacked this turn", perTurn := some 1
                      deed := some .boast }

@[cr "702.177a"]
def exhaust (a : Activated) : Ability := .activated { a with once := true, deed := some .exhaust }

@[cr "702.193a"]
def powerUp (a : Activated) : Ability := .activated { a with once := true, cheaperIfNew := true, deed := some .powerUp }

@[cr "702.178a" "702.179e" "702.179f"]
def maxSpeed (as : List Ability) : Ability :=
  whileC (.cmp (.playerCounters (.named "speed") .you) .ge 4) as

/-- "∞ — [ability]" -/
@[cr "702.186b"]
def whenHarnessed (as : List Ability) : Ability := whileC (.designated "harnessed") as

/-- "Solved — [ability]" -/
@[cr "702.169a" "702.169b" "702.169c" "702.169d" "720.3c"]
def solved : Ability → Ability
  | .static s c z => .static s (c &&& .designated "solved") z
  | .triggered t => .triggered { t with whenever := t.whenever &&& .designated "solved" }
  | .activated a => .activated { a with cond := a.cond &&& .designated "solved" }
  | a => a

/-- "To solve — [condition]" -/
@[cr "720.3" "720.3a" "720.3b"]
def toSolve (c : Cond) : Ability := .triggered {
  event := .begins .endStep .you, cond := c &&& ~~~(.designated "solved")
  body := Body.of (.designate (.ref .self) "solved") }

/-- A level symbol of a leveler card: base power and toughness and abilities while the number of level
counters is between `lo` and `hi`. -/
@[cr "107.8" "107.8a" "107.8b" "711.2" "711.2a" "711.2b" "711.4" "711.5"]
def level (lo : Nat) (hi : Option Nat) (p t : Int) (as : List Ability := []) : Ability :=
  let n : Amount := .counters (.named "level") .self
  .static (.modifySelf (.setPT (some (.lit p)) (some (.lit t)) :: as.map .addAbility))
    (match hi with
      | some h => .cmp n .ge lo &&& .cmp n .le h
      | none => .cmp n .ge lo)

/-- "{`n`+} [abilities]", with power and toughness if the station symbol has them. -/
@[cr "722.2" "722.2a" "722.2b" "722.2c"]
def stationed (n : Nat) (as : List Ability) (pt : Option (Int × Int) := none) : Ability :=
  .static (.modifySelf ((match pt with
      | some (p, t) => [Mod.addTypes [.creature], .setPT (some (.lit p)) (some (.lit t))]
      | none => []) ++ as.map .addAbility))
    (.cmp (.counters (.named "charge") .self) .ge n)

private def classTag (n : Nat) : String := s!"level {n}"

/-- A class level bar: "[cost]: Level `n` — [abilities]". -/
@[cr "717.2" "717.2a" "717.2b" "717.2d" "717.3"]
def classLevel (n : Nat) (cost : List Cost) (as : List Ability) : List Ability := [
  .activated { cost, sorcerySpeed := true, body := Body.of (.designate (.ref .self) (classTag n))
               cond := (if n ≤ 2 then .always else .designated (classTag (n - 1))) &&&
                 ~~~(.designated (classTag n)) },
  whileC (.designated (classTag n)) as]

/-- "Backup `n`", followed by the abilities printed below it. -/
@[cr "702.165a" "702.165b" "702.165c"]
def backup (n : Nat) (below : List Ability) : List Ability :=
  .triggered { event := .enters .self
               body := Body.of (.putCounters (.ref (.target 0)) .p1p1 n >>
                 .whenC (.isA (.target 0) (~~~.self)) (.backup below))
                 [{ filter := some (.type .creature) }] } :: below

/-- "Partner with [name]" also helps to find the partner (702.124j). -/
@[cr "702.124j"]
def partnerWith (name : String) : List Ability := [
  .static (.partner (.with name)),
  .triggered { event := .enters .self
               body := Body.of (.mayDo (.target 0) (.search (.target 0) (.named name) 1 .hand) .skip .skip) [{ players := some .each }] }]

/-- "Your commander" as something that an instruction affects: with two commanders, you choose one as the
effect is applied (702.124e). -/
@[cr "702.124e"]
def withYourCommander (e : Effect) : Effect := .oneOf (.ref .yourCommander) >> e

/-- What a gift is (702.174d–i); `Who.current` is the player who gets it. -/
@[cr "702.174d"]
def giftFood : Effect := .create .current 1 Token.food
@[cr "702.174e"]
def giftCard : Effect := .draw .current 1
@[cr "702.174f"]
def giftFish : Effect := .create .current 1 (Token.creature "Fish" [.blue] [.fish] 1 1) (tapped := true)
@[cr "702.174g"]
def giftTurn : Effect := .extraTurn .current
@[cr "702.174h"]
def giftTreasure : Effect := .create .current 1 Token.treasure
@[cr "702.174i"]
def giftOctopus : Effect := .create .current 1 (Token.creature "Octopus" [.blue] [.octopus] 8 8)

/-- Promising a gift is an optional cost: choosing an opponent, who is `Who.promised` from then on. -/
@[cr "702.174a" "702.174k"]
def mayGift : Ability := .static (.optionalCost "gift" [] false) .always [.stack]
/-- "Gift a [something]" on a permanent -/
@[cr "702.174b"]
def gift (e : Effect) : List Ability := [mayGift, .triggered {
  event := .enters .self, cond := .paid "gift", body := Body.of (.eachPlayer .promised e >> .deed .giveGift .self none) }]
/-- "Gift a [something]" on an instant or sorcery whose text is `text`: the gift comes first. -/
@[cr "702.174b" "702.174c" "702.174j"]
def giftSpell (e text : Effect) (targets : List TargetSpec := []) : List Ability := [mayGift,
  .spell (Body.of (.whenC (.paid "gift") (.eachPlayer .promised e) >> text >>
    .whenC (.paid "gift") (.deed .giveGift .self none)) targets)]

/-- A spell with a different text if its alternative cost was paid: overload ("each" for "target"),
cleave (without the words in brackets), awaken (with an extra target). -/
@[cr "702.96a" "702.96b" "702.96c" "702.148a" "702.148b" "702.113a" "702.113b"]
def altText (k : KeywordKind) (cost : List Cost) (normal alternative : Mode) : List Ability :=
  let paid : Cond := .paid "alternative text"
  [.keyword { kind := k, cost },
   .spell { modal := true, altText := true, modes := [{ normal with cond := normal.cond &&& ~~~paid },
                                     { alternative with cond := alternative.cond &&& paid }] }]

/-- The awakened land: "put `n` +1/+1 counters on target land you control; it becomes a 0/0 Elemental
creature with haste that's still a land."  The land is target slot `slot`. -/
@[cr "702.113a"]
def awakenLand (n : Nat) (slot : Nat) : Effect :=
  .putCounters (.ref (.target slot)) .p1p1 n >>
    .modify (.ref (.target slot)) [.addTypes [.creature], .addSubtypes [.creature .elemental],
      .setPT (some 0) (some 0), .addAbility (.keyword { kind := .haste })] .forever

/-- "Haunt": the effect happens when this enters and again when the haunted creature dies. -/
@[cr "702.55a" "702.55b" "702.55c"]
def haunt (e : Effect) (targets : List TargetSpec := []) : List Ability := [
  .triggered { event := .enters .self, body := Body.of e targets },
  .triggered { event := .dies .self
               body := Body.of (.exile (.ref .eventCard) >>
                 .delayed (.dies (.is (.target 0))) (Body.of e targets))
                 [{ filter := some (.type .creature) }] }]

end Ability

namespace Filter

@[cr "700.12" "700.12a"]
def outlaw : Filter := .subtype (.creature .assassin) ||| .subtype (.creature .mercenary) |||
  .subtype (.creature .pirate) ||| .subtype (.creature .rogue) ||| .subtype (.creature .warlock)

@[cr "700.16"]
def worthy : Filter := .type .creature &&& .supertype .legendary &&&
  ~~~(.subtype (.creature .villain)) &&& (.color .red ||| .color .white)

end Filter

namespace Token

/-- Map tokens make a creature explore. -/
@[cr "111.10s"]
def map : Face := artifact .map "Map" [.activated {
  cost := [.mana [.generic 1], .tap, .sacrificeSelf], sorcerySpeed := true
  body := Body.of (Act.explore (.target 0))
    [{ filter := some (.type .creature &&& .controlledBy .you) }] }]

end Token

end MTG
