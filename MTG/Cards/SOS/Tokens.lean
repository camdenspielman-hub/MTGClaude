import MTG.Cards.ECL.Tokens

/-! # Secrets of Strixhaven: tokens, and shorthand that several cards share -/

namespace MTG.Cards.SOS
open Filter Ability

def spirit22 := tok "Spirit" [.red, .white] [.spirit] 2 2
def inkling11 := tok "Inkling" [.white, .black] [.inkling] 1 1 [.flying]
def elemental33 := tok "Elemental" [.blue, .red] [.elemental] 3 3 [.flying]
def fractal00 := tok "Fractal" [.green, .blue] [.fractal] 0 0
def pest11 := tok "Pest" [.black, .green] [.pest] 1 1 [] [attacks (.gainLife .you 1)]

/-- A Fractal token that gets this many +1/+1 counters. -/
def makeFractal (n : Amount) : Effect := make 1 fractal00 >> grow it n

/-- It's prepared from the start (723.3a). -/
def entersPrepared : Ability := static (.replacement (.entersDesignated "prepared"))
/-- This becomes prepared. -/
def prepareMe : Effect := .designate me "prepared"

/-- What infusion asks for: you gained life this turn. -/
def gained : Cond := .cmp (.thisTurn .lifeGained .you) .ge 1

/-- Opus: whenever you cast an instant or a sorcery. -/
def opus (e : Effect) (targets : List TargetSpec := []) : Ability :=
  whenever (.casts .you .instantOrSorcery) e targets
/-- For the spell that made an opus ability trigger, at least five mana was spent. -/
def fiveSpent : Cond := .cmp .eventAmount .ge 5

/-- Repartee: whenever you cast an instant or a sorcery with a creature among its targets (a permanent, 109.2). -/
def repartee (e : Effect) (targets : List TargetSpec := []) : Ability :=
  whenever (.casts .you (.instantOrSorcery &&& .targeting (.creature &&& .inZone .battlefield))) e targets

/-- One or more cards leave your graveyard, wherever they go. -/
def yardShrinks : Trigger := .oneOrMore (.goes .owned (some .graveyard) none)
/-- That has happened this turn. -/
def yardShrank : Cond := .cmp (.happened (.goes .owned (some .graveyard) none)) .ge 1

/-- When something dies: it had a counter of some kind. -/
def hadCounters : Cond := .cmp (.allCounters .event) .ge 1

/-- "Ward {2}" -/
def ward2 : Ability := .ward [.mana (mana! "{2}")]

/-- Mana for instants and sorceries only -/
def forSpells : ManaRider := { onlyCast := some .instantOrSorcery }

/-- Look at the top `n` cards of your library and take `m` of them, not fewer; the others are "it" for `rest`. -/
def lookTake (n m : Amount) (rest : Effect) : Effect :=
  .lookAt (.top .you n) >> .note 0 >> .chooseObjects .you .library (.is (.noted 0)) m m >> .toHand it >>
    .consider (.all .library (.is (.noted 0))) >> rest

/-- Exile cards from the top of your library that you may play until your next turn ends. -/
def exilePlayable (n : Amount := 1) : Effect := .exileTop .you n >> .mayPlay it playIt .endOfYourNextTurn

/-- Mill a card that you may play from the graveyard this turn. -/
def millPlayable : Effect := .mill .you 1 >> .mayPlay it { zone := .graveyard, lands := true } .endOfTurn

/-- Exile the target; it comes back as the next end step begins. -/
def blink : Effect :=
  .exile T >> .note 0 >> .delayed (.begins .endStep .each) (Body.of (.toBattlefield (.ref (.noted 0))))

/-- They discard as many cards as they like and draw as many, or some more. -/
def discardAnyThenDraw (w : Who) (more : Amount := 0) : Effect :=
  .chooseObjects w .hand (.ownedBy w) 0 anyNumber >> .note 0 >> .discard w anyNumber (.is (.noted 0)) >>
    .draw w (.thatMuch + more)

/-- An ability that works while its card is in your graveyard. -/
def fromGrave (cost : List Cost) (e : Effect) (sorcerySpeed : Bool := false) : Ability :=
  .activated { cost, body := Body.of e, zone := .graveyard, sorcerySpeed }

/-- A land for two colors that enters tapped unless there are two others. -/
def slowLand (a b : Color) : List Ability :=
  [entersTapped (~~~(youControl (.land &&& .other) 2)), tapForOneOf [a, b]]
/-- A tapped land for two colors that can surveil later on. -/
def campusLand (a b : Color) : List Ability :=
  [entersTapped, tapForOneOf [a, b], act [.mana [.generic 2, .colored a, .colored b], .tap] (surveil 1)]

end MTG.Cards.SOS
