import MTG.Eval

/-!
# Keyword abilities

Most keywords are shorthand: rule 702 says what longer text they stand for.  `Keyword.expand` writes
that text out in the card language.  The keywords that change the rules themselves (flying, trample,
deathtouch, …) have no expansion; the combat, damage and targeting code asks for them by name.
-/

namespace MTG

namespace Keyword

private def when (t : Trigger) (e : Effect) (cond : Cond := .always)
    (targets : List TargetSpec := []) (whenever : Cond := .always)
    (zones : List ZoneKind := [.battlefield]) : Ability :=
  .triggered { event := t, body := Body.of e targets, cond, whenever, zones }

private def act (cost : List Cost) (e : Effect) (targets : List TargetSpec := [])
    (zone : ZoneKind := .battlefield) (sorcerySpeed : Bool := false) : Ability :=
  .activated { cost, body := Body.of e targets, zone, sorcerySpeed }

private def self : Filter := .self
private def creature : Filter := .type .creature
private def yours : Filter := .controlledBy .you
private def targetCreatureYouControl : TargetSpec := { filter := some (creature &&& yours) }

private def token (name : String) (colors : List Color) (ts : List CreatureType) (p t : Int)
    (abilities : List Ability := []) : Face :=
  { name, colorIndicator := colors, abilities, power := some p, toughness := some t
    line := { types := [.creature], subtypes := ts.map .creature } }

private def casting (c : List Cost) (tag : String) (extra : Permission := {}) : Ability :=
  .static (.permission { extra with cost := .alternative c, tag, filter := .self })
    .always [extra.zone]

/-- "When this Equipment enters, create a … token, then attach this to it." -/
private def germ (t : Face) : Ability :=
  when (.enters self) (.create .you 1 t >> .attach .self .it)

/-- See `Keyword.expand`. -/
@[cr "702.6a" "702.6c" "702.6e" "702.44c" "702.65a" "702.21a" "702.23a" "702.24a" "702.24b" "702.25a" "702.29a" "702.29e"
     "702.30a" "702.32a" "702.33a" "702.33c" "702.34a" "702.35a" "702.37a" "702.38a" "702.39a"
     "702.40a" "702.41a" "702.42a" "702.43a" "702.44a" "702.45a" "702.46a" "702.48a" "702.49a"
     "702.49b" "702.49d" "702.53a" "702.54a" "702.56a" "702.58a" "702.59a" "702.60a" "702.62a"
     "702.63a" "702.63b" "702.64a" "702.67a" "702.68a" "702.69a" "702.70a" "702.71a" "702.72a"
     "702.72b" "702.72c" "702.74a" "702.75a" "702.76a" "702.77a" "702.78a" "702.79a" "702.81a"
     "702.83a" "702.84a" "702.86a" "702.87a" "702.91a" "702.92a" "702.93a" "702.95a" "702.95b"
     "702.97a" "702.98a" "702.100a" "702.101a" "702.103a" "702.103b" "702.105a" "702.107a"
     "702.108a" "702.109a" "702.110a" "702.112a" "702.114a" "702.115a" "702.116a" "702.117a"
     "702.119b" "702.121a" "702.122a" "702.123a" "702.125a" "702.128a" "702.129a" "702.130a"
     "702.133a" "702.134a" "702.135a" "702.136a" "702.137a" "702.138a" "702.140a" "702.141a"
     "702.143c" "702.144a" "702.146a" "702.149a" "702.151a" "702.151b" "702.152a" "702.153a"
     "702.154a" "702.156a" "702.157a" "702.161a" "702.162a" "702.163a" "702.166a" "702.170d"
     "702.171a" "702.173a" "702.175a" "702.176a" "702.180a" "702.181a" "702.182a" "702.184a"
     "702.110b" "702.122d" "702.122e" "702.134c" "702.149c" "702.184c" "702.189b" "702.196b"
     "702.185a" "702.187a" "702.187b" "702.187c" "702.188a" "702.189a" "702.190a" "702.191a"
     "702.194a" "702.196a"]
def text (k : Keyword) : List Ability :=
  let n : Amount := k.var.getD k.n
  match k.kind with
  -- 702.6
  -- "equip planeswalker" is equip with `n := 1`
  | .equip => if k.n == 1 then [act k.cost (.attachAnyway .self (.target 0))
        [{ filter := some (.type .planeswalker &&& yours &&& k.quality) }] (sorcerySpeed := true)]
      else [act k.cost (.attach .self (.target 0))
        [{ filter := some (creature &&& yours &&& k.quality) }] (sorcerySpeed := true)]
  | .auraSwap => [act k.cost .auraSwap]
  | .fortify => [act k.cost (.attach .self (.target 0))
      [{ filter := some (.type .land &&& yours) }] (sorcerySpeed := true)]
  | .reconfigure =>
    let equipping : Cond := .cmp (.count (.all .battlefield (creature &&& .is .attached))) .ge 1
    [act k.cost (.attach .self (.target 0)) [{ filter := some (creature &&& yours &&& ~~~self) }]
      (sorcerySpeed := true),
     .activated { cost := k.cost, body := Body.of (.unattach (.ref .self)), sorcerySpeed := true
                  cond := equipping },
     .static (.modifySelf [.removeTypes [.creature]]) equipping]
  -- 702.21: ward
  | .ward => [.triggered {
      event := .becomesTarget self .opponents,
      body := Body.of (.mayPay (.controller .eventSource) k.cost .skip
        (.counterSpell (.ref .eventSource))) }]
  | .bushido => [when (.either (.blocks self) (.becomesBlocked self))
      (Effect.pump (.ref .self) n n)]
  | .rampage => [when (.becomesBlocked self)
      (Effect.pump (.ref .self) (n * (.eventAmount - 1)) (n * (.eventAmount - 1)))]
  | .flanking => [when (.becomesBlockedBy self (~~~(.keyword .flanking)))
      (Effect.pump (.ref .eventSource) (-1) (-1))]
  -- 702.29
  | .cycling =>
    if k.quality == .any then [act (k.cost ++ [.discardSelf]) (.draw .you 1) (zone := .hand)]
    else [act (k.cost ++ [.discardSelf]) (.search .you k.quality 1 .hand) (zone := .hand)]
  -- 702.33
  -- multikicker (702.33c) is written as kicker with `n := 1`
  | .kicker => [.static (.optionalCost "kicked" k.cost (k.n == 1)) .always [.stack]]
  | .buyback => [.static (.optionalCost "buyback" k.cost false) .always [.stack]]
  | .entwine => [.static (.optionalCost "entwined" k.cost false) .always [.stack]]
  | .replicate => [.static (.optionalCost "replicated" k.cost true) .always [.stack],
      .triggered { event := .casts .you self, zones := [.stack], cond := .paid "replicated", body := Body.of (.copySpell .self (.timesPaid "replicated")) }]
  | .flashback => [casting k.cost "flashback" { zone := .graveyard, exileAfter := true }]
  | .escape => [casting k.cost "escaped" { zone := .graveyard }]
  | .retrace => [.static (.permission { zone := .graveyard, tag := "retrace", additional := [.discard 1 (.type .land)] }) .always [.graveyard]]
  | .jumpStart => [.static (.permission { zone := .graveyard, tag := "jump-start", additional := [.discard 1 .any], exileAfter := true }) .always [.graveyard]]
  | .disturb => [casting k.cost "disturb" { zone := .graveyard, back := true }]
  | .harmonize => [casting (k.cost ++ [.tapToReduce creature]) "harmonize"
      { zone := .graveyard, exileAfter := true }]
  | .beamMeUp => [casting (k.cost ++ [.returnToHand 1 (creature &&& yours &&& .ableTo .beamUp)]) "beamed up"
      { zone := .graveyard, exileAfter := true }]
  | .mayhem =>
    let thisTurn : Cond := .designated "discarded" &&& .isA .self .arrivedThisTurn
    if k.cost.isEmpty then
      [.static (.permission { zone := .graveyard, lands := true, tag := "mayhem", cond := thisTurn })
        .always [.graveyard]]
    else [casting k.cost "mayhem" { zone := .graveyard, cond := thisTurn }]
  | .overload | .cleave | .awaken => [casting k.cost "alternative text"]
  | .mutate => [casting k.cost "mutating",
      .static (.modifySelf [.addAbility (.spell (Body.of .skip [{
          filter := some (creature &&& ~~~(.subtype (.creature .human)) &&& .ownedBy .you) }]))])
        (.paid "mutating") [.stack]]
  | .surge => [casting k.cost "surged" { cond := .cmp (.thisTurn .spellsCast .you) .ge 1 }]
  | .prowl => [casting k.cost "prowl" { cond := .prowling }]
  | .freerunning => [casting k.cost "freerunning" { cond := .freerunning }]
  | .webSlinging => [casting (k.cost ++ [.returnToHand 1 (creature &&& .tapped &&& yours)])
      "web-slinging"]
  | .moreThanMeetsTheEye => [casting k.cost "converted" { back := true }]
  | .sneak => [casting (k.cost ++ [.returnToHand 1 (creature &&& yours &&& .unblocked)]) "sneak"
      { asFlash := true, cond := .step .declareBlockers &&& .yourTurn }]
  | .emerge => [casting (k.cost ++
      [.sacrificeToReduce (if k.quality == .any then creature else k.quality) false]) "emerged"]
  | .offering => [.static (.permission {
      additional := [.sacrificeToReduce k.quality true], asFlash := true, tag := "offering" })
      .always [.hand]]
  | .bestow => [casting k.cost "bestowed",
      .static (.modifySelf [.setTypes [.enchantment], .addSubtypes [.enchantment .aura],
          .addAbility (.keyword { kind := .enchant, quality := creature })])
        (.paid "bestowed") [.stack, .battlefield]]
  -- cards exiled from hand with a special action
  | .suspend => [
      .static (.setAside "suspended" k.cost .whenCastable [(.named "time", k.n)] none) .always [.hand],
      when (.begins .upkeep .you) (.removeCounters (.ref .self) (.named "time") 1)
        (.isA .self (.counter (.named "time"))) (zones := [.exile]),
      when (.lastCounterRemoved (.named "time") self)
        (.castFree (.ref .self) 1 { cost := .free, tag := "suspend" } >>
          .whenC (.isA .it creature)
            (.modify (.ref .it) [.addAbility (.keyword { kind := .haste })] .forever))
        (zones := [.exile])]
  | .foretell => [.static (.setAside "foretold" [.mana [.generic 2]] .yourTurn [] (some
      { zone := .exile, cost := .alternative k.cost, tag := "foretold"
        cond := ~~~(.isA .self .arrivedThisTurn) })) .always [.hand]]
  | .plot => [.static (.setAside "plotted" k.cost .sorcery [] (some
      { zone := .exile, cost := .free, tag := "plotted", sorcerySpeed := true
        cond := ~~~(.isA .self .arrivedThisTurn) })) .always [.hand]]
  | .spectacle => [casting k.cost "spectacle"
      { cond := .cmp (.thisTurn .lifeLost .opponents) .gt 0 }]
  | .evoke => [casting k.cost "evoked",
      when (.enters self) (.sacrificeThose (.ref .self)) (.paid "evoked")]
  -- what happens to dashed, blitzed and warped permanents later is in `endOfTurnFates`
  | .dash => [casting k.cost "dashed",
      .static (.modifySelf [.addAbility (.keyword { kind := .haste })]) (.paid "dashed")]
  | .blitz => [casting k.cost "blitzed",
      .static (.modifySelf [.addAbility (.keyword { kind := .haste }),
        .addAbility (when (.dies self) (.draw .you 1))]) (.paid "blitzed")]
  | .warp => [casting k.cost "warped"]
  | .morph | .disguise =>
    [casting [.mana [.generic 3]] (if k.kind == .disguise then "disguised" else "face-down")
      { faceDown := true }]
  -- 702.40
  | .storm => [.triggered { event := .casts .you self, zones := [.stack], body := Body.of (.copySpell .self (.thisTurn .spellsCast .each - 1)) }]
  | .gravestorm => [.triggered { event := .casts .you self, zones := [.stack], body := Body.of (.copySpell .self .permanentsDiedThisTurn) }]
  | .cascade => [.triggered { event := .casts .you self, zones := [.stack], body := Body.of (.exileUntilCheaper (.stat .manaValue .self) false false) }]
  | .ripple => [.triggered { event := .casts .you self, zones := [.stack], body := Body.of (Effect.may
      (.reveal (.top .you n) >> .note 0 >>
        .castFree (.only (.ref (.noted 0)) (.sameNameAs .self)) n >>
        .toLibrary (.all .library (.is (.noted 0))) .bottom)) }]
  | .demonstrate => [.triggered { event := .casts .you self, zones := [.stack], body := Body.of (Effect.may
      (.copySpell .self 1) (.choosePlayer .opponents (.as .current (.copySpell .self 1)))) }]
  | .escalate => [.static (.perExtraMode k.cost) .always [.stack]]
  | .casualty => [.static (.optionalCost "casualty"
        [.sacrifice 1 (creature &&& .stat .power .ge n)] false) .always [.stack],
      .triggered { event := .casts .you self, zones := [.stack], cond := .paid "casualty", body := Body.of (.copySpell .self 1) }]
  | .conspire => [.static (.optionalCost "conspired"
        [.tapOthers 2 (creature &&& .sharesColorWith .self)] false) .always [.stack],
      .triggered { event := .casts .you self, zones := [.stack], cond := .paid "conspired", body := Body.of (.copySpell .self 1) }]
  | .bargain => [.static (.optionalCost "bargained"
        [.sacrifice 1 (.type .artifact ||| .type .enchantment ||| .token)] false) .always [.stack]]
  | .teamwork => [.static (.optionalCost "teamwork" [.tapPower k.n creature] false) .always [.stack]]
  | .affinity => [.static (.selfCost (.less (.count (.all .battlefield (k.quality &&& yours)))))
      .always [.stack]]
  | .undaunted => [.static (.selfCost (.less (.countPlayers .opponents))) .always [.stack]]
  -- 702.43
  | .modular => [.static (.replacement (.entersWithCounters self .p1p1 n)),
      when (.dies self) (Effect.may (.putCounters (.ref (.target 0)) .p1p1
          (.counters .p1p1 .event)))
        (targets := [{ filter := some (.type .artifact &&& creature) }])]
  | .sunburst => [.static (.replacement (.entersWithCounters self
      .p1p1 .colorsSpent)) (.isA .self creature),
      .static (.replacement (.entersWithCounters self (.named "charge") .colorsSpent))
        (~~~(.isA .self creature))]
  | .bloodthirst => [.static (.replacement (.entersWithCounters self .p1p1 n))
      (.cmp (.thisTurn .damageTaken .opponents) .gt 0)]
  | .ravenous => [.static (.replacement (.entersWithCounters self .p1p1 .x)),
      when (.enters self) (.draw .you 1) (.cmp .x .ge 5)]
  | .riot => [.static (.replacement (.mayEnterWithCounters .p1p1 1
      [.addAbility (.keyword { kind := .haste })]))]
  | .unleash => [.static (.replacement (.mayEnterWithCounters .p1p1 1 [])),
      .static (.modifySelf [.quality .cantBlock]) (.isA .self (.counter .p1p1))]
  | .devour => [.static (.replacement
      (.devour (if k.quality == .any then creature else k.quality) k.n))]
  | .amplify => [.static (.replacement (.amplify k.n))]
  | .tribute => [.static (.replacement (.tribute k.n))]
  | .absorb => [.static (.replacement (.damage .any (some self) none none (.reduce k.n)))]
  -- 702.63, 702.32
  | .vanishing => (if k.n == 0 then [] else
        [.static (.replacement (.entersWithCounters self (.named "time") n))]) ++
      [when (.begins .upkeep .you) (.removeCounters (.ref .self) (.named "time") 1)
          (.isA .self (.counter (.named "time"))),
       when (.lastCounterRemoved (.named "time") self) (.sacrificeThose (.ref .self))]
  | .fading => [.static (.replacement (.entersWithCounters self (.named "fade") n)),
      when (.begins .upkeep .you)
        (.ite (.isA .self (.counter (.named "fade")))
          (.removeCounters (.ref .self) (.named "fade") 1) (.sacrificeThose (.ref .self)))]
  | .impending => [casting k.cost "impending",
      .static (.replacement (.entersWithCounters self (.named "time") n)) (.paid "impending"),
      .static (.modifySelf [.removeTypes [.creature]])
        (.paid "impending" &&& .isA .self (.counter (.named "time"))),
      when (.begins .endStep .you) (.removeCounters (.ref .self) (.named "time") 1)
        (.paid "impending" &&& .isA .self (.counter (.named "time")))]
  | .echo => [when (.begins .upkeep .you)
      (.mayPay .you k.cost .skip (.sacrificeThose (.ref .self)))
      (whenever := ~~~(.designated "held since upkeep"))]
  -- 702.79, 702.93
  | .persist => [when (.dies self) (.toBattlefield (.ref .eventCard) (counters := [(.m1m1, 1)]))
      (~~~(.isA .event (.counter .m1m1)))]
  | .undying => [when (.dies self) (.toBattlefield (.ref .eventCard) (counters := [(.p1p1, 1)]))
      (~~~(.isA .event (.counter .p1p1)))]
  | .afterlife => [when (.dies self) (.create .you n
      (token "Spirit" [.white, .black] [.spirit] 1 1 [.keyword { kind := .flying }]))]
  | .fabricate =>
    let servo : Face := { token "Servo" [] [.servo] 1 1 with
      line := { types := [.artifact, .creature], subtypes := [.creature .servo] } }
    [when (.enters self) (.choose .you "put counters on it" (.putCounters (.ref .self) .p1p1 n)
      "create Servos" (.create .you n servo))]
  -- 702.82 … combat triggers
  | .exalted => [when (.attacksAlone (creature &&& yours)) (Effect.pump (.ref .event) 1 1)]
  | .provoke => [when (.attacks self)
      (Effect.may (.mustBlock (.ref (.target 0)) .self >> .untap (.ref (.target 0))))
      (targets := [{ filter := some (creature &&& .controlledBy .defending) }])]
  | .frenzy => [when (.attacksUnblocked self) (Effect.pump (.ref .self) n 0)]
  | .dethrone => [when (.attacks self) (.putCounters (.ref .self) .p1p1 1)
      (whenever := .attackingPlayer &&& .cmp (.life .event) .eq .mostLife)]
  | .myriad => [when (.attacks self)
      (.eachPlayer .otherOpponents
          (Effect.may (.createCopy .you 1 .self [] (tapped := true) (attacking := true))) >>
        .delayed (.begins .endCombat .each) (Body.of (.exile (.ref .it))))]
  | .enlist => [.static (.mayAsAttacks "enlist"
      [.tapOthers 1 (creature &&& ~~~.attacking &&& ~~~.sick)]
      (Body.of (Effect.pump (.ref .self) (.stat .power .paid) 0)))]
  | .battleCry => [when (.attacks self) (.modify (.all .battlefield (.attacking &&& ~~~self))
      [.modPT 1 0])]
  | .annihilator => [when (.attacks self) (.sacrifice .event n)]
  | .afflict => [when (.becomesBlocked self) (.loseLife .defending n)]
  | .melee => [when (.attacks self) (Effect.pump (.ref .self) .eventAmount .eventAmount)]
  | .mentor => [when (.attacks self) (.putCounters (.ref (.target 0)) .p1p1 1 >>
        .deed .mentor .self (some (.target 0)))
      (targets := [{ filter := some (creature &&& .attacking &&&
                                       .stat .power .lt (.stat .power .self)) }])]
  | .training => [when (.attacks self) (.putCounters (.ref .self) .p1p1 1 >>
        .whenC (.isA .it .any) (.deed .train .self none))
      (whenever := .cmp (.count (.all .battlefield
        (.attacking &&& ~~~self &&& .stat .power .gt (.stat .power .self)))) .ge 1)]
  | .mobilize => [when (.attacks self)
      (.create .you n (token "Warrior" [.red] [.warrior] 1 1) true true >>
        .delayed (.begins .endStep .each) (Body.of (.sacrificeThose (.ref .it))))]
  | .firebending => [when (.attacks self)
      (.addMana (.many n (.color .red)) { untilEndOfCombat := true } >> .deed .firebend .self none)]
  | .decayed => [.static (.modifySelf [.quality .cantBlock]),
      when (.attacks self) (.delayed (.begins .endCombat .each)
        (Body.of (.sacrificeThose (.ref .self))))]
  | .ingest => [when (.dealsDamage self none (some .each) (some true)) (.exileTop .event 1)]
  | .poisonous => [when (.dealsDamage self none (some .each) (some true))
      (.playerCounters .event .poison n)]
  | .renown => [when (.dealsDamage self none (some .each) (some true))
      (.putCounters (.ref .self) .p1p1 n >> .designate (.ref .self) "renowned")
      (~~~(.designated "renowned"))]
  -- 702.108 …
  | .prowess => [when (.casts .you (~~~creature)) (Effect.pump (.ref .self) 1 1)]
  | .extort => [when (.casts .you .any) (.mayPay .you [.mana [.hybrid .white .black]]
      (.loseLife .opponents 1 >> .gainLife .you .thatMuch) .skip)]
  | .evolve => [when (.enters (creature &&& yours &&& ~~~self &&&
        (.stat .power .gt (.stat .power .self) ||| .stat .toughness .gt (.stat .toughness .self))))
      (.putCounters (.ref .self) .p1p1 1)
      (.isA .event (.stat .power .gt (.stat .power .self) |||
        .stat .toughness .gt (.stat .toughness .self)))]
  | .increment => [when (.casts .you .any) (.putCounters (.ref .self) .p1p1 1)
      (.isA .self creature &&& .cmp .eventAmount .gt (.least .power (.ref .self)) |||
        .cmp .eventAmount .gt (.least .toughness (.ref .self)))]
  | .exploit => [when (.enters self) (.mayDo .you (.sacrifice .you 1 creature)
      (.deed .exploit .self (some .it)) .skip)]
  | .graft => [.static (.replacement (.entersWithCounters self .p1p1 n)),
      when (.enters (creature &&& ~~~self))
        (Effect.may (.removeCounters (.ref .self) .p1p1 1 >> .putCounters (.ref .event) .p1p1 .thatMuch))
        (.isA .self (.counter .p1p1))]
  | .soulbond =>
    let other : Filter := creature &&& yours &&& ~~~self &&& ~~~.paired
    [when (.enters self) (.chooseObjects .you .battlefield other 0 1 >> .pair .self .it)
        (cond := ~~~(.isA .self .paired) &&& .cmp (.count (.all .battlefield other)) .ge 1),
      when (.enters (creature &&& yours &&& ~~~self)) (Effect.may (.pair .self .event))
        (cond := ~~~(.isA .self .paired) &&& .isA .event (~~~.paired))]
  | .recover => [when (.dies (creature &&& .ownedBy .you))
      (.mayPay .you k.cost (.toHand (.ref .self)) (.exile (.ref .self))) (zones := [.graveyard])]
  | .hideaway => [when (.enters self)
      (.lookAt (.top .you n) >> .note 0 >>
        .chooseObjects .you .library (.is (.noted 0)) 1 1 >> .exileFaceDown (.ref .it) (some .you) >>
        .toLibrary (.all .library (.is (.noted 0))) .bottomRandom)]
  | .champion => [
      when (.enters self) (.chooseObjects .you .battlefield (yours &&& ~~~self &&& k.quality) 0 1 >>
        .ite (.isA .it .any) (.exile (.ref .it)) (.sacrificeThose (.ref .self))),
      when (.leaves self) (.toBattlefield (.ref .linked))]
  | .soulshift => [when (.dies self) (Effect.may (.toHand (.ref (.target 0))))
      (targets := [{ zone := .graveyard,
                     filter := some (.subtype (.creature .spirit) &&& .ownedBy .you &&&
                       .stat .manaValue .le n) }])]
  | .cumulativeUpkeep => [when (.begins .upkeep .you)
      (.putCounters (.ref .self) (.named "age") 1 >>
        .mayPay .you (k.cost.map (.repeated (.counters (.named "age") .self))) .skip
          (.sacrificeThose (.ref .self)))
      (.cmp (.count (.all .battlefield self)) .ge 1)]
  -- activated abilities
  | .crew => [act [.tapPower k.n (creature &&& .ableTo .crew)]
      (.modify (.ref .self) [.addTypes [.artifact, .creature]] >> .deed .becomeCrewed .self none)]
  | .saddle => [act [.tapPower k.n (creature &&& ~~~self)] (.designate (.ref .self) "saddled")
      (sorcerySpeed := true)]
  | .station => [act [.tapOthers 1 creature]
      (.putCounters (.ref .self) (.named "charge") (.stationPower .paid)) (sorcerySpeed := true)]
  | .levelUp => [act k.cost (.putCounters (.ref .self) (.named "level") 1) (sorcerySpeed := true)]
  | .outlast => [act (k.cost ++ [.tap]) (.putCounters (.ref .self) .p1p1 1) (sorcerySpeed := true)]
  | .reinforce => [act (k.cost ++ [.discardSelf]) (.putCounters (.ref (.target 0)) .p1p1 n)
      [{ filter := some creature }] (zone := .hand)]
  | .transmute => [act (k.cost ++ [.discardSelf])
      (.search .you (.stat .manaValue .eq (.stat .manaValue .self)) 1 .hand)
      (zone := .hand) (sorcerySpeed := true)]
  | .transfigure => [act (k.cost ++ [.sacrificeSelf])
      (.search .you (creature &&& .stat .manaValue .eq (.stat .manaValue .self)) 1 .battlefield)
      (sorcerySpeed := true)]
  -- commander ninjutsu is written as ninjutsu with `n := 1`
  | .ninjutsu =>
    let from_ (z : ZoneKind) : Ability := act
      (k.cost ++ [.revealSelf, .returnToHand 1 (creature &&& yours &&& .unblocked)])
      (.putOnto (.ref .self) { underYou := true, tapped := true, attacking := true }) (zone := z)
    from_ .hand :: if k.n == 1 then [from_ .command] else []
  -- `n` materials matching the quality
  | .craft => [act (k.cost ++ [.exileSelf, .exileMaterials (max k.n 1) k.quality])
      (.putOnto (.ref .selfCard) { back := true }) (sorcerySpeed := true)]
  | .encore => [act (k.cost ++ [.exileSelf])
      (.eachPlayer .opponents (.createCopy .you 1 .self >> .mustAttack (.ref .it) .current >>
          .modify (.ref .it) [.addAbility (.keyword { kind := .haste })] .forever) >>
        .delayed (.begins .endStep .each) (Body.of (.sacrificeThose (.ref .it))))
      (zone := .graveyard) (sorcerySpeed := true)]
  | .scavenge => [act (k.cost ++ [.exileSelf])
      (.putCounters (.ref (.target 0)) .p1p1 (.stat .power .self))
      [{ filter := some creature }] (zone := .graveyard) (sorcerySpeed := true)]
  | .unearth => [act k.cost
      (.toBattlefield (.ref .self) >>
        .modify (.ref .it) [.addAbility (.keyword { kind := .haste })] .forever >>
        .shield (.ref .it) (.goesElsewhere self (some .battlefield) .graveyard .exile .top) .forever >>
        .shield (.ref .it) (.goesElsewhere self (some .battlefield) .hand .exile .top) .forever >>
        .shield (.ref .it) (.goesElsewhere self (some .battlefield) .library .exile .top) .forever >>
        .delayed (.begins .endStep .each) (Body.of (.exile (.ref .it))))
      (zone := .graveyard) (sorcerySpeed := true)]
  | .embalm => [act (k.cost ++ [.exileSelf]) (.createCopy .you 1 .self
        [.setColors [.white], .addSubtypes [.creature .zombie], .noManaCost])
      (zone := .graveyard) (sorcerySpeed := true)]
  | .eternalize => [act (k.cost ++ [.exileSelf]) (.createCopy .you 1 .self
        [.setColors [.black], .addSubtypes [.creature .zombie], .noManaCost, .setPT (some 4) (some 4)])
      (zone := .graveyard) (sorcerySpeed := true)]
  -- tokens on entering
  | .livingWeapon => [germ (token "Phyrexian Germ" [.black] [.phyrexian, .germ] 0 0)]
  | .forMirrodin => [germ (token "Rebel" [.red] [.rebel] 2 2)]
  | .jobSelect => [germ (token "Hero" [] [.hero] 1 1)]
  | .squad => [.static (.optionalCost "squad" k.cost true) .always [.stack],
      when (.enters self) (.createCopy .you (.timesPaid "squad") .self) (.paid "squad")]
  | .offspring => [.static (.optionalCost "offspring" k.cost false) .always [.stack],
      when (.enters self) (.createCopy .you 1 .self [.setPT (some 1) (some 1)]) (.paid "offspring")]
  -- statements about the object itself
  | .changeling => [.static (.defines [.allCreatureTypes]) .always
      [.battlefield, .stack, .hand, .graveyard, .exile, .library, .command]]
  | .devoid => [.static (.defines [.setColors []]) .always
      [.battlefield, .stack, .hand, .graveyard, .exile, .library, .command]]
  | .livingMetal => [.static (.modifySelf [.addTypes [.artifact, .creature]]) .yourTurn]
  | .umbraArmor => [.static (.replacement .umbra)]
  | .dredge => [.static (.replacement (.dredge k.n)) .always [.graveyard]]
  | .ascend => []
  | _ => []

/-- The text a keyword stands for, or `[]` if it is handled directly by the rules. -/
def expand (k : Keyword) : List Ability :=
  if k.perTurn.isNone then k.text else k.text.map fun
    | .activated a => .activated { a with perTurn := k.perTurn }
    | a => a

end Keyword

end MTG
