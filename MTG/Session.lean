import MTG.Agent

/-!
# Games within games (730)

A `Session` is a game together with the games that wait for it to end.  Without subgames it behaves exactly
like the game itself (`Session.tick_plain` in `MTG.Theorems`).
-/

namespace MTG

structure Session where
  game : Game
  /-- the games that this one is played in, the innermost one first (730.6) -/
  suspended : List Game := []
  deriving Inhabited

/-- The subgame that starts from a position: every library becomes a deck, and commanders in the command
zone come along.  Everything else that belongs to the players is outside the subgame. -/
@[cr "730.1" "730.1a" "730.1b" "730.2" "730.2c" "730.3" "730.4" "730.4b"]
def Game.subgame (g : Game) : Game :=
  let life : Int := if g.format.commander then 40 else g.format.startingLife
  let empty : Game := {
    format := g.format, oracle := g.oracle
    players := g.players.map fun p => { life, startingLife := life, lost := p.lost } }
  let add (zone : ZoneKind) (s : Game) (o : ObjId) : Game :=
    let ob := g.obj o
    let (s, id) := s.newObj fun id =>
      { id, owner := ob.owner, controller := ob.owner, zone, card := ob.card, isCommander := ob.isCommander
        origin := some o, timestamp := s.clock }
    if zone == .outside then s.modifyPlayer ob.owner fun q => { q with outside := q.outside ++ [id] } else s
  let decks := (g.players.toList.flatMap (·.library)).reverse
  let leaders := g.command.filter fun o => (g.obj o).isCommander
  let rest := (g.cardsInPlay.filter fun o => !decks.contains o && !leaders.contains o)
    ++ g.players.toList.flatMap (·.outside)
  rest.foldl (add .outside) (leaders.foldl (add .command) (decks.foldl (add .library) empty))

/-- The main game goes on.  The cards that were in the subgame are shuffled into their owners' libraries;
those that had been brought into it from another zone of the main game leave that zone now.  Then the spell or
ability that created the subgame finishes, and abilities that have triggered wait for the next player to
receive priority. -/
@[cr "730.4a" "730.5" "730.5c" "728.6"]
def resumeAfter (sub : Game) : M Unit := do
  let g ← get
  let some (.subgame c eff) := g.request | return
  let played := g.livingPlayers
  let losers := played.filter fun p => sub.outcome != some (.winner p)
  let origins (os : List ObjId) : List ObjId := os.filterMap fun o => (sub.obj o).origin
  let leaders := sub.command.filter fun o => (sub.obj o).isCommander
  let library := g.players.toList.flatMap (·.library)
  -- a player who left the subgame took their cards along; they come back as well
  let left := library.filter fun o => (sub.player (g.obj o).owner).lost
  let back := (origins (sub.cardsInPlay.filter fun o => !sub.command.contains o) ++ left).eraseDups
  let leading := origins leaders
  -- cards that ceased to exist with the subgame's command zone aren't anywhere any more
  let clear (p : Player) : Player :=
    { p with library := p.library.filter fun o => back.contains o || leading.contains o }
  set { g with request := none, players := g.players.map clear }
  let _ ← moveAll ((leading.filter fun o => (g.obj o).zone != .command).map fun o => { obj := o, dest := .command })
  let _ ← moveAll ((back.filter (!library.contains ·)).map fun o => { obj := o, dest := .library })
  for p in played do shuffleLibrary p
  let _ ← exec { c with losers } eff

/-- One small step.  A subgame begins when the spell or ability that created it has resolved, and the game
that contains it goes on when it's over. -/
@[cr "730.1a" "730.6"]
def Session.tick (s : Session) : Prog Game (Except Stop Session) :=
  match s.game.outcome, s.suspended, s.game.request with
  | some _, main :: rest, _ =>
    Prog.bind (resumeAfter s.game main).run fun
      | .ok (_, g) => .pure (.ok { game := g, suspended := rest })
      | .error e => .pure (.error e)
  | none, _, some (.subgame ..) => .pure (.ok { game := s.game.subgame, suspended := s.game :: s.suspended })
  | _, _, _ => Prog.bind s.game.tick fun
      | .ok g => .pure (.ok { s with game := g })
      | .error e => .pure (.error e)

/-- Play up to `fuel` small steps against an agent. -/
def Session.play {τ : Type} (agent : Prog.Agent Game τ) : Nat → Session → τ → Except Stop Session × τ
  | 0, s, t => (.ok s, t)
  | fuel + 1, s, t =>
    if s.game.stage == .over && s.suspended.isEmpty then (.ok s, t) else
    match s.tick.run agent t with
    | (.ok s', t') => play agent fuel s' t'
    | (.error e, t') => (.error e, t')

end MTG
