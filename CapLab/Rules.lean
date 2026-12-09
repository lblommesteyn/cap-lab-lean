/-
  Cap Lab: the NBA's 2026-27 trade rules in Lean 4.

  Money is in whole dollars. Dates are `yyyymmdd` numbers (2026-12-08 = 20261208).
  Each definition mirrors one rule of the 2023 CBA as it applies to trades; the
  comments name the rule. Data (payrolls, contracts, restrictions) lives in
  `CapLab/Data.lean`, generated from the Cap Lab website's snapshot.
-/
namespace CapLab

inductive Team
  | ATL | BOS | BKN | CHA | CHI | CLE | DAL | DEN | DET | GSW
  | HOU | IND | LAC | LAL | MEM | MIA | MIL | MIN | NOP | NYK
  | OKC | ORL | PHI | PHX | POR | SAC | SAS | TOR | UTA | WAS
  deriving DecidableEq, Repr, Inhabited

/-- The season's league-wide lines. -/
structure Season where
  cap    : Nat
  tax    : Nat
  apron1 : Nat
  apron2 : Nat
  /-- A team may end a trade this far over the cap and still use cap room (no matching). -/
  roomCushion : Nat := 250000
  /-- Buffer in the middle matching formula: $7.5M in 2023-24, grown with the cap. -/
  tpeBuffer : Nat := 9096000
  /-- Trades are not allowed after the deadline until the end of the Finals. -/
  deadline : Nat := 20270211
  reopen   : Nat := 20270625
  deriving Repr

/-- 2026-27: salary cap, luxury tax, first and second apron. -/
def season2026 : Season :=
  { cap := 164961000, tax := 200428000, apron1 := 209015000, apron2 := 221686000 }

/-- Salary matching for a team that ends a trade below the first apron (CBA Art. VII §8(e)):
    the greater of (a) the lesser of 200% of outgoing + $250K and outgoing + the buffer
    ($7.5M indexed to the cap, $9,096,000 in 2026-27), and (b) 125% of outgoing + $250K. -/
def tiered (out : Nat) (buffer : Nat := 9096000) : Nat :=
  max (min (2 * out + 250000) (out + buffer)) (out * 5 / 4 + 250000)

/-- A player under contract. -/
structure Player where
  name       : String
  team       : Team
  salary     : Nat
  /-- Not tradable before this date; 0 = no restriction (newly signed, re-signed or extended players). -/
  tradableOn : Nat := 0
  /-- May not be combined with other salaries before this date (recently acquired players). -/
  aloneUntil : Nat := 0
  /-- On a minimum contract of two years or fewer: can be acquired with the minimum-salary
      exception, without salary matching. -/
  minContract : Bool := false
  deriving Repr

/-- Can every incoming salary be covered by ONE outgoing allowance (each allowance may cover
    several players), without combining two allowances for one player? Combining is what the
    CBA calls aggregation. Exhaustive search. -/
def assignAll : List Nat → List Nat → Bool
  | [], _ => true
  | x :: xs, caps =>
    (List.range caps.length).any fun j =>
      decide (x ≤ caps.getD j 0) && assignAll xs (caps.set j (caps.getD j 0 - x))

/-- One player going to one team. A trade is a list of these. -/
structure Move where
  player : Player
  dest   : Team
  deriving Repr

abbrev Trade := List Move

/-- Every team's cap salary (contracts plus dead money) and hard cap, if it has one. -/
structure Books where
  payroll : Team → Nat
  hardCap : Team → Option Nat

/-- One team's side of a trade, reduced to the numbers the cap rules read. -/
structure Side where
  before  : Nat          -- cap salary before the trade
  out     : Nat          -- salary sent out
  inn     : Nat          -- salary taken in
  innM    : Nat          -- salary taken in that must be matched (minimum contracts excluded)
  nOut    : Nat          -- players sent out
  outs    : List Nat     -- each outgoing salary
  insM    : List Nat     -- each incoming salary that must be matched
  hardCap : Option Nat
  deriving Repr

namespace Side

def after (s : Side) : Nat := s.before - s.out + s.inn

/-- At or over the first apron, before or after the trade. -/
def overApron1 (S : Season) (s : Side) : Bool := S.apron1 < s.before || S.apron1 < s.after

/-- Above the second apron after the trade. The aggregation ban looks only at post-trade
    salary: a team above the second apron may still combine salaries in a trade that takes
    it below the apron (and is then hard-capped there). -/
def overApron2 (S : Season) (s : Side) : Bool := S.apron2 < s.after

/-- Ends the trade at most $250K over the cap: it fits in cap room, no matching needed. -/
def absorbs (S : Season) (s : Side) : Bool := s.after ≤ S.cap + S.roomCushion

/-- Most salary this team may take back: 100% of what it sends once it is at the
    first apron (CBA Art. VII §8(e)(2)), the tiered amount otherwise. -/
def allowance (S : Season) (s : Side) : Nat :=
  if s.overApron1 S then s.out else tiered s.out S.tpeBuffer

/-- Salary matching (minimum contracts come in under their own exception). -/
def matchOK (S : Season) (s : Side) : Bool := s.absorbs S || s.innM ≤ s.allowance S

/-- Each incoming player is covered by a single outgoing salary's own allowance. -/
def fitsAlone (S : Season) (s : Side) : Bool :=
  assignAll s.insM (s.outs.map fun o => if s.overApron1 S then o else tiered o S.tpeBuffer)

/-- A team that ends a trade above the second apron may not aggregate (combine) salaries:
    sending several players is fine as long as no incoming player needs two of them. -/
def aggOK (S : Season) (s : Side) : Bool := !(s.overApron2 S) || s.nOut ≤ 1 || s.fitsAlone S

/-- A hard-capped team may not end above its hard cap. -/
def hardCapOK (s : Side) : Bool :=
  match s.hardCap with
  | none => true
  | some line => s.after ≤ line

/-- The cap rules for one side. -/
def legal (S : Season) (s : Side) : Bool := s.matchOK S && s.aggOK S && s.hardCapOK

end Side

/-- Players a team sends in a trade. -/
def sends (t : Trade) (team : Team) : List Player :=
  (t.filter (fun m => m.player.team == team)).map (·.player)

/-- Total salary a team takes in. -/
def takesIn (t : Trade) (team : Team) : Nat :=
  ((t.filter (fun m => m.dest == team)).map (·.player.salary)).sum

/-- Every team in the trade. -/
def teams (t : Trade) : List Team :=
  (t.map (·.player.team) ++ t.map (·.dest)).eraseDups

def side (B : Books) (t : Trade) (team : Team) : Side :=
  { before := B.payroll team
    out := ((sends t team).map (·.salary)).sum
    inn := takesIn t team
    innM := ((t.filter (fun m => m.dest == team && !m.player.minContract)).map (·.player.salary)).sum
    nOut := (sends t team).length
    outs := (sends t team).map (·.salary)
    insM := (t.filter (fun m => m.dest == team && !m.player.minContract)).map (·.player.salary)
    hardCap := B.hardCap team }

/-- Trade eligibility on `today`: the player can be traded at all, and if he may not yet be
    aggregated, either he goes alone or nothing is combined in the trade (`fits`). -/
def eligible (today : Nat) (p : Player) (nOut : Nat) (fits : Bool := false) : Bool :=
  p.tradableOn ≤ today && (p.aloneUntil ≤ today || nOut ≤ 1 || fits)

/-- Why a trade fails. -/
inductive Problem
  | salaryMatching (team : Team)
  | aggregation (team : Team)
  | hardCap (team : Team)
  | notTradableYet (player : String) (from_ : Nat)
  | mustGoAlone (player : String) (until_ : Nat)
  | sentToOwnTeam (player : String)
  | pastDeadline
  | duplicatePlayer
  deriving Repr, DecidableEq

/-- Every rule a trade breaks on `today` (empty = legal). -/
def problems (S : Season) (B : Books) (today : Nat) (t : Trade) : List Problem :=
  let cap := (teams t).flatMap fun tm =>
    let s := side B t tm
    (if s.matchOK S then [] else [.salaryMatching tm]) ++
    (if s.aggOK S then [] else [.aggregation tm]) ++
    (if s.hardCapOK then [] else [.hardCap tm])
  let dates := (teams t).flatMap fun tm =>
    let ps := sends t tm
    ps.flatMap fun p =>
      (if p.tradableOn ≤ today then [] else [.notTradableYet p.name p.tradableOn]) ++
      (if p.aloneUntil ≤ today || ps.length ≤ 1 || (side B t tm).fitsAlone S then [] else [.mustGoAlone p.name p.aloneUntil])
  let self := t.filterMap fun m => if m.dest == m.player.team then some (.sentToOwnTeam m.player.name) else none
  let window := if S.deadline < today && today < S.reopen then [Problem.pastDeadline] else []
  let dup := if (t.map (·.player.name)).Nodup then [] else [Problem.duplicatePlayer]
  cap ++ dates ++ self ++ window ++ dup

/-- A trade is legal on `today` when it breaks no rule. -/
def legal (S : Season) (B : Books) (today : Nat) (t : Trade) : Bool :=
  (teams t).all (fun tm =>
      (side B t tm).legal S && (sends t tm).all (fun p => eligible today p (sends t tm).length ((side B t tm).fitsAlone S)))
    && t.all (fun m => m.dest != m.player.team)
    && !(S.deadline < today && today < S.reopen)
    && decide (t.map (·.player.name)).Nodup

end CapLab
