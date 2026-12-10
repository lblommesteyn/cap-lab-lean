/-
  Cap Lab: the NBA's 2026-27 trade rules in Lean 4.

  Money is in whole dollars. Dates are `yyyymmdd` numbers (2026-12-08 = 20261208).
  Each definition mirrors one rule of the 2023 CBA as it applies to trades; the
  comments name the rule (Article VII unless stated). Data (payrolls, contracts,
  restrictions) lives in `CapLab/Data.lean`, generated from the Cap Lab website's snapshot.
-/
namespace CapLab

inductive Team
  | ATL | BOS | BKN | CHA | CHI | CLE | DAL | DEN | DET | GSW
  | HOU | IND | LAC | LAL | MEM | MIA | MIL | MIN | NOP | NYK
  | OKC | ORL | PHI | PHX | POR | SAC | SAS | TOR | UTA | WAS
  deriving DecidableEq, Repr, Inhabited

/-- The buffer in the expanded traded player exception, 6(j)(1)(iv)(B): $7.5M times this
    season's cap over the 2023-24 cap ($136,021,000). The CBA gives no rounding rule; the
    league's published figures are this amount rounded to the nearest $1,000
    (see `buffer_2025_26` in Theorems.lean). -/
def indexedBuffer (cap : Nat) : Nat :=
  (7500000 * cap + 136021000 * 500) / (136021000 * 1000) * 1000

/-- The season's league-wide lines and dates. -/
structure Season where
  cap    : Nat
  tax    : Nat
  apron1 : Nat
  apron2 : Nat
  /-- A team may end a trade this far over the cap and still use cap room (6(j)(1)(v)). -/
  roomCushion : Nat := 250000
  /-- The trade deadline. -/
  deadline : Nat := 20270211
  /-- This league year: from July 1, 2026 to the next one, when this season's contracts end.
      Dates outside it need next season's books and are rejected. -/
  seasonStart : Nat := 20260701
  newYear : Nat := 20270701
  /-- From this date to the deadline, the minimum-contract aggregation limit is off (6(j)(4)(ii)). -/
  minAggOpen : Nat := 20261215
  deriving Repr

def Season.tpeBuffer (S : Season) : Nat := indexedBuffer S.cap

/-- 2026-27: salary cap, luxury tax, first and second apron. -/
def season2026 : Season :=
  { cap := 164961000, tax := 200428000, apron1 := 209015000, apron2 := 221686000 }

/-- Salary matching for a team that ends a trade below the first apron, 6(j)(1)(iv): the
    greater of (a) the lesser of 200% of outgoing + $250K and outgoing + the buffer, and
    (b) 125% of outgoing + $250K. -/
def tiered (out : Nat) (buffer : Nat := 9096000) : Nat :=
  max (min (2 * out + 250000) (out + buffer)) (out * 5 / 4 + 250000)

/-- A player under contract. `id` comes first so comparing two records checks it first. -/
structure Player where
  id         : Nat
  name       : String
  team       : Team
  salary     : Nat
  /-- Not tradable before this date; 0 = no restriction (newly signed, re-signed or extended players). -/
  tradableOn : Nat := 0
  /-- His salary may not be aggregated before this date (acquired by trade in the last two months, 6(j)(4)(i)). -/
  aloneUntil : Nat := 0
  /-- Paid the minimum salary this season, any length: a "Minimum Traded Player" (6(j)(4)(ii)). -/
  minSalary : Bool := false
  /-- A minimum contract of two years or fewer: can be acquired with the minimum-salary
      exception, without salary matching. -/
  minContract : Bool := false
  /-- This is the last season of his contract (8(c)). -/
  expiring : Bool := false
  /-- Unlikely incentives this season: they count toward Apron Team Salary (2(e)(1)), not Team
      Salary, and move with him in a trade. -/
  unlikely : Nat := 0
  /-- What the RECEIVING team counts for matching and cap room, when it differs from his salary:
      a rookie scale extension that hasn't started (the "poison pill") counts as the average of
      this season and the extension years. 0 = his salary. -/
  tradeSalary : Nat := 0
  deriving DecidableEq, Repr

/-- His salary as the team receiving him counts it for matching and cap room. -/
def Player.inSalary (p : Player) : Nat := if p.tradeSalary = 0 then p.salary else p.tradeSalary

/-- One player going to one team. A trade is a list of these. -/
structure Move where
  player : Player
  dest   : Team
  deriving Repr

abbrev Trade := List Move

/-- The league's books: the official player records, each team's Team Salary (contracts
    plus dead money, used for cap room), its Apron Team Salary (used for the aprons and hard
    caps, 2(e)(1)), its hard cap if it has one, and the day its season ended (after the
    deadline a team can trade again once its season is over). -/
structure Books where
  roster        : Team → List Player
  payroll       : Team → Nat
  apronPayroll  : Team → Nat
  hardCap       : Team → Option Nat
  seasonOver    : Team → Nat
  /-- Signed someone with the taxpayer MLE this season: no expanded matching (2(e)(2)(iii)(B)). -/
  taxpayerMLE   : Team → Bool

/-! ## Salary matching, group by group

Each incoming player who needs matching is acquired with ONE traded player exception,
built from one outgoing player (6(j)(1)(i)) or several aggregated (6(j)(1)(ii),(iv)).
A trade may use several exceptions at once, so a team's outgoing players split into
separate groups, each matched on its own. A minimum contract may come in under the
minimum-salary exception or join a group, whichever works. A *plan* labels every outgoing
player with a group (or "unused") and every incoming player with a group (or "minimum
exception"). -/

/-- An outgoing player, as salary matching sees him. -/
structure Out where
  name     : String
  salary   : Nat
  until_   : Nat
  /-- may not be aggregated today -/
  noagg    : Bool
  /-- minimum-salary contract -/
  ms       : Bool
  deriving Repr

/-- An incoming player, as salary matching sees him. -/
structure In where
  salary : Nat
  /-- can come in under the minimum-salary exception instead -/
  minOK  : Bool
  deriving Repr

/-- What a group may do: its allowance, and which aggregation limits apply. -/
structure MatchRules where
  allow   : Nat → Nat
  /-- over the second apron after the trade: no aggregation (2(e), table row H) -/
  aggBan  : Bool := false
  /-- recently acquired players can't be aggregated (6(j)(4)(i)) -/
  noagg   : Bool := false
  /-- 3+ aggregated for fewer players: at most one minimum contract (6(j)(4)(ii)) -/
  minRule : Bool := false

/-- The members of group `g` under labelling `lab`. -/
def members {α : Type} : List α → List Nat → Nat → List α
  | x :: xs, l :: ls, g => if l = g then x :: members xs ls g else members xs ls g
  | _, _, _ => []

/-- One group: its incoming players `I` fit in the allowance of its outgoing players `O`,
    and if it aggregates (two or more outgoing), every aggregation limit is respected. -/
def groupOK (r : MatchRules) (O : List Out) (I : List Nat) : Bool :=
  I.isEmpty ||
    (!O.isEmpty && decide (I.sum ≤ r.allow (O.map (·.salary)).sum) &&
      (decide (O.length ≤ 1) ||
        (!r.aggBan && !(r.noagg && O.any (·.noagg)) &&
          !(r.minRule && decide (3 ≤ O.length) && decide (I.length < O.length) &&
            decide (2 ≤ (O.filter (·.ms)).length)))))

/-- A plan with groups `0 … G-1` is valid. Outgoing label `G` = not in any group; incoming
    label `G` = the minimum-salary exception, allowed only for minimum contracts. -/
def planOK (r : MatchRules) (outs : List Out) (ins : List In) (G : Nat) (og ig : List Nat) : Bool :=
  (List.range G).all (fun g => groupOK r (members outs og g) ((members ins ig g).map (·.salary))) &&
    (members ins ig G).all (·.minOK)

/-- At most `min #outgoing #incoming` groups can receive a player: each needs one incoming
    player and its own outgoing players. -/
def groupCount (outs : List Out) (ins : List In) : Nat := min outs.length ins.length

/-- **The specification.** Salary matching can be done: some plan is valid. -/
def Matchable (r : MatchRules) (outs : List Out) (ins : List In) : Prop :=
  ∃ og ig : List Nat,
    og.length = outs.length ∧ (∀ x ∈ og, x ≤ groupCount outs ins) ∧
    ig.length = ins.length ∧ (∀ x ∈ ig, x ≤ groupCount outs ins) ∧
    planOK r outs ins (groupCount outs ins) og ig = true

/-- Every list of length `n` with entries below `k`. -/
def labelings : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, k => (List.range k).flatMap fun x => (labelings n k).map (x :: ·)

/-- **The checker**: try every plan. (The first plan tried puts everyone in group 0, the
    single pooled exception, so ordinary trades are decided at once.)
    `matchable_iff` proves it is exactly the specification. -/
def matchable (r : MatchRules) (outs : List Out) (ins : List In) : Bool :=
  (labelings outs.length (groupCount outs ins + 1)).any fun og =>
    (labelings ins.length (groupCount outs ins + 1)).any fun ig =>
      planOK r outs ins (groupCount outs ins) og ig

/-- One team's side of a trade, reduced to what the cap rules read. -/
structure Side where
  before      : Nat          -- Team Salary before the trade
  beforeApron : Nat          -- Apron Team Salary before the trade
  out         : Nat          -- salary sent out
  inn         : Nat          -- salary taken in
  outA        : Nat := 0     -- apron salary sent out: salaries plus unlikely incentives
  innA        : Nat := 0     -- apron salary taken in
  outs        : List Out     -- each outgoing player
  ins         : List In      -- each incoming player
  roomIn      : Nat          -- incoming salary cap room must cover (minimum contracts can use 6(i))
  expandedOK  : Bool         -- may use the expanded exception (didn't use the taxpayer MLE)
  hardCap     : Option Nat
  minRuleOn   : Bool         -- 6(j)(4)(ii) applies today
  deriving Repr

namespace Side

def after (s : Side) : Nat := s.before - s.out + s.inn
def afterApron (s : Side) : Nat := s.beforeApron - s.outA + s.innA

/-- Over the first apron after the trade (6(j)(3) reads post-assignment Apron Team Salary).
    A team over it now but under it after the trade can use the expanded exception. -/
def overApron1 (S : Season) (s : Side) : Bool := S.apron1 < s.afterApron

/-- Above the second apron after the trade. -/
def overApron2 (S : Season) (s : Side) : Bool := S.apron2 < s.afterApron

/-- Cap room (6(j)(1)(v)): what it takes in, minimum contracts aside, fits in room + $250K.
    Minimum contracts can come in on top under the minimum exception (6(i)), which
    6(j)(1)(v) doesn't rule out combining with room. -/
def absorbs (S : Season) (s : Side) : Bool := s.before - s.out + s.roomIn ≤ S.cap + S.roomCushion

/-- A group's allowance: 100% once over the first apron (6(j)(3)); otherwise the expanded
    amount, or 100% + $250K for a team that used the taxpayer MLE and so can't use it. -/
def allow (S : Season) (s : Side) (o : Nat) : Nat :=
  if s.overApron1 S then o else if s.expandedOK then tiered o S.tpeBuffer else o + 250000

/-- The restrictions, added one at a time so a failure names the rule that blocks it. -/
def rules0 (S : Season) (s : Side) : MatchRules := { allow := s.allow S }
def rules1 (S : Season) (s : Side) : MatchRules := { allow := s.allow S, aggBan := s.overApron2 S }
def rules2 (S : Season) (s : Side) : MatchRules := { rules1 S s with noagg := true }
def rules3 (S : Season) (s : Side) : MatchRules := { rules2 S s with minRule := s.minRuleOn }

def hardCapOK (s : Side) : Bool :=
  match s.hardCap with
  | none => true
  | some line => s.afterApron ≤ line

end Side

/-- Players a team sends in a trade. -/
def sends (t : Trade) (team : Team) : List Player :=
  (t.filter (fun m => m.player.team == team)).map (·.player)

/-- Players a team takes in. -/
def gets (t : Trade) (team : Team) : List Player :=
  (t.filter (fun m => m.dest == team)).map (·.player)

/-- Every team in the trade. -/
def teams (t : Trade) : List Team :=
  (t.map (·.player.team) ++ t.map (·.dest)).eraseDups

/-- Is a player's aggregation restriction in force today? A player acquired on or before
    Dec 16 (so free by Feb 16) may be aggregated again from the day before the deadline. -/
def noaggToday (S : Season) (today : Nat) (p : Player) : Bool :=
  decide (today < p.aloneUntil) && !(decide (p.aloneUntil ≤ 20270216) && decide (S.deadline - 1 ≤ today))

def side (S : Season) (B : Books) (today : Nat) (t : Trade) (team : Team) : Side :=
  { before := B.payroll team
    beforeApron := B.apronPayroll team
    out := ((sends t team).map (·.salary)).sum
    inn := ((gets t team).map (·.salary)).sum
    outA := ((sends t team).map (fun p => p.salary + p.unlikely)).sum
    innA := ((gets t team).map (fun p => p.salary + p.unlikely)).sum
    outs := (sends t team).map fun p =>
      { name := p.name, salary := p.salary, until_ := p.aloneUntil, noagg := noaggToday S today p, ms := p.minSalary }
    ins := (gets t team).map fun p => { salary := p.inSalary, minOK := p.minContract }
    roomIn := (((gets t team).filter (!·.minContract)).map (·.inSalary)).sum
    expandedOK := !B.taxpayerMLE team
    hardCap := B.hardCap team
    minRuleOn := !(decide (S.minAggOpen ≤ today) && decide (today ≤ S.deadline)) }

/-- Why a trade fails. -/
inductive Problem
  | salaryMatching (team : Team)
  | aggregation (team : Team)
  | cannotCombine (player : String) (until_ : Nat)
  | minimumAggregation (team : Team)
  | hardCap (team : Team)
  | sendsMoreThanPayroll (team : Team)
  | notTradableYet (player : String) (from_ : Nat)
  | expiringAfterDeadline (player : String)
  | sentToOwnTeam (player : String)
  | unknownPlayer (player : String)
  | pastDeadline (team : Team)
  | duplicatePlayer
  | emptyTrade
  | outsideSeason
  | badDate
  deriving Repr, DecidableEq

/-- Salary matching for one side, first failing stage only. -/
def matchProblems (S : Season) (tm : Team) (s : Side) : List Problem :=
  if s.absorbs S then []
  else if !matchable (s.rules0 S) s.outs s.ins then [.salaryMatching tm]
  else if !matchable (s.rules1 S) s.outs s.ins then [.aggregation tm]
  else if !matchable (s.rules2 S) s.outs s.ins then
    (s.outs.filter (·.noagg)).map fun o => .cannotCombine o.name o.until_
  else if !matchable (s.rules3 S) s.outs s.ins then [.minimumAggregation tm]
  else []

/-- The cap rules for one side. -/
def sideProblems (S : Season) (tm : Team) (s : Side) : List Problem :=
  matchProblems S tm s ++
  (if s.hardCapOK then [] else [.hardCap tm]) ++
  (if decide (s.out ≤ s.before) && decide (s.out ≤ s.beforeApron) then [] else [.sendsMoreThanPayroll tm])

def capProblems (S : Season) (B : Books) (today : Nat) (t : Trade) : List Problem :=
  (teams t).flatMap fun tm => sideProblems S tm (side S B today t tm)

def afterDeadline (S : Season) (today : Nat) : Bool := decide (S.deadline < today) && decide (today < S.newYear)

/-- A player's own date problems. -/
def playerProblems (S : Season) (today : Nat) (p : Player) : List Problem :=
  (if p.tradableOn ≤ today then [] else [.notTradableYet p.name p.tradableOn]) ++
  (if afterDeadline S today && p.expiring then [.expiringAfterDeadline p.name] else [])

def dateProblems (S : Season) (B : Books) (today : Nat) (t : Trade) : List Problem :=
  ((teams t).flatMap fun tm => (sends t tm).flatMap (playerProblems S today)) ++
  ((teams t).filterMap fun tm =>
    if afterDeadline S today && !decide (B.seasonOver tm < today) then some (.pastDeadline tm) else none)

def moveProblems (B : Books) (t : Trade) : List Problem :=
  (t.filterMap fun m => if m.dest == m.player.team then some (.sentToOwnTeam m.player.name) else none) ++
  (t.filterMap fun m => if (B.roster m.player.team).contains m.player then none else some (.unknownPlayer m.player.name)) ++
  (if (t.map (·.player.id)).Nodup then [] else [.duplicatePlayer]) ++
  (if t.isEmpty then [.emptyTrade] else [])

/-- Gregorian leap years. -/
def leapYear (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysInMonth (y m : Nat) : Nat :=
  if m == 2 then (if leapYear y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- A `yyyymmdd` number that names a real calendar day. Dates are compared as numbers, so
    `20261399` would otherwise fall inside the league year; the website's `validDate` makes
    the same check. -/
def validDate (d : Nat) : Bool :=
  let y := d / 10000; let m := d / 100 % 100; let day := d % 100
  1 ≤ m && m ≤ 12 && 1 ≤ day && day ≤ daysInMonth y m

/-- A calendar date known to be real. -/
abbrev Date := { d : Nat // validDate d = true }

def seasonProblems (S : Season) (today : Nat) : List Problem :=
  if !validDate today then [.badDate]
  else if S.seasonStart ≤ today && today < S.newYear then [] else [.outsideSeason]

/-- Every rule a trade breaks on `today`. -/
def problems (S : Season) (B : Books) (today : Nat) (t : Trade) : List Problem :=
  capProblems S B today t ++ dateProblems S B today t ++ moveProblems B t ++ seasonProblems S today

/-- A trade is legal on `today` when it breaks no rule. There is one definition of the
    rules, `problems`, so a verdict and its reasons can't disagree. -/
def legal (S : Season) (B : Books) (today : Nat) (t : Trade) : Bool :=
  (problems S B today t).isEmpty

end CapLab
