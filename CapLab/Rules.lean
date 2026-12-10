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
  /-- Cash a team may send, and separately receive, in trades this league year (5.15% of the cap,
      to the thousand; Hoops Rumors' 2026/27 cash tracker gives $8,495,000). -/
  cashLimit : Nat := 8495000
  /-- Roster limits (Art. XXIX Sec. 2): 15 standard contracts from opening night, 21 players
      before it; fewer than 12 means signing players right away. -/
  rosterMax : Nat := 15
  rosterMaxOff : Nat := 21
  rosterFloor : Nat := 12
  regSeasonOpen : Nat := 20261020
  /-- Draft picks can be traded at most seven drafts ahead: 2027 to 2033 this league year. From
      the (estimated) 2027 draft day on, the 2027 picks have been used. -/
  firstDraft : Nat := 2027
  lastDraft : Nat := 2033
  draftDay : Nat := 20270624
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

/-- An existing traded player exception (6(j)(1)): what it can absorb, the day it expires (it can
    be used before that day), and the hard cap using it triggers (2(e)): a prior-year exception
    the first apron, one created by a sign-and-trade the second, otherwise none. -/
structure Tpe where
  amount  : Nat
  expires : Nat
  line    : Option Nat := none
  source  : String := ""
  deriving DecidableEq, Repr

/-- A draft pick: the draft, the round and the team it originally belonged to. -/
structure Pick where
  year  : Nat
  round : Nat
  orig  : Team
  deriving DecidableEq, Repr

/-- What happens to a protected first that never conveys: nothing, the team's second-round pick
    that year, or the next first, unprotected. -/
inductive Conv | nothing | second | unprotected
  deriving DecidableEq, Repr

/-- A protection: the pick stays with its team if it lands in the top `top`, rolls to the next
    draft with the same protection `roll` times, then converts as `conv` says. -/
structure Prot where
  top  : Nat
  roll : Nat := 0
  conv : Conv := .nothing
  deriving DecidableEq, Repr

/-- How a pick is held. `own`: a team's own pick, held by it. `owned`: held outright by another
    team. `prot`: held by another team under a published protection. `pending`: a swap or a
    conditional pick, which Lean doesn't model: it can't be traded. -/
inductive SlotKind
  | own | owned
  | prot (p : Prot)
  | pending
  deriving DecidableEq, Repr

/-- Who holds a pick. For a pending (swap or conditional) pick, `certainFor` lists the teams
    that can count on it as a first for the Stepien rule and `chainOf` the team whose protected
    first may roll into it: both are the website's reading of the published terms, carried as
    data, not modelled. -/
structure PickSlot where
  pick   : Pick
  holder : Team
  kind   : SlotKind
  certainFor : List Team := []
  chainOf    : Option Team := none
  deriving DecidableEq, Repr

/-- A pick changing hands, optionally with a protection the sending team adds. -/
structure PickMove where
  pick : Pick
  src  : Team
  dest : Team
  prot : Option Prot := none
  deriving DecidableEq, Repr

/-- Cash sent from one team to another. -/
structure CashMove where
  src    : Team
  dest   : Team
  amount : Nat
  deriving DecidableEq, Repr

/-- What a trade moves besides players. `legal S B today t` is a trade with neither. -/
structure Extras where
  cash  : List CashMove := []
  picks : List PickMove := []
  deriving Repr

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
  /-- Existing traded player exceptions. -/
  tpe           : Team → List Tpe := fun _ => []
  /-- Cash sent and received in trades so far this league year. -/
  cashSent      : Team → Nat := fun _ => 0
  cashReceived  : Team → Nat := fun _ => 0
  /-- Every future pick (2027 to 2033, both rounds) and who holds it. -/
  picks         : List PickSlot := []
  /-- Frozen firsts (team, draft): a team that finished a season above the second apron can't
      trade its first seven drafts out. -/
  frozen        : List (Team × Nat) := []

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
  /-- what each existing traded player exception can absorb (6(j)(1)) -/
  tpes    : List Nat := []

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
    label `G` = the minimum-salary exception, allowed only for minimum contracts; incoming label
    `G + 1 + j` = existing exception `j`, which absorbs its players if their salaries fit in it.
    An exception has no outgoing players, so it is never combined with salaries or with another
    exception. -/
def planOK (r : MatchRules) (outs : List Out) (ins : List In) (G : Nat) (og ig : List Nat) : Bool :=
  (List.range G).all (fun g => groupOK r (members outs og g) ((members ins ig g).map (·.salary))) &&
    (members ins ig G).all (·.minOK) &&
    (List.range r.tpes.length).all (fun j => decide (((members ins ig (G + 1 + j)).map (·.salary)).sum ≤ r.tpes.getD j 0))

/-- At most `min #outgoing #incoming` groups can receive a player: each needs one incoming
    player and its own outgoing players. -/
def groupCount (outs : List Out) (ins : List In) : Nat := min outs.length ins.length

/-- **The specification.** Salary matching can be done: some plan is valid. -/
def Matchable (r : MatchRules) (outs : List Out) (ins : List In) : Prop :=
  ∃ og ig : List Nat,
    og.length = outs.length ∧ (∀ x ∈ og, x ≤ groupCount outs ins) ∧
    ig.length = ins.length ∧ (∀ x ∈ ig, x ≤ groupCount outs ins + r.tpes.length) ∧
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
    (labelings ins.length (groupCount outs ins + r.tpes.length + 1)).any fun ig =>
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
  tpes        : List Tpe := []  -- existing exceptions usable in this trade
  cashOut     : Nat := 0     -- cash sent
  cashIn      : Nat := 0     -- cash received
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

/-- What each usable exception can absorb: its amount, plus $250K for a team below the first
    apron after the trade (as the website's `tpRoom`). -/
def tpeRooms (S : Season) (s : Side) : List Nat :=
  s.tpes.map fun e => e.amount + (if s.overApron1 S then 0 else 250000)

/-- The restrictions, added one at a time so a failure names the rule that blocks it. -/
def rules0 (S : Season) (s : Side) : MatchRules := { allow := s.allow S, tpes := s.tpeRooms S }
def rules1 (S : Season) (s : Side) : MatchRules := { s.rules0 S with aggBan := s.overApron2 S }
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

/-- Every team in the trade, including teams that only send or receive cash or picks. -/
def teams (t : Trade) (x : Extras := {}) : List Team :=
  (t.map (·.player.team) ++ t.map (·.dest) ++ x.cash.map (·.src) ++ x.cash.map (·.dest) ++
    x.picks.map (·.src) ++ x.picks.map (·.dest)).eraseDups

/-- Is a player's aggregation restriction in force today? A player acquired on or before
    Dec 16 (so free by Feb 16) may be aggregated again from the day before the deadline. -/
def noaggToday (S : Season) (today : Nat) (p : Player) : Bool :=
  decide (today < p.aloneUntil) && !(decide (p.aloneUntil ≤ 20270216) && decide (S.deadline - 1 ≤ today))

/-- The existing exceptions a team can use in a trade ending at Apron Team Salary `afterA`: not
    expired, and not one whose hard cap the team would end above (2(e)). -/
def usableTpes (B : Books) (today : Nat) (team : Team) (afterA : Nat) : List Tpe :=
  (B.tpe team).filter fun e =>
    decide (today < e.expires) && (match e.line with | none => true | some l => decide (afterA ≤ l))

def side (S : Season) (B : Books) (today : Nat) (t : Trade) (team : Team) (x : Extras := {}) : Side :=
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
    minRuleOn := !(decide (S.minAggOpen ≤ today) && decide (today ≤ S.deadline))
    tpes := usableTpes B today team (B.apronPayroll team - ((sends t team).map (fun p => p.salary + p.unlikely)).sum
      + ((gets t team).map (fun p => p.salary + p.unlikely)).sum)
    cashOut := ((x.cash.filter (·.src == team)).map (·.amount)).sum
    cashIn := ((x.cash.filter (·.dest == team)).map (·.amount)).sum }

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
  | cashOverSecondApron (team : Team)
  | cashLimitSent (team : Team)
  | cashLimitReceived (team : Team)
  | cashToOwnTeam
  | pickToOwnTeam (pick : Pick)
  | pickDuplicate
  | pickYear (pick : Pick)
  | pickUnknown (pick : Pick)
  | pickConditional (pick : Pick)
  | pickNotOwned (pick : Pick)
  | pickFrozen (pick : Pick)
  | pickProtection (pick : Pick)
  | stepien (team : Team)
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

def capProblems (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras := {}) : List Problem :=
  (teams t x).flatMap fun tm => sideProblems S tm (side S B today t tm x)

def afterDeadline (S : Season) (today : Nat) : Bool := decide (S.deadline < today) && decide (today < S.newYear)

/-- A player's own date problems. -/
def playerProblems (S : Season) (today : Nat) (p : Player) : List Problem :=
  (if p.tradableOn ≤ today then [] else [.notTradableYet p.name p.tradableOn]) ++
  (if afterDeadline S today && p.expiring then [.expiringAfterDeadline p.name] else [])

def dateProblems (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras := {}) : List Problem :=
  ((teams t x).flatMap fun tm => (sends t tm).flatMap (playerProblems S today)) ++
  ((teams t x).filterMap fun tm =>
    if afterDeadline S today && !decide (B.seasonOver tm < today) then some (.pastDeadline tm) else none)

def moveProblems (B : Books) (t : Trade) (x : Extras := {}) : List Problem :=
  (t.filterMap fun m => if m.dest == m.player.team then some (.sentToOwnTeam m.player.name) else none) ++
  (t.filterMap fun m => if (B.roster m.player.team).contains m.player then none else some (.unknownPlayer m.player.name)) ++
  (if (t.map (·.player.id)).Nodup then [] else [.duplicatePlayer]) ++
  (if t.isEmpty && x.picks.isEmpty then [.emptyTrade] else [])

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

/-! ## Cash (Art. VII)

Cash a team sends in trades this league year, and separately cash it receives, is capped at
`S.cashLimit`, counting what it has sent or received so far. A team above the second apron after
a trade can't send cash in it (2(e)). Sending cash also hard-caps a team at the second apron
(see `Books.step`). -/

def cashProblems (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras := {}) : List Problem :=
  ((teams t x).flatMap fun tm =>
    let s := side S B today t tm x
    (if decide (0 < s.cashOut) && s.overApron2 S then [.cashOverSecondApron tm] else []) ++
    (if decide (0 < s.cashOut) && decide (S.cashLimit < B.cashSent tm + s.cashOut) then [.cashLimitSent tm] else []) ++
    (if decide (0 < s.cashIn) && decide (S.cashLimit < B.cashReceived tm + s.cashIn) then [.cashLimitReceived tm] else [])) ++
  x.cash.filterMap fun c => if c.src == c.dest then some .cashToOwnTeam else none

/-! ## Draft picks

A team can trade only picks it holds, each once, at most seven drafts ahead, and not a frozen
first. A protection can be added only to a team's own first held free and clear, and every
draft it could roll or convert to must be within the window, held free and clear, and not
frozen. The Stepien rule: a trade may not leave a team without a first in two consecutive
future drafts, in any way its protected firsts could turn out. -/

/-- The first draft whose picks can still be traded today. -/
def Season.firstYear (S : Season) (today : Nat) : Nat :=
  if S.draftDay ≤ today then S.firstDraft + 1 else S.firstDraft

def Books.slot (B : Books) (p : Pick) : Option PickSlot := B.picks.find? (·.pick == p)

def Books.frozenFirst (B : Books) (tm : Team) (y : Nat) : Bool := B.frozen.contains (tm, y)

def isOwnKind : SlotKind → Bool
  | .own => true
  | _ => false

def isHeldKind : SlotKind → Bool
  | .own | .owned => true
  | _ => false

def isPending : SlotKind → Bool
  | .pending => true
  | _ => false

/-- `tm` holds pick `p`, its own, free and clear, and isn't sending it in this trade. -/
def ownFree (B : Books) (sent : List Pick) (tm : Team) (p : Pick) : Bool :=
  match B.slot p with
  | some s => isOwnKind s.kind && s.holder == tm && !sent.contains p
  | none => false

/-- The drafts after `y` a protection can still take a team's first in: each roll year, and the
    year after the last one when it ends as an unprotected first. -/
def atRisk (y : Nat) (q : Prot) : List Nat :=
  (List.range q.roll).map (y + 1 + ·) ++ (if q.conv == .unprotected then [y + q.roll + 1] else [])

/-- A protection `q` that `tm` adds to its own first `p`. -/
def protProblems (S : Season) (B : Books) (sent : List Pick) (tm : Team) (p : Pick) (q : Prot) : List Problem :=
  let last := p.year + q.roll
  let rolls := (List.range q.roll).map (p.year + 1 + ·)
  (if S.lastDraft < last then [.pickYear p] else []) ++
  (rolls.filterMap fun y => if decide (y ≤ S.lastDraft) && !ownFree B sent tm ⟨y, 1, tm⟩ then some (.pickProtection p) else none) ++
  (rolls.filterMap fun y => if decide (y ≤ S.lastDraft) && B.frozenFirst tm y then some (.pickFrozen p) else none) ++
  (if q.conv == .unprotected && decide (last + 1 ≤ S.lastDraft) && B.frozenFirst tm (last + 1) then [.pickFrozen p] else []) ++
  (if q.conv == .second && decide (last ≤ S.lastDraft) && !ownFree B sent tm ⟨last, 2, tm⟩ then [.pickProtection p] else []) ++
  (if q.conv == .unprotected then
    (if S.lastDraft < last + 1 then [.pickYear p] else if !ownFree B sent tm ⟨last + 1, 1, tm⟩ then [.pickProtection p] else [])
   else [])

/-- One pick changing hands: the first rule it breaks (as the website reports), plus any
    problem with a protection added to it. -/
def pickMoveProblems (S : Season) (B : Books) (today : Nat) (x : Extras) (m : PickMove) : List Problem :=
  (if m.src == m.dest then [.pickToOwnTeam m.pick] else []) ++
  (if m.pick.year < S.firstYear today || S.lastDraft < m.pick.year then [.pickYear m.pick]
   else match B.slot m.pick with
   | none => [.pickUnknown m.pick]
   | some s =>
     if isPending s.kind then [.pickConditional m.pick]
     else if s.holder != m.src then [.pickNotOwned m.pick]
     else if m.pick.round == 1 && B.frozenFirst m.pick.orig m.pick.year then [.pickFrozen m.pick]
     else match m.prot with
       | none => []
       | some q =>
         if m.pick.round != 1 || !isOwnKind s.kind then [.pickProtection m.pick]
         else protProblems S B ((x.picks.filter (·.src == m.src)).map (·.pick)) m.src m.pick q)

/-! ### The Stepien rule

As the website's `stepienGaps`: each protected first a team owes (published, or added in this
trade) is a chain of drafts, the protected one and each it can roll or convert to; it conveys in
exactly one of them (or, unless it ends unprotected, never), and the team keeps its own first in
the others. Every combination of outcomes is checked. Picks a team holds outright count as
certain firsts; a protected pick it holds doesn't (it may not convey). -/

/-- A first `tm` can count on, not counting the picks `out` it sends in this trade. -/
def certainFirst (tm : Team) (out : List Pick) (s : PickSlot) : Bool :=
  s.pick.round == 1 && !out.contains s.pick &&
  (match s.kind with
   | .own | .owned => s.holder == tm
   | .pending => s.certainFor.contains tm && s.chainOf != some tm
   | .prot _ => false)

/-- A protected first `tm` owes: its draft and protection. -/
structure Chain where
  year : Nat
  prot : Prot
  deriving Repr

/-- The protected firsts `tm` owes after a trade: published ones it isn't sending, then the ones
    it sends in this trade (`outs`) with a protection. -/
def chainsOf (B : Books) (tm : Team) (out : List Pick) (outs : List PickMove) : List Chain :=
  (B.picks.filterMap fun s => match s.kind with
    | .prot q => if s.pick.round == 1 && s.pick.orig == tm && s.holder != tm && !out.contains s.pick then some ⟨s.pick.year, q⟩ else none
    | _ => none) ++
  (outs.filterMap fun m =>
    if m.pick.round == 1 && m.pick.orig == tm then
      match m.prot with
      | some q => some ⟨m.pick.year, q⟩
      | none => match B.slot m.pick with
        | some { kind := .prot q, .. } => some ⟨m.pick.year, q⟩
        | _ => none
    else none)

/-- Of a chain's later drafts, those where it can take `tm`'s own first back: `tm` holds that
    first (or it is the pending slot the chain rolls into), no earlier chain claimed it, and it
    isn't being sent. Returns those drafts and the drafts claimed so far. -/
def backYears (B : Books) (tm : Team) (out : List Pick) : List Nat → List Nat → List Nat × List Nat
  | [], cl => ([], cl)
  | y :: ys, cl =>
    match B.slot ⟨y, 1, tm⟩ with
    | some o =>
      if cl.contains y || out.contains o.pick then backYears B tm out ys cl
      else if o.chainOf == some tm || (isHeldKind o.kind && o.holder == tm) then
        let r := backYears B tm out ys (y :: cl)
        (y :: r.1, r.2)
      else backYears B tm out ys cl
    | none => backYears B tm out ys cl

/-- For each chain, the drafts it gives the team's first back in when it doesn't convey there
    (its own draft always), threading the claimed drafts through. -/
def chainBacks (B : Books) (tm : Team) (out : List Pick) : List Chain → List Nat → List (List Nat) × List Nat
  | [], cl => ([], cl)
  | c :: cs, cl =>
    let r := backYears B tm out (atRisk c.year c.prot) cl
    let rest := chainBacks B tm out cs r.2
    ((c.year :: r.1) :: rest.1, rest.2)

/-- Where a chain can convey: one of its drafts, or (unless it ends unprotected) never. -/
def outcomes (c : Chain) : List (Option Nat) :=
  let ys := (c.year :: atRisk c.year c.prot).map some
  if c.prot.conv == .unprotected then ys else ys ++ [none]

/-- Every combination of one outcome per chain. -/
def scenarios : List Chain → List (List (Option Nat))
  | [] => [[]]
  | c :: cs => (outcomes c).flatMap fun o => (scenarios cs).map (o :: ·)

/-- Drafts `y` (from the first tradable one) where, in some outcome, `tm` has no first in `y`
    or `y + 1`, after sending `outs` and receiving `ins` (firsts only). -/
def stepienGaps (S : Season) (B : Books) (today : Nat) (tm : Team) (outs ins : List PickMove) : List Nat :=
  let out := outs.map (·.pick)
  let chains := chainsOf B tm out outs
  let cb := chainBacks B tm out chains []
  let firsts := B.picks.filter (certainFirst tm out)
  let base (y : Nat) : Nat :=
    (firsts.filter fun s => s.pick.year == y && !(cb.2.contains y && s.pick == ⟨y, 1, tm⟩)).length +
    (ins.filter fun m => m.pick.year == y && m.prot.isNone &&
      (match B.slot m.pick with | some s => isHeldKind s.kind | none => false)).length
  let fy := S.firstYear today
  (scenarios chains).flatMap fun sc =>
    let has (y : Nat) : Bool :=
      decide (1 ≤ base y + ((cb.1.zip sc).filter fun (bk, o) => bk.contains y && o != some y).length)
    ((List.range (S.lastDraft - fy)).map (fy + ·)).filter fun y => !has y && !has (y + 1)

/-- A team that sends a first breaks the Stepien rule if the trade opens a gap it didn't have. -/
def stepienProblems (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras) : List Problem :=
  (teams t x).filterMap fun tm =>
    let outs := x.picks.filter fun m => m.src == tm && m.pick.round == 1
    let ins := x.picks.filter fun m => m.dest == tm && m.pick.round == 1
    if outs.isEmpty then none
    else
      let before := stepienGaps S B today tm [] []
      if (stepienGaps S B today tm outs ins).any (fun y => !before.contains y) then some (.stepien tm) else none

def pickProblems (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras := {}) : List Problem :=
  (if (x.picks.map (·.pick)).Nodup then [] else [.pickDuplicate]) ++
  x.picks.flatMap (pickMoveProblems S B today x) ++
  stepienProblems S B today t x

/-! ## The verdict -/

/-- Every rule a trade breaks on `today`. -/
def problems (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras := {}) : List Problem :=
  capProblems S B today t x ++ cashProblems S B today t x ++ pickProblems S B today t x ++
    dateProblems S B today t x ++ moveProblems B t x ++ seasonProblems S today

/-- A trade is legal on `today` when it breaks no rule. There is one definition of the
    rules, `problems`, so a verdict and its reasons can't disagree. -/
def legal (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras := {}) : Bool :=
  (problems S B today t x).isEmpty

/-! ## Roster limits (Art. XXIX Sec. 2): a separate verdict

A trade that takes a team over the roster limit (15 standard contracts in the season, 21 players
before opening night) needs a waiver to complete it; one that drops a team below 12 in the season
needs signings right away. Neither makes the trade illegal: it is legal on condition of the
other move, as the website says. A team already over the limit isn't told every trade needs a
waiver: only a trade that adds to its count is flagged. -/

inductive Need
  | waive (team : Team) (players : Nat)
  | sign (team : Team)
  deriving Repr, DecidableEq

def rosterNeeds (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras := {}) : List Need :=
  (teams t x).filterMap fun tm =>
    let now := (B.roster tm).length
    let n := now - (sends t tm).length + (gets t tm).length
    let max := if today < S.regSeasonOpen then S.rosterMaxOff else S.rosterMax
    if max < n && now < n then some (.waive tm (n - max))
    else if S.regSeasonOpen ≤ today && n < S.rosterFloor && n < now then some (.sign tm)
    else none

inductive Status | legal | conditional | illegal
  deriving Repr, DecidableEq

/-- The website's verdict (`withStatus`), without its "uncertain" (Lean has no payroll ranges):
    illegal if a rule is broken, conditional if legal but another move is needed, else legal. -/
def status (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras := {}) : Status :=
  if !legal S B today t x then .illegal
  else if (rosterNeeds S B today t x).isEmpty then .legal else .conditional

end CapLab
