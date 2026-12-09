import CapLab.Theorems
/-
  Hand-built cases, independent of the website. A small made-up league where each case
  isolates one rule; the expected answer comes from the CBA text (cited), not from running
  either implementation. These catch mistakes the website and Lean could share.
-/
namespace CapLab.Fixtures
open CapLab

def pl (id : Nat) (name : String) (team : Team) (salary : Nat) : Player := { id, name, team, salary }

-- Atlanta: $180M payroll, below the first apron. Brooklyn: $100M, lots of cap room.
def a1 := pl 1 "A1" .ATL 10000000
def a2 := pl 2 "A2" .ATL 10000000
def c3 := pl 7 "C3" .ATL 4000000
def m1 : Player := { id := 5, name := "M1", team := .ATL, salary := 2000000, minSalary := true }
def m2 : Player := { id := 6, name := "M2", team := .ATL, salary := 2000000, minSalary := true }
def r1 : Player := { id := 9, name := "R1", team := .ATL, salary := 3000000, aloneUntil := 20270108 }
def e1 : Player := { id := 10, name := "E1", team := .ATL, salary := 10000000, expiring := true }
def b1 := pl 3 "B1" .BKN 18000000
def b2 := pl 4 "B2" .BKN 18000000
def b9 := pl 17 "B9" .BKN 9000000
def b10 := pl 16 "B10" .BKN 10000000
def b10plus := pl 15 "B10+1" .BKN 10000001
def b15 := pl 8 "B15" .BKN 15000000
def b19 := pl 13 "B19" .BKN 19000000
-- Denver: $230M, above the second apron. New York: $215M, above the first.
def d1 := pl 11 "D1" .DEN 10000000
def d2 := pl 12 "D2" .DEN 10000000
def n1 := pl 14 "N1" .NYK 10000000
def h30 := pl 30 "H30" .HOU 30000000
def k30 := pl 31 "K30+250K" .BKN 30250000
def k30plus := pl 32 "K30+250K+1" .BKN 30250001
def w4 := pl 33 "W4" .ATL 4000000
def w1m : Player := { id := 34, name := "W1m", team := .ATL, salary := 1357763, minSalary := true, minContract := true }
def x40 := pl 20 "X40" .NYK 40000000
def y20 : Player := { id := 21, name := "Y20", team := .NYK, salary := 20000000, aloneUntil := 20270108 }
def p26 := pl 22 "P26" .BKN 26000000
def q24 := pl 23 "Q24" .BKN 24000000
def b13 := pl 24 "B13" .BKN 13000000
def e1m : Player := { id := 25, name := "E1m", team := .BKN, salary := 1357763, minSalary := true, minContract := true }
def e2m : Player := { id := 26, name := "E2m", team := .BKN, salary := 1357763, minSalary := true, minContract := true }

def fbooks : Books where
  roster
    | .ATL => [a1, a2, c3, m1, m2, r1, e1, w4, w1m]
    | .BKN => [b1, b2, b9, b10, b10plus, b15, b19, p26, q24, b13, e1m, e2m, k30, k30plus]
    | .DEN => [d1, d2]
    | .NYK => [n1, x40, y20]
    | .HOU => [h30]
    | _ => []
  payroll
    | .ATL => 180000000 | .BKN => 100000000 | .DEN => 230000000 | .NYK => 215000000 | .HOU => 195000000 | .CHA => 160000000 | _ => 150000000
  apronPayroll
    | .ATL => 180000000 | .BKN => 100000000 | .DEN => 230000000 | .NYK => 215000000 | .HOU => 195000000 | .CHA => 160000000 | _ => 150000000
  hardCap _ := none
  seasonOver
    | .ATL => 20270412 | .BKN => 20270412 | _ => 20270624
  taxpayerMLE
    | .HOU => true | _ => false

def S := season2026
def dec8 := 20261208

/-! ### 6(j)(1)(i): each outgoing player can be its own exception -/

/-- Two $10M players for two $18M players. Pooled, $20M allows $29,096,000 < $36M; but each
    $10M player separately allows $19,096,000 ≥ $18M. Legal. -/
example : tiered 20000000 < 36000000 := by decide
example : tiered 10000000 ≥ 18000000 := by decide
example : legal S fbooks dec8 [⟨a1, .BKN⟩, ⟨a2, .BKN⟩, ⟨b1, .ATL⟩, ⟨b2, .ATL⟩] = true := by decide
/-- One $10M player can't cover both. -/
example : problems S fbooks dec8 [⟨a1, .BKN⟩, ⟨b1, .ATL⟩, ⟨b2, .ATL⟩] = [.salaryMatching .ATL] := by decide

/-! ### 6(j)(4)(ii): minimum contracts in a 3-for-1, outside Dec 15 to the deadline -/

/-- Two $2M minimum contracts and a $4M contract for a $15M player. Only all three together
    cover it ($8M allows $16.25M; $6M allows only $12.25M), and two are minimum contracts. -/
example : problems S fbooks dec8 [⟨m1, .BKN⟩, ⟨m2, .BKN⟩, ⟨c3, .BKN⟩, ⟨b15, .ATL⟩] = [.minimumAggregation .ATL] := by decide
/-- From Dec 15 to the deadline the limit is off. -/
example : legal S fbooks 20261215 [⟨m1, .BKN⟩, ⟨m2, .BKN⟩, ⟨c3, .BKN⟩, ⟨b15, .ATL⟩] = true := by decide

/-! ### 6(j)(4)(i): a recently acquired player's salary can't be aggregated -/

/-- R1 (acquired by trade, restricted until Jan 8) goes along unaggregated: A1 alone covers
    the $18M player ($19,096,000), R1 sits in no group. Legal. -/
example : legal S fbooks dec8 [⟨a1, .BKN⟩, ⟨r1, .BKN⟩, ⟨b1, .ATL⟩] = true := by decide
/-- Here R1's salary is needed: $4M allows $8.25M, $3M + $4M allows $14.25M, so the $9M
    player needs R1 aggregated. -/
example : problems S fbooks dec8 [⟨r1, .BKN⟩, ⟨c3, .BKN⟩, ⟨b9, .ATL⟩] = [.cannotCombine "R1" 20270108] := by decide
example : legal S fbooks 20270108 [⟨r1, .BKN⟩, ⟨c3, .BKN⟩, ⟨b9, .ATL⟩] = true := by decide

/-! ### 2(e) row H: no aggregation above the second apron after the trade -/

/-- Denver ($230M) sends two $10M players for a $19M player and stays above the second
    apron, so it can't aggregate; each $10M alone allows only $10M at 100%. -/
example : problems S fbooks dec8 [⟨d1, .BKN⟩, ⟨d2, .BKN⟩, ⟨b19, .DEN⟩] = [.aggregation .DEN] := by decide

/-! ### 6(j)(3): over the first apron, 100% and no $250K -/

example : problems S fbooks dec8 [⟨n1, .BKN⟩, ⟨b10plus, .NYK⟩] = [.salaryMatching .NYK] := by decide
example : legal S fbooks dec8 [⟨n1, .BKN⟩, ⟨b10, .NYK⟩] = true := by decide

/-- 6(j)(3) reads salary after the trade. New York ($215M) sends $60M and takes back $50M,
    ending at $205M, under the first apron, so it gets expanded matching group by group:
    X40 covers P26, and Y20 alone covers Q24 ($24M ≤ $29,096,000). Pooling is out because
    Y20 was just acquired, and at 100% Y20 couldn't cover Q24. Legal. -/
example : legal S fbooks dec8 [⟨x40, .BKN⟩, ⟨y20, .BKN⟩, ⟨p26, .NYK⟩, ⟨q24, .NYK⟩] = true := by decide

/-! ### 6(i) vs 6(j): a minimum contract may join a traded player exception -/

/-- Two $2M minimum contracts and a $4M contract ($8M, allowing $16.25M) for a $13M player
    and two rookie-minimum players. If the minimum players used the minimum exception, the
    group would be three for one and break 6(j)(4)(ii) on Dec 8; taking all three in the
    traded player exception makes it three for three. Legal. -/
example : legal S fbooks dec8 [⟨m1, .BKN⟩, ⟨m2, .BKN⟩, ⟨c3, .BKN⟩, ⟨b13, .ATL⟩, ⟨e1m, .ATL⟩, ⟨e2m, .ATL⟩] = true := by decide

/-! ### 2(e)(2)(iii)(B): a team that used the taxpayer MLE can't use expanded matching -/

/-- Houston ($195M, under the first apron) used the taxpayer MLE, so a $30M player brings back
    at most 100% + $250K, not the expanded $39,096,000. -/
example : legal S fbooks dec8 [⟨h30, .BKN⟩, ⟨k30, .HOU⟩] = true := by decide
example : problems S fbooks dec8 [⟨h30, .BKN⟩, ⟨k30plus, .HOU⟩] = [.salaryMatching .HOU] := by decide

/-! ### 6(j)(1)(v) with 6(i): cap room plus the minimum exception -/

/-- Charlotte ($160M) has $4,961,000 of room plus $250K. It absorbs a $4M player into room and
    a rookie-minimum player under the minimum exception, ending at $165,357,763, over the cap
    and the room allowance. Legal: room covers only the $4M player. -/
example : legal S fbooks dec8 [⟨w4, .CHA⟩, ⟨w1m, .CHA⟩] = true := by decide

/-! ### The calendar: the deadline, each team's season, and 8(c) -/

/-- The day after the deadline: neither team's season is over, and E1's contract is expiring. -/
example : problems S fbooks 20270212 [⟨e1, .BKN⟩, ⟨b10, .ATL⟩] =
    [.expiringAfterDeadline "E1", .pastDeadline .ATL, .pastDeadline .BKN] := by decide
/-- After both seasons end (Apr 12), they can trade, but still not E1. -/
example : problems S fbooks 20270420 [⟨e1, .BKN⟩, ⟨b10, .ATL⟩] = [.expiringAfterDeadline "E1"] := by decide
example : legal S fbooks 20270420 [⟨a1, .BKN⟩, ⟨b10, .ATL⟩] = true := by decide

/-! ### Records must be the league's -/

/-- A1 with a made-up $1 salary is not on Atlanta's books. -/
example : (problems S fbooks dec8 [⟨{ a1 with salary := 1 }, .BKN⟩]).contains (.unknownPlayer "A1") = true := by decide
example : (problems S fbooks dec8 [⟨a1, .BKN⟩, ⟨a1, .BKN⟩]).contains .duplicatePlayer = true := by decide
example : problems S fbooks dec8 [] = [.emptyTrade] := by decide

/-- This league year only: July 1, 2027 belongs to the next one. -/
example : (problems S fbooks 20270701 [⟨a1, .BKN⟩, ⟨b10, .ATL⟩]).contains .outsideSeason = true := by decide
-- impossible dates are rejected, not compared as numbers (seventh audit)
example : (problems S fbooks 20261399 [⟨a1, .BKN⟩, ⟨b10, .ATL⟩]).contains .badDate = true := by decide
example : (problems S fbooks 20270229 [⟨a1, .BKN⟩, ⟨b10, .ATL⟩]).contains .badDate = true := by decide
example : (problems S fbooks 20261200 [⟨a1, .BKN⟩, ⟨b10, .ATL⟩]).contains .badDate = true := by decide
example : validDate 20270228 ∧ validDate 20280229 ∧ validDate 20261231 ∧ ¬ validDate 20261131 ∧ ¬ validDate 21000229 := by decide

end CapLab.Fixtures
