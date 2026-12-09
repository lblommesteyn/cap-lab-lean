import CapLab.Rules
/-
  Theorems about the trade rules. Lean checks every proof; none are assumed.
-/
namespace CapLab
open Side

/-! ## Salary matching -/

/-- The matching allowance never goes down: sending more salary never lets a team take back less. -/
theorem tiered_monotone (a b buffer : Nat) (h : a ≤ b) : tiered a buffer ≤ tiered b buffer := by
  unfold tiered
  have h1 : a * 5 / 4 ≤ b * 5 / 4 := Nat.div_le_div_right (by omega)
  omega

/-- It is never less than 125% of what's sent plus $250K. -/
theorem tiered_at_least_125 (out buffer : Nat) : out * 5 / 4 + 250000 ≤ tiered out buffer := by
  unfold tiered; omega

/-- The Pacers' Siakam trade (Jan 2024, buffer $7.5M): $30,722,116 out allowed $38,652,645 back. -/
theorem siakam_example : tiered 30722116 7500000 = 38652645 := by decide

/-! ## The aprons -/

/-- A team already over the first apron can't add salary in a trade: if the deal
    passes salary matching, it ends with no more salary than it started with.
    (`hout`: a team can't send out more salary than it has.) -/
theorem over_apron1_cannot_add_salary (S : Season) (s : Side)
    (hcap : S.cap + S.roomCushion ≤ S.apron1) (hover : S.apron1 < s.before) (hout : s.out ≤ s.before)
    (hmin : s.innM = s.inn) (hm : s.matchOK S = true) : s.after ≤ s.before := by
  have h1 : s.overApron1 S = true := by simp [overApron1, hover]
  have hm' := hm
  simp only [matchOK, absorbs, allowance, h1, ite_true, Bool.or_eq_true, decide_eq_true_eq, hmin] at hm'
  unfold after at hm' ⊢
  omega

/-- **No matched trade can push a team over its hard cap.** If a team starts at or under a
    hard cap set at either apron, any deal that passes salary matching ends at or under it,
    unless the team takes in minimum contracts (`hmin`), which come in without matching.
    Crossing the first apron switches the team to 100% matching, so it can't take back
    more than it sends. -/
theorem hard_cap_never_crossed (S : Season) (s : Side) (line : Nat)
    (hcap : S.cap + S.roomCushion ≤ S.apron1) (hline : S.apron1 ≤ line)
    (hstart : s.before ≤ line) (hout : s.out ≤ s.before) (hmin : s.innM = s.inn)
    (hm : s.matchOK S = true) : s.after ≤ line := by
  by_cases h : s.after ≤ S.apron1
  · omega
  · have h1 : s.overApron1 S = true := by simp [overApron1]; omega
    have hm' := hm
    simp only [matchOK, absorbs, allowance, h1, ite_true, Bool.or_eq_true, decide_eq_true_eq, hmin] at hm'
    unfold after at h hm' ⊢
    omega

/-- So unless minimum contracts are coming in, the hard-cap check is redundant for trades:
    for a hard-capped team that starts under its line, a side is legal exactly when it
    passes salary matching and the aggregation rule. -/
theorem hard_cap_check_redundant (S : Season) (s : Side) (line : Nat)
    (hcap : S.cap + S.roomCushion ≤ S.apron1) (hline : S.apron1 ≤ line)
    (hstart : s.before ≤ line) (hout : s.out ≤ s.before) (hmin : s.innM = s.inn) (hc : s.hardCap = some line) :
    s.legal S = (s.matchOK S && s.aggOK S) := by
  cases hm : s.matchOK S
  · simp [Side.legal, hm]
  · have := hard_cap_never_crossed S s line hcap hline hstart hout hmin hm
    simp [Side.legal, hm, hardCapOK, hc, this]

/-- **Two teams over the first apron can only trade if the salaries match to the dollar**
    (apart from minimum contracts, which need no matching). Each may take back at most what
    it sends, so in a two-team deal each side's outgoing salary bounds the other's. -/
theorem over_apron_trades_match_exactly (S : Season) (a b : Side)
    (hcap : S.cap + S.roomCushion ≤ S.apron1) (ha : S.apron1 < a.before) (hb : S.apron1 < b.before)
    (hab : a.inn = b.out) (hba : b.inn = a.out)
    (hao : a.out ≤ a.before) (hbo : b.out ≤ b.before)
    (hma : a.innM = a.inn) (hmb : b.innM = b.inn)
    (ma : a.matchOK S = true) (mb : b.matchOK S = true) : a.out = b.out := by
  have h1a : a.overApron1 S = true := by simp [overApron1, ha]
  have h1b : b.overApron1 S = true := by simp [overApron1, hb]
  simp only [matchOK, absorbs, allowance, h1a, h1b, ite_true, Bool.or_eq_true, decide_eq_true_eq] at ma mb
  unfold after at ma mb
  rw [hma] at ma; rw [hmb] at mb
  omega

/-- A team that would end a trade above the second apron can't combine salaries: if it sends
    two or more players and some incoming player needs two outgoing salaries, the trade fails. -/
theorem apron2_no_aggregation (S : Season) (s : Side)
    (h : S.apron2 < s.after) (hn : 2 ≤ s.nOut) (hfit : s.fitsAlone S = false) : s.legal S = false := by
  have h2 : s.overApron2 S = true := by simp [overApron2, h]
  simp [Side.legal, aggOK, h2, hfit]
  omega

/-- The 2026-27 numbers satisfy the theorems' assumptions. -/
theorem season2026_ordered : season2026.cap + season2026.roomCushion ≤ season2026.apron1 := by decide

end CapLab
