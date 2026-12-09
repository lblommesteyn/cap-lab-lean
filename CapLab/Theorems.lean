import CapLab.Rules
/-
  Theorems about the trade rules. Lean checks every proof; none are assumed.
-/
namespace CapLab
open Side

/-! ## The matching cliffs

The salary-matching rule is not monotone. Sending one more dollar can *lower*
how much a team is allowed to take back. -/

/-- At $9.1M sent you may take back $18,450,000; one dollar more and only $18,200,001. -/
theorem cliff_at_9_1M : tiered 9100000 = 18450000 ∧ tiered 9100001 = 18200001 := by decide

/-- At $35.2M sent you may take back $44,300,000; one dollar more and only $44,250,001. -/
theorem cliff_at_35_2M : tiered 35200000 = 44300000 ∧ tiered 35200001 = 44250001 := by decide

/-- So "send more salary, take back more" is false. -/
theorem matching_not_monotone : ∃ a b, a < b ∧ tiered b < tiered a :=
  ⟨9100000, 9100001, by decide, by decide⟩

/-- Within the middle tier, every extra dollar sent buys exactly one more dollar back. -/
theorem middle_tier_dollar_for_dollar (out : Nat) (h1 : 9100000 < out) (h2 : out ≤ 35200000) :
    tiered out = out + 9100000 := by
  have h0 : ¬ out ≤ 9100000 := by omega
  simp [tiered, h0, h2]

/-! ## The aprons -/

/-- A team already over the first apron can't add salary in a trade: if the deal
    passes salary matching, it ends with no more salary than it started with.
    (`hout`: a team can't send out more salary than it has.) -/
theorem over_apron1_cannot_add_salary (S : Season) (s : Side)
    (hcap : S.cap ≤ S.apron1) (hover : S.apron1 < s.before) (hout : s.out ≤ s.before)
    (hm : s.matchOK S = true) : s.after ≤ s.before := by
  have h1 : s.overApron1 S = true := by simp [overApron1, hover]
  have hm' := hm
  simp only [matchOK, absorbs, allowance, h1, ite_true, Bool.or_eq_true, decide_eq_true_eq] at hm'
  unfold after at hm' ⊢
  omega

/-- **No trade can push a team over its hard cap.** If a team starts at or under a
    hard cap set at either apron, any deal that passes salary matching ends at or
    under it. Crossing the first apron switches the team to 100% matching, so it
    can't take back more than it sends. The hard-cap check can never be the only
    reason a trade fails. -/
theorem hard_cap_never_crossed (S : Season) (s : Side) (line : Nat)
    (hcap : S.cap ≤ S.apron1) (hline : S.apron1 ≤ line)
    (hstart : s.before ≤ line) (hout : s.out ≤ s.before)
    (hm : s.matchOK S = true) : s.after ≤ line := by
  by_cases h : s.after ≤ S.apron1
  · omega
  · have h1 : s.overApron1 S = true := by simp [overApron1]; omega
    have hm' := hm
    simp only [matchOK, absorbs, allowance, h1, ite_true, Bool.or_eq_true, decide_eq_true_eq] at hm'
    unfold after at h hm' ⊢
    omega

/-- So for trades, the hard-cap check is redundant: for a hard-capped team that
    starts under its line, a side is legal exactly when it passes salary matching
    and the aggregation rule. -/
theorem hard_cap_check_redundant (S : Season) (s : Side) (line : Nat)
    (hcap : S.cap ≤ S.apron1) (hline : S.apron1 ≤ line)
    (hstart : s.before ≤ line) (hout : s.out ≤ s.before) (hc : s.hardCap = some line) :
    s.legal S = (s.matchOK S && s.aggOK S) := by
  cases hm : s.matchOK S
  · simp [Side.legal, hm]
  · have := hard_cap_never_crossed S s line hcap hline hstart hout hm
    simp [Side.legal, hm, hardCapOK, hc, this]

/-- **Two teams over the first apron can only trade if the salaries match to the dollar.**
    Each may take back at most what it sends, so in a two-team deal each side's
    outgoing salary bounds the other's. (`hout`: neither sends more than its payroll.) -/
theorem over_apron_trades_match_exactly (S : Season) (a b : Side)
    (hcap : S.cap ≤ S.apron1) (ha : S.apron1 < a.before) (hb : S.apron1 < b.before)
    (hab : a.inn = b.out) (hba : b.inn = a.out)
    (hao : a.out ≤ a.before) (hbo : b.out ≤ b.before)
    (ma : a.matchOK S = true) (mb : b.matchOK S = true) : a.out = b.out := by
  have h1a : a.overApron1 S = true := by simp [overApron1, ha]
  have h1b : b.overApron1 S = true := by simp [overApron1, hb]
  simp only [matchOK, absorbs, allowance, h1a, h1b, ite_true, Bool.or_eq_true, decide_eq_true_eq] at ma mb
  unfold after at ma mb
  omega

/-- A team that would end a trade above the second apron can only send one salary in it. -/
theorem apron2_no_aggregation (S : Season) (s : Side)
    (h : S.apron2 < s.after) (hn : 2 ≤ s.nOut) : s.legal S = false := by
  have h2 : s.overApron2 S = true := by simp [overApron2, h]
  simp [Side.legal, aggOK, h2]
  omega

/-- The 2026-27 numbers satisfy the theorems' assumptions. -/
theorem season2026_ordered : season2026.cap ≤ season2026.apron1 := by decide

end CapLab
