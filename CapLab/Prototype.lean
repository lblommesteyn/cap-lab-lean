import CapLab.Theorems
import CapLab.Examples

/-!
# Prototypes: trade certificates and league-state updates

Two early sketches of the next milestones the audits suggested. Neither is used by the
website yet, and neither changes what `legal` means.

1. **Certificates.** Deciding salary matching by search (`matchable`) is exponential in the
   number of players. A certificate is the plan itself: a group label for every player, as
   the website already reports in `perTeam.groups`. Checking a plan is one pass
   (`checkPlan`), and `checkPlan_sound` proves a checked plan means matching is possible. So
   a trade can carry its own proof, and Lean can check a search it didn't do.

2. **State updates.** `Books.apply` moves the players and updates both payrolls, and newly
   acquired players can't be aggregated for two months (6(j)(4)(i)). A sequence of trades is
   legal when each one is legal on the books the previous ones produced (`legalSeq`).
   Not yet modelled: exceptions created and used (TPEs), hard caps a trade triggers,
   roster limits, cash, draft picks.
-/

namespace CapLab
open CapLab.Data

/-! ## 1. Certificates -/

/-- A matching plan for one team: a label for each outgoing player (a group, or
    `groupCount` = unused) and for each incoming player (a group, or `groupCount` = the
    minimum-salary exception). -/
structure Plan where
  og : List Nat
  ig : List Nat
  deriving Repr

/-- Check one plan. No search: one pass over the players and groups. -/
def checkPlan (r : MatchRules) (outs : List Out) (ins : List In) (p : Plan) : Bool :=
  decide (p.og.length = outs.length) && p.og.all (fun x => decide (x ≤ groupCount outs ins)) &&
  decide (p.ig.length = ins.length) && p.ig.all (fun x => decide (x ≤ groupCount outs ins)) &&
  planOK r outs ins (groupCount outs ins) p.og p.ig

/-- **A checked certificate is a proof.** If the plan checks, salary matching is possible
    in the sense of the specification `Matchable`. -/
theorem checkPlan_sound {r : MatchRules} {outs : List Out} {ins : List In} {p : Plan}
    (h : checkPlan r outs ins p = true) : Matchable r outs ins := by
  simp only [checkPlan, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨p.og, p.ig, h1, h2, h3, h4, h5⟩

/-- And so the search would have found one too. -/
theorem checkPlan_matchable {r : MatchRules} {outs : List Out} {ins : List In} {p : Plan}
    (h : checkPlan r outs ins p = true) : matchable r outs ins = true :=
  (matchable_iff r outs ins).mpr (checkPlan_sound h)

/-- A whole trade's certificate: one plan per team. Every team in the trade either absorbs
    its incoming salary in cap room or has a plan that passes every restriction (`rules3`). -/
def checkTradeCert (S : Season) (B : Books) (today : Nat) (t : Trade) (cert : Team → Plan) : Bool :=
  (teams t).all fun tm =>
    let s := side S B today t tm
    s.absorbs S || checkPlan (s.rules3 S) s.outs s.ins (cert tm)

theorem checkTradeCert_sound {S : Season} {B : Books} {today : Nat} {t : Trade} {cert : Team → Plan}
    (h : checkTradeCert S B today t cert = true) :
    ∀ tm ∈ teams t, (side S B today t tm).absorbs S = true ∨
      Matchable ((side S B today t tm).rules3 S) (side S B today t tm).outs (side S B today t tm).ins := by
  intro tm hm
  simp only [checkTradeCert, List.all_eq_true, Bool.or_eq_true] at h
  rcases h tm hm with h | h
  · exact Or.inl h
  · exact Or.inr (checkPlan_sound h)

/-- The Atlanta split (Examples.lean) with its certificate, as the website reports it:
    Daniels covers Randle (group 0), Finney-Smith covers Mann (group 1). The check is a
    single pass, not a search. -/
def atlantaCert : Team → Plan
  | _ => ⟨[0, 1], [0, 1]⟩

theorem atlanta_certificate_checks :
    checkTradeCert season2026 books today atlantaSplit atlantaCert = true := by decide

/-- A wrong certificate is rejected: Daniels and Finney-Smith pooled in one group can't
    cover Randle and Mann. -/
theorem atlanta_pooled_certificate_fails :
    checkPlan ((side season2026 books today atlantaSplit .ATL).rules3 season2026)
      (side season2026 books today atlantaSplit .ATL).outs
      (side season2026 books today atlantaSplit .ATL).ins ⟨[0, 0], [0, 0]⟩ = false := by decide

/-! ## 2. League-state updates -/

/-- `yyyymmdd` plus `k` months (same day of month; day 31 etc. is clamped by the comparison
    only, which is enough for "not before this date"). -/
def addMonths (d k : Nat) : Nat :=
  let y := d / 10000; let m := d / 100 % 100; let day := d % 100
  let m' := m - 1 + k
  (y + m' / 12) * 10000 + (m' % 12 + 1) * 100 + day

/-- The books after a trade on `today`: players change teams, payrolls move by what each
    team sends and gets, and a player acquired by trade can't be aggregated for two months
    (6(j)(4)(i)). -/
def Books.apply (B : Books) (today : Nat) (t : Trade) : Books :=
  { B with
    roster := fun tm =>
      (B.roster tm).filter (fun p => !(sends t tm).contains p) ++
        (gets t tm).map fun p => { p with team := tm, aloneUntil := addMonths today 2 }
    payroll := fun tm => B.payroll tm - ((sends t tm).map (·.salary)).sum + ((gets t tm).map (·.salary)).sum
    apronPayroll := fun tm =>
      B.apronPayroll tm - ((sends t tm).map (·.salary)).sum + ((gets t tm).map (·.salary)).sum }

/-- The new payroll is exactly the "after" figure the rules checked. -/
theorem apply_payroll (S : Season) (B : Books) (today : Nat) (t : Trade) (tm : Team) :
    (B.apply today t).payroll tm = (side S B today t tm).after := rfl

theorem apply_apronPayroll (S : Season) (B : Books) (today : Nat) (t : Trade) (tm : Team) :
    (B.apply today t).apronPayroll tm = (side S B today t tm).afterApron := rfl

/-- A hard cap the rules enforced on a trade still holds on the books it produces. -/
theorem apply_respects_hard_cap {S : Season} {B : Books} {today : Nat} {t : Trade} {tm : Team} {line : Nat}
    (hc : B.hardCap tm = some line) (hok : (side S B today t tm).hardCapOK = true) :
    (B.apply today t).apronPayroll tm ≤ line := by
  rw [apply_apronPayroll S]
  simp only [Side.hardCapOK, side, hc] at hok
  simpa [side, Side.afterApron] using of_decide_eq_true hok

/-- A sequence of trades, each on its own date, each legal on the books the earlier ones left. -/
def legalSeq (S : Season) : Books → List (Nat × Trade) → Bool
  | _, [] => true
  | B, (d, t) :: rest => legal S B d t && legalSeq S (B.apply d t) rest

/-- Dallas sends Kyrie Irving to Atlanta for CJ McCollum and Lu Dort. -/
def dallasGetsPair : Trade := [⟨kyrieIrving, .ATL⟩, ⟨cJMcCollum, .DAL⟩, ⟨luguentzDort, .DAL⟩]

/-- Then Dallas sends the pair to the Clippers for Darius Garland. Garland's salary needs
    both of theirs combined, and players acquired by trade can't be aggregated for two months
    (6(j)(4)(i)). The records are Dallas's, as the books after the first trade hold them. -/
def pairToClippers (B : Books) : Trade :=
  ((B.roster .DAL).filter (fun p => p.id == cJMcCollum.id || p.id == luguentzDort.id)).map (⟨·, .LAC⟩) ++
    [⟨dariusGarland, .DAL⟩]

theorem dallas_gets_pair_legal : legal season2026 books today dallasGetsPair = true := by decide +kernel

/-- The next day, Dallas can't flip the pair: the second trade breaks the aggregation rule. -/
theorem dallas_cannot_flip_next_day :
    (problems season2026 (books.apply today dallasGetsPair) (today + 1)
      (pairToClippers (books.apply today dallasGetsPair))).any
      (fun x => match x with | .cannotCombine _ _ => true | _ => false) = true ∧
    legalSeq season2026 books [(today, dallasGetsPair),
      (today + 1, pairToClippers (books.apply today dallasGetsPair))] = false := by
  decide +kernel

/-- Two months later (Feb 9, before the deadline) the same second trade is legal. -/
theorem dallas_can_flip_after_two_months :
    legalSeq season2026 books [(today, dallasGetsPair),
      (20270209, pairToClippers (books.apply today dallasGetsPair))] = true := by
  decide +kernel

end CapLab
