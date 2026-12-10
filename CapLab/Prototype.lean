import CapLab.Theorems
import CapLab.Examples

/-!
# Prototypes: trade certificates and league-state updates

Two early sketches of the next milestones the audits suggested. Neither changes what
`legal` means. Certificates are now checked against the website's engine (pinned copy in
`site/`): `CertCheck.lean` checks the plans that engine reports for the exported cross-check
trades, and `legal_iff_cert` proves a checked certificate is the same as `legal`.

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

/-! ### From a checked certificate to `legal`

A certificate is checked against the strictest rules (`rules3`), but `matchProblems` asks the
search four times, adding one restriction at a time. The missing step is monotonicity: a plan
that passes every restriction also passes with fewer of them. -/

/-- `r'` is no stricter than `r`: the same allowance, and every limit `r'` applies, `r`
    applies too. -/
structure MatchRules.Weaker (r' r : MatchRules) : Prop where
  allow   : r'.allow = r.allow
  aggBan  : r'.aggBan = true → r.aggBan = true
  noagg   : r'.noagg = true → r.noagg = true
  minRule : r'.minRule = true → r.minRule = true

/-- The shape of `groupOK`, with every test a free Boolean: turning a limit off (`c ≤ b`)
    never turns a pass into a fail. Checked over all 8,192 cases. -/
theorem groupOK_shape : ∀ (p q l x y1 y2 y3 b1 b2 b3 c1 c2 c3 : Bool),
    (c1 = true → b1 = true) → (c2 = true → b2 = true) → (c3 = true → b3 = true) →
    (p || (q && (l || (!b1 && !(b2 && x) && !(b3 && y1 && y2 && y3))))) = true →
    (p || (q && (l || (!c1 && !(c2 && x) && !(c3 && y1 && y2 && y3))))) = true := by
  decide

/-- **A group that passes stricter limits passes weaker ones.** -/
theorem groupOK_weaken {r r' : MatchRules} (hw : r'.Weaker r) (O : List Out) (I : List Nat)
    (h : groupOK r O I = true) : groupOK r' O I = true := by
  unfold groupOK at *
  rw [hw.allow]
  exact groupOK_shape _ _ _ _ _ _ _ _ _ _ _ _ _ hw.aggBan hw.noagg hw.minRule h

theorem planOK_weaken {r r' : MatchRules} (hw : r'.Weaker r) {outs : List Out} {ins : List In}
    {G : Nat} {og ig : List Nat} (h : planOK r outs ins G og ig = true) : planOK r' outs ins G og ig = true := by
  simp only [planOK, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨fun g hg => groupOK_weaken hw _ _ (h.1 g hg), h.2⟩

theorem matchable_weaken {r r' : MatchRules} (hw : r'.Weaker r) {outs : List Out} {ins : List In}
    (h : Matchable r outs ins) : Matchable r' outs ins := by
  obtain ⟨og, ig, h1, h2, h3, h4, h5⟩ := h
  exact ⟨og, ig, h1, h2, h3, h4, planOK_weaken hw h5⟩

/-- Each earlier stage of `matchProblems` is weaker than `rules3`. -/
theorem rules0_weaker (S : Season) (s : Side) : (s.rules0 S).Weaker (s.rules3 S) :=
  ⟨rfl, by simp [Side.rules0], by simp [Side.rules0], by simp [Side.rules0]⟩
theorem rules1_weaker (S : Season) (s : Side) : (s.rules1 S).Weaker (s.rules3 S) :=
  ⟨rfl, by simp [Side.rules1, Side.rules3, Side.rules2], by simp [Side.rules1], by simp [Side.rules1]⟩
theorem rules2_weaker (S : Season) (s : Side) : (s.rules2 S).Weaker (s.rules3 S) :=
  ⟨rfl, by simp [Side.rules2, Side.rules3], by simp [Side.rules2, Side.rules3], by simp [Side.rules2, Side.rules1]⟩

/-- A side that absorbs into room, or has a plan passing every restriction, has no
    salary-matching problem. -/
theorem matchProblems_of_cert {S : Season} {tm : Team} {s : Side}
    (h : s.absorbs S = true ∨ Matchable (s.rules3 S) s.outs s.ins) : matchProblems S tm s = [] := by
  unfold matchProblems
  rcases h with h | h
  · simp [h]
  · have m3 := (matchable_iff _ _ _).mpr h
    have m2 := (matchable_iff _ _ _).mpr (matchable_weaken (rules2_weaker S s) h)
    have m1 := (matchable_iff _ _ _).mpr (matchable_weaken (rules1_weaker S s) h)
    have m0 := (matchable_iff _ _ _).mpr (matchable_weaken (rules0_weaker S s) h)
    simp [m0, m1, m2, m3]

/-- The recently-acquired limit only reads players who carry it. -/
theorem groupOK_noagg_free (r : MatchRules) {O : List Out} (I : List Nat)
    (hO : ∀ o ∈ O, o.noagg = false) (b : Bool) : groupOK { r with noagg := b } O I = groupOK r O I := by
  have : O.any (·.noagg) = false := by simpa using hO
  simp only [groupOK, this, Bool.and_false]

theorem matchable_noagg_free {r : MatchRules} {outs : List Out} {ins : List In}
    (hO : ∀ o ∈ outs, o.noagg = false) (b : Bool) (h : Matchable r outs ins) :
    Matchable { r with noagg := b } outs ins := by
  obtain ⟨og, ig, h1, h2, h3, h4, h5⟩ := h
  refine ⟨og, ig, h1, h2, h3, h4, ?_⟩
  simp only [planOK, Bool.and_eq_true, List.all_eq_true] at h5 ⊢
  exact ⟨fun g hg => by
    rw [groupOK_noagg_free _ _ (fun o ho => hO o (mem_members _ _ _ _ ho))]; exact h5.1 g hg, h5.2⟩

/-- A side with no salary-matching problem that doesn't absorb into room passes the last
    stage, `rules3`. (If the third stage fails with no recently acquired player, it reports
    nothing; but then it can't fail, since without such a player it is the second stage.) -/
theorem matchable3_of_nil {S : Season} {tm : Team} {s : Side} (h : matchProblems S tm s = [])
    (ha : s.absorbs S = false) : matchable (s.rules3 S) s.outs s.ins = true := by
  unfold matchProblems at h
  simp only [ha] at h
  cases e0 : matchable (s.rules0 S) s.outs s.ins
  · simp [e0] at h
  cases e1 : matchable (s.rules1 S) s.outs s.ins
  · simp [e0, e1] at h
  cases e2 : matchable (s.rules2 S) s.outs s.ins
  · simp [e0, e1, e2] at h
    have h2 := (matchable_iff _ _ _).mpr
      (matchable_noagg_free (fun o ho => by simpa using h o ho) true ((matchable_iff _ _ _).mp e1))
    exact absurd h2 (by
      rw [show ({ s.rules1 S with noagg := true } : MatchRules) = s.rules2 S from rfl, e2]; simp)
  cases e3 : matchable (s.rules3 S) s.outs s.ins
  · simp [e0, e1, e2, e3] at h
  rfl

/-- Every rule other than salary matching: hard caps, payroll, dates, the players
    themselves and the calendar. Each is a direct check, no search. -/
def otherProblems (S : Season) (B : Books) (today : Nat) (t : Trade) : List Problem :=
  ((teams t).flatMap fun tm =>
    let s := side S B today t tm
    (if s.hardCapOK then [] else [.hardCap tm]) ++
    (if decide (s.out ≤ s.before) && decide (s.out ≤ s.beforeApron) then [] else [.sendsMoreThanPayroll tm])) ++
  dateProblems S B today t ++ moveProblems B t ++ seasonProblems S today

/-- **The bridge: a checked certificate makes a trade legal.** If every team's plan checks
    (or the team absorbs into room) and no other rule is broken, the trade is legal. Legality
    then rests on one pass over each plan, not on the matching search. -/
theorem legal_of_cert {S : Season} {B : Books} {today : Nat} {t : Trade} {cert : Team → Plan}
    (hc : checkTradeCert S B today t cert = true) (ho : otherProblems S B today t = []) :
    legal S B today t = true := by
  have hm := checkTradeCert_sound hc
  rw [legal_iff_no_problems, List.eq_nil_iff_forall_not_mem]
  intro x hx
  have hx' : x ∈ otherProblems S B today t := by
    simp only [problems, capProblems, sideProblems, List.mem_append, List.mem_flatMap] at hx
    simp only [otherProblems, List.mem_append, List.mem_flatMap]
    rcases hx with ((⟨tm, htm, (h | h) | h⟩ | h) | h) | h
    · rw [matchProblems_of_cert (hm tm htm)] at h; simp at h
    · exact Or.inl (Or.inl (Or.inl ⟨tm, htm, Or.inl h⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨tm, htm, Or.inr h⟩))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [ho] at hx'; simp at hx'

/-- **And every legal trade has a certificate.** Every team either absorbs into room or
    passes all four stages of `matchProblems`, so a plan for `rules3` exists. -/
theorem cert_of_legal {S : Season} {B : Books} {today : Nat} {t : Trade}
    (h : legal S B today t = true) :
    (∃ cert : Team → Plan, checkTradeCert S B today t cert = true) ∧ otherProblems S B today t = [] := by
  rw [legal_iff_no_problems, List.eq_nil_iff_forall_not_mem] at h
  have hside : ∀ tm ∈ teams t, matchProblems S tm (side S B today t tm) = [] := by
    intro tm htm
    rw [List.eq_nil_iff_forall_not_mem]
    intro x hx
    exact h x (by
      simp only [problems, capProblems, sideProblems, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inl (Or.inl ⟨tm, htm, Or.inl (Or.inl hx)⟩)))
  have hplan : ∀ tm, ∃ p : Plan, tm ∈ teams t →
      ((side S B today t tm).absorbs S || checkPlan ((side S B today t tm).rules3 S)
        (side S B today t tm).outs (side S B today t tm).ins p) = true := by
    intro tm
    by_cases htm : tm ∈ teams t
    · have h0 := hside tm htm
      unfold matchProblems at h0
      by_cases ha : (side S B today t tm).absorbs S = true
      · exact ⟨⟨[], []⟩, fun _ => by simp [ha]⟩
      · have m3 := matchable3_of_nil h0 (by simpa using ha)
        obtain ⟨og, ig, h1, h2, h3, h4, h5⟩ := (matchable_iff _ _ _).mp m3
        refine ⟨⟨og, ig⟩, fun _ => ?_⟩
        simp only [checkPlan, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact Or.inr ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    · exact ⟨⟨[], []⟩, fun h' => absurd h' htm⟩
  refine ⟨⟨fun tm => Classical.choose (hplan tm), ?_⟩, ?_⟩
  · simp only [checkTradeCert, List.all_eq_true]
    intro tm htm
    exact Classical.choose_spec (hplan tm) htm
  · rw [List.eq_nil_iff_forall_not_mem]
    intro x hx
    simp only [otherProblems, List.mem_append, List.mem_flatMap] at hx
    apply h x
    simp only [problems, capProblems, sideProblems, List.mem_append, List.mem_flatMap]
    rcases hx with ((⟨tm, htm, h' | h'⟩ | h') | h') | h'
    · exact Or.inl (Or.inl (Or.inl ⟨tm, htm, Or.inl (Or.inr h')⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨tm, htm, Or.inr h'⟩))
    · exact Or.inl (Or.inl (Or.inr h'))
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'

/-- So a trade is legal exactly when it has a checked certificate and breaks no other rule. -/
theorem legal_iff_cert (S : Season) (B : Books) (today : Nat) (t : Trade) :
    legal S B today t = true ↔
      (∃ cert : Team → Plan, checkTradeCert S B today t cert = true) ∧ otherProblems S B today t = [] :=
  ⟨cert_of_legal, fun ⟨⟨_, hc⟩, ho⟩ => legal_of_cert hc ho⟩

/-- The Brooklyn split (Examples.lean) with its certificate, as the website reports it:
    Mann covers McCollum (group 0), Brown covers Dort (group 1). The check is a
    single pass, not a search. -/
def brooklynCert : Team → Plan
  | _ => ⟨[0, 1], [0, 1]⟩

theorem brooklyn_certificate_checks :
    checkTradeCert season2026 books today brooklynSplit brooklynCert = true := by decide

/-- A wrong certificate is rejected: Daniels and Finney-Smith pooled in one group can't
    cover Randle and Mann. -/
theorem brooklyn_pooled_certificate_fails :
    checkPlan ((side season2026 books today brooklynSplit .BKN).rules3 season2026)
      (side season2026 books today brooklynSplit .BKN).outs
      (side season2026 books today brooklynSplit .BKN).ins ⟨[0, 0], [0, 0]⟩ = false := by decide

/-! ## 2. League-state updates -/

/-- `yyyymmdd` plus `k` months (same day of month; day 31 etc. is clamped by the comparison
    only, which is enough for "not before this date"). -/
def addMonths (d k : Nat) : Nat :=
  let y := d / 10000; let m := d / 100 % 100; let day := d % 100
  let m' := m - 1 + k
  (y + m' / 12) * 10000 + (m' % 12 + 1) * 100 + day

/-- The books after a trade on `today`: players change teams, payrolls move by what each
    team sends and gets (apron payroll counting each player's unlikely incentives), and a player acquired by trade can't be aggregated for two months
    (6(j)(4)(i)). -/
def Books.apply (B : Books) (today : Nat) (t : Trade) : Books :=
  { B with
    roster := fun tm =>
      (B.roster tm).filter (fun p => !(sends t tm).contains p) ++
        (gets t tm).map fun p => { p with team := tm, aloneUntil := addMonths today 2 }
    payroll := fun tm => B.payroll tm - ((sends t tm).map (·.salary)).sum + ((gets t tm).map (·.salary)).sum
    apronPayroll := fun tm =>
      B.apronPayroll tm - ((sends t tm).map (fun p => p.salary + p.unlikely)).sum
        + ((gets t tm).map (fun p => p.salary + p.unlikely)).sum }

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

/-! ### Hard caps a trade triggers (2(e)), carried forward

A plan's groups set what it triggers: a group that combines two or more salaries hard-caps the team
at the second apron; a group that takes back more than 100% + $250K (the expanded exception)
hard-caps it at the first apron. When several plans work, the team uses the mildest one (as the
website does). Cap room triggers nothing. Within the trade itself these caps already hold
(aggregation needs the team under the second apron after it, the expanded exception under the
first), so what matters is carrying them into later trades. -/

/-- 0 = no hard cap, 1 = second apron, 2 = first apron (stricter). -/
def planSeverity (outs : List Out) (ins : List In) (G : Nat) (og ig : List Nat) : Nat :=
  (List.range G).foldl (fun acc g =>
    let O := members outs og g
    let I := members ins ig g
    if I.isEmpty then acc
    else max acc (if decide ((O.map (·.salary)).sum + 250000 < (I.map (·.salary)).sum) then 2
                  else if decide (2 ≤ O.length) then 1 else 0)) 0

/-- The mildest trigger over every valid plan (3 = no valid plan). -/
def mildestTrigger (r : MatchRules) (outs : List Out) (ins : List In) : Nat :=
  let G := groupCount outs ins
  ((labelings outs.length (G + 1)).flatMap fun og =>
    (labelings ins.length (G + 1)).filterMap fun ig =>
      if planOK r outs ins G og ig then some (planSeverity outs ins G og ig) else none).foldl min 3

def sideTrigger (S : Season) (s : Side) : Nat :=
  if s.absorbs S then 0 else
    let m := mildestTrigger (s.rules3 S) s.outs s.ins
    if m = 3 then 0 else m

/-- A team's hard cap after a trade: the stricter of the one it had and the one it triggered. -/
def capAfter (S : Season) (had : Option Nat) (sev : Nat) : Option Nat :=
  let new := if sev = 2 then some S.apron1 else if sev = 1 then some S.apron2 else none
  match had, new with
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, n => n

/-- `Books.apply` plus the hard caps the trade triggers, for every team in it. -/
def Books.step (S : Season) (B : Books) (today : Nat) (t : Trade) : Books :=
  { B.apply today t with
    hardCap := fun tm => if (teams t).contains tm then capAfter S (B.hardCap tm) (sideTrigger S (side S B today t tm)) else B.hardCap tm }

theorem capAfter_some (S : Season) (line sev : Nat) :
    ∃ l', capAfter S (some line) sev = some l' ∧ l' ≤ line := by
  unfold capAfter
  by_cases h2 : sev = 2
  · exact ⟨min line S.apron1, by simp [h2], Nat.min_le_left _ _⟩
  · by_cases h1 : sev = 1
    · exact ⟨min line S.apron2, by simp [h1], Nat.min_le_left _ _⟩
    · exact ⟨line, by simp [h1, h2], Nat.le_refl _⟩

/-- A hard cap is never loosened by a trade: whatever a team had, it still has, or a stricter one. -/
theorem step_keeps_hard_cap (S : Season) (B : Books) (today : Nat) (t : Trade) (tm : Team) (line : Nat)
    (h : B.hardCap tm = some line) : ∃ l', (B.step S today t).hardCap tm = some l' ∧ l' ≤ line := by
  simp only [Books.step]
  split
  · rw [h]; exact capAfter_some S line _
  · exact ⟨line, h, Nat.le_refl _⟩

/-- A sequence of trades, each legal on the books the earlier ones left (hard caps they
    triggered included), in date order: each trade is on or after the one before it. -/
def legalSeq (S : Season) : Books → List (Nat × Trade) → Bool
  | _, [] => true
  | B, [(d, t)] => legal S B d t
  | B, (d, t) :: (d', t') :: rest => legal S B d t && decide (d ≤ d') && legalSeq S (B.step S d t) ((d', t') :: rest)

/-- Each date is on or after the one before it. -/
def datesInOrder : List Nat → Bool
  | a :: b :: rest => decide (a ≤ b) && datesInOrder (b :: rest)
  | _ => true

/-- A legal sequence is in date order. -/
theorem legalSeq_ordered (S : Season) : ∀ (B : Books) (l : List (Nat × Trade)),
    legalSeq S B l = true → datesInOrder (l.map Prod.fst) = true
  | _, [] => fun _ => rfl
  | _, [_] => fun _ => rfl
  | B, (d, t) :: (d', t') :: rest => fun h => by
    simp only [legalSeq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hd⟩, hr⟩ := h
    have := legalSeq_ordered S (B.step S d t) ((d', t') :: rest) hr
    simp only [List.map_cons] at this ⊢
    simp only [datesInOrder, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hd, this⟩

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

/-- A sequence out of date order is rejected, even when each trade is legal on its own. -/
theorem dallas_out_of_order_rejected :
    legalSeq season2026 books [(today + 1, dallasGetsPair),
      (today, pairToClippers (books.apply (today + 1) dallasGetsPair))] = false := by
  decide +kernel

/-- Denver's five-salary deal combines salaries, so Denver is hard-capped at the second apron
    from then on (2(e)); later trades are checked against it. -/
theorem denver_hard_capped_after_combining :
    (books.step season2026 today denverGetsUnder).hardCap .DEN = some season2026.apron2 := by
  decide +kernel

/-- The Brooklyn split takes back more than 100% + $250K in one group (Brown for Dort), the
    expanded exception, so Brooklyn is hard-capped at the first apron from then on. -/
theorem brooklyn_hard_capped_after_split :
    (books.step season2026 today brooklynSplit).hardCap .BKN = some season2026.apron1 := by
  decide +kernel

end CapLab
