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
   `Books.step` adds what a trade triggers and uses: hard caps (combining salaries, the
   expanded exception, an exception that carries one, sending cash), existing traded player
   exceptions used up, cash sent and received, and picks changing hands. Not modelled: new
   exceptions a trade creates.
-/

namespace CapLab
open CapLab.Data

/-! ## 1. Certificates -/

/-- A matching plan for one team: a label for each outgoing player (a group, or
    `groupCount` = unused) and for each incoming player (a group, `groupCount` = the
    minimum-salary exception, or `groupCount + 1 + j` = existing exception `j`). -/
structure Plan where
  og : List Nat
  ig : List Nat
  deriving Repr

/-- Check one plan. No search: one pass over the players, groups and exceptions. -/
def checkPlan (r : MatchRules) (outs : List Out) (ins : List In) (p : Plan) : Bool :=
  decide (p.og.length = outs.length) && p.og.all (fun x => decide (x ≤ groupCount outs ins)) &&
  decide (p.ig.length = ins.length) && p.ig.all (fun x => decide (x ≤ groupCount outs ins + r.tpes.length)) &&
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
def checkTradeCert (S : Season) (B : Books) (today : Nat) (t : Trade) (cert : Team → Plan) (x : Extras := {}) : Bool :=
  (teams t x).all fun tm =>
    let s := side S B today t tm x
    s.absorbs S || checkPlan (s.rules3 S) s.outs s.ins (cert tm)

theorem checkTradeCert_sound {S : Season} {B : Books} {today : Nat} {t : Trade} {x : Extras} {cert : Team → Plan}
    (h : checkTradeCert S B today t cert x = true) :
    ∀ tm ∈ teams t x, (side S B today t tm x).absorbs S = true ∨
      Matchable ((side S B today t tm x).rules3 S) (side S B today t tm x).outs (side S B today t tm x).ins := by
  intro tm hm
  simp only [checkTradeCert, List.all_eq_true, Bool.or_eq_true] at h
  rcases h tm hm with h | h
  · exact Or.inl h
  · exact Or.inr (checkPlan_sound h)

/-! ### From a checked certificate to `legal`

A certificate is checked against the strictest rules (`rules3`), but `matchProblems` asks the
search four times, adding one restriction at a time. The missing step is monotonicity: a plan
that passes every restriction also passes with fewer of them. -/

/-- `r'` is no stricter than `r`: the same allowance and exceptions, and every limit `r'`
    applies, `r` applies too. -/
structure MatchRules.Weaker (r' r : MatchRules) : Prop where
  allow   : r'.allow = r.allow
  tpes    : r'.tpes = r.tpes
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
  rw [hw.tpes]
  exact ⟨⟨fun g hg => groupOK_weaken hw _ _ (h.1.1 g hg), h.1.2⟩, h.2⟩

theorem matchable_weaken {r r' : MatchRules} (hw : r'.Weaker r) {outs : List Out} {ins : List In}
    (h : Matchable r outs ins) : Matchable r' outs ins := by
  obtain ⟨og, ig, h1, h2, h3, h4, h5⟩ := h
  exact ⟨og, ig, h1, h2, h3, by rw [hw.tpes]; exact h4, planOK_weaken hw h5⟩

/-- Each earlier stage of `matchProblems` is weaker than `rules3`. -/
theorem rules0_weaker (S : Season) (s : Side) : (s.rules0 S).Weaker (s.rules3 S) :=
  ⟨rfl, rfl, by simp [Side.rules0], by simp [Side.rules0], by simp [Side.rules0]⟩
theorem rules1_weaker (S : Season) (s : Side) : (s.rules1 S).Weaker (s.rules3 S) :=
  ⟨rfl, rfl, by simp [Side.rules1, Side.rules3, Side.rules2], by simp [Side.rules1, Side.rules0], by simp [Side.rules1, Side.rules0]⟩
theorem rules2_weaker (S : Season) (s : Side) : (s.rules2 S).Weaker (s.rules3 S) :=
  ⟨rfl, rfl, by simp [Side.rules2, Side.rules3], by simp [Side.rules2, Side.rules3], by simp [Side.rules2, Side.rules1, Side.rules0]⟩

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
  exact ⟨⟨fun g hg => by
    rw [groupOK_noagg_free _ _ (fun o ho => hO o (mem_members _ _ _ _ ho))]; exact h5.1.1 g hg, h5.1.2⟩, h5.2⟩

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

/-- The cap rules other than salary matching, for one side: hard cap and payroll. -/
def sideOther (tm : Team) (s : Side) : List Problem :=
  (if s.hardCapOK then [] else [.hardCap tm]) ++
  (if decide (s.out ≤ s.before) && decide (s.out ≤ s.beforeApron) then [] else [.sendsMoreThanPayroll tm])

/-- Every rule other than salary matching: hard caps, payroll, cash, picks, dates, the players
    themselves and the calendar. Each is a direct check, no search. -/
def otherProblems (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras := {}) : List Problem :=
  ((teams t x).flatMap fun tm => sideOther tm (side S B today t tm x)) ++
  cashProblems S B today t x ++ pickProblems S B today t x ++
  dateProblems S B today t x ++ moveProblems B t x ++ seasonProblems S today

theorem sideProblems_eq (S : Season) (tm : Team) (s : Side) :
    sideProblems S tm s = matchProblems S tm s ++ sideOther tm s := by
  simp [sideProblems, sideOther, List.append_assoc]

/-- Every problem is a salary-matching problem of some team, or one of the others. -/
theorem mem_problems_split {S : Season} {B : Books} {today : Nat} {t : Trade} {x : Extras} {p : Problem} :
    p ∈ problems S B today t x ↔
      (∃ tm ∈ teams t x, p ∈ matchProblems S tm (side S B today t tm x)) ∨ p ∈ otherProblems S B today t x := by
  rw [mem_problems]
  simp only [otherProblems, capProblems, sideProblems_eq, List.mem_append, List.mem_flatMap, or_assoc]
  constructor
  · rintro (⟨tm, htm, h | h⟩ | h | h | h | h | h)
    · exact Or.inl ⟨tm, htm, h⟩
    · exact Or.inr (Or.inl ⟨tm, htm, h⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · rintro (⟨tm, htm, h⟩ | ⟨tm, htm, h⟩ | h | h | h | h | h)
    · exact Or.inl ⟨tm, htm, Or.inl h⟩
    · exact Or.inl ⟨tm, htm, Or.inr h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- **The bridge: a checked certificate makes a trade legal.** If every team's plan checks
    (or the team absorbs into room) and no other rule is broken, the trade is legal. Legality
    then rests on one pass over each plan, not on the matching search. -/
theorem legal_of_cert {S : Season} {B : Books} {today : Nat} {t : Trade} {x : Extras} {cert : Team → Plan}
    (hc : checkTradeCert S B today t cert x = true) (ho : otherProblems S B today t x = []) :
    legal S B today t x = true := by
  have hm := checkTradeCert_sound hc
  rw [legal_iff_no_problems S B today t x, List.eq_nil_iff_forall_not_mem]
  intro p hp
  rcases mem_problems_split.mp hp with ⟨tm, htm, h⟩ | h
  · rw [matchProblems_of_cert (hm tm htm)] at h; simp at h
  · rw [ho] at h; simp at h

/-- **And every legal trade has a certificate.** Every team either absorbs into room or
    passes all four stages of `matchProblems`, so a plan for `rules3` exists. -/
theorem cert_of_legal {S : Season} {B : Books} {today : Nat} {t : Trade} {x : Extras}
    (h : legal S B today t x = true) :
    (∃ cert : Team → Plan, checkTradeCert S B today t cert x = true) ∧ otherProblems S B today t x = [] := by
  rw [legal_iff_no_problems S B today t x, List.eq_nil_iff_forall_not_mem] at h
  have hside : ∀ tm ∈ teams t x, matchProblems S tm (side S B today t tm x) = [] := by
    intro tm htm
    rw [List.eq_nil_iff_forall_not_mem]
    intro p hp
    exact h p (mem_problems_split.mpr (Or.inl ⟨tm, htm, hp⟩))
  have hplan : ∀ tm, ∃ p : Plan, tm ∈ teams t x →
      ((side S B today t tm x).absorbs S || checkPlan ((side S B today t tm x).rules3 S)
        (side S B today t tm x).outs (side S B today t tm x).ins p) = true := by
    intro tm
    by_cases htm : tm ∈ teams t x
    · have h0 := hside tm htm
      by_cases ha : (side S B today t tm x).absorbs S = true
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
    intro p hp
    exact h p (mem_problems_split.mpr (Or.inr hp))

/-- So a trade is legal exactly when it has a checked certificate and breaks no other rule. -/
theorem legal_iff_cert (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras := {}) :
    legal S B today t x = true ↔
      (∃ cert : Team → Plan, checkTradeCert S B today t cert x = true) ∧ otherProblems S B today t x = [] :=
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

/-- Who holds a pick after it moves: the receiving team, under the protection the sender added
    (or the one it already carried); a team that gets its own pick back holds it outright. -/
def movePick (x : Extras) (sl : PickSlot) : PickSlot :=
  match x.picks.find? (·.pick == sl.pick) with
  | none => sl
  | some m =>
    { sl with
      holder := m.dest
      kind := if m.dest == sl.pick.orig then .own
        else match m.prot, sl.kind with
          | some q, _ => .prot q
          | none, .prot q => .prot q
          | none, _ => .owned }

/-- The books after a trade on `today`: players change teams, payrolls move by what each
    team sends and gets (apron payroll counting each player's unlikely incentives), a player
    acquired by trade can't be aggregated for two months (6(j)(4)(i)), cash sent and received
    is added to each team's total for the season, and picks change hands. -/
def Books.apply (B : Books) (today : Nat) (t : Trade) (x : Extras := {}) : Books :=
  { B with
    roster := fun tm =>
      (B.roster tm).filter (fun p => !(sends t tm).contains p) ++
        (gets t tm).map fun p => { p with team := tm, aloneUntil := addMonths today 2 }
    payroll := fun tm => B.payroll tm - ((sends t tm).map (·.salary)).sum + ((gets t tm).map (·.salary)).sum
    apronPayroll := fun tm =>
      B.apronPayroll tm - ((sends t tm).map (fun p => p.salary + p.unlikely)).sum
        + ((gets t tm).map (fun p => p.salary + p.unlikely)).sum
    cashSent := fun tm => B.cashSent tm + ((x.cash.filter (·.src == tm)).map (·.amount)).sum
    cashReceived := fun tm => B.cashReceived tm + ((x.cash.filter (·.dest == tm)).map (·.amount)).sum
    picks := B.picks.map (movePick x) }

/-- The new payroll is exactly the "after" figure the rules checked. -/
theorem apply_payroll (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras) (tm : Team) :
    (B.apply today t x).payroll tm = (side S B today t tm x).after := rfl

theorem apply_apronPayroll (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras) (tm : Team) :
    (B.apply today t x).apronPayroll tm = (side S B today t tm x).afterApron := rfl

/-- Cash a team sends is added to its total for the season, which the next trade's limit reads. -/
theorem apply_cashSent (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras) (tm : Team) :
    (B.apply today t x).cashSent tm = B.cashSent tm + (side S B today t tm x).cashOut := rfl

/-- A hard cap the rules enforced on a trade still holds on the books it produces. -/
theorem apply_respects_hard_cap {S : Season} {B : Books} {today : Nat} {t : Trade} {x : Extras} {tm : Team} {line : Nat}
    (hc : B.hardCap tm = some line) (hok : (side S B today t tm x).hardCapOK = true) :
    (B.apply today t x).apronPayroll tm ≤ line := by
  rw [apply_apronPayroll S]
  simp only [Side.hardCapOK, side, hc] at hok
  simpa [side, Side.afterApron] using of_decide_eq_true hok

/-! ### Hard caps a trade triggers (2(e)), and exceptions used, carried forward

A plan's groups set what it triggers: a group that combines two or more salaries hard-caps the
team at the second apron; a group that takes back more than 100% + $250K (the expanded
exception) hard-caps it at the first apron; an existing exception that carries a hard cap sets
that one. Sending cash hard-caps a team at the second apron. When several plans work, the team
uses the mildest one (as the website does), and the exceptions that plan uses are used up by
what they absorb (what's left of one stays available). Cap room triggers nothing. Within the
trade itself these caps already hold (aggregation needs the team under the second apron after
it, the expanded exception under the first, and an exception with a hard cap is usable only by a
team ending under it), so what matters is carrying them into later trades. -/

/-- The stricter of two hard caps (`none` = no hard cap). -/
def tighter : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- `a` is strictly milder than `b`. -/
def milder : Option Nat → Option Nat → Bool
  | none, some _ => true
  | some a, some b => decide (b < a)
  | _, _ => false

/-- The hard cap a plan triggers. `lines` = the hard cap each usable exception carries. -/
def planLine (S : Season) (lines : List (Option Nat)) (outs : List Out) (ins : List In) (G : Nat) (og ig : List Nat) : Option Nat :=
  let groups := (List.range G).foldl (fun acc g =>
    let O := members outs og g
    let I := members ins ig g
    if I.isEmpty then acc
    else tighter acc (tighter
      (if decide ((O.map (·.salary)).sum + 250000 < (I.map (·.salary)).sum) then some S.apron1 else none)
      (if decide (2 ≤ O.length) then some S.apron2 else none))) none
  (List.range lines.length).foldl (fun acc j =>
    if (members ins ig (G + 1 + j)).isEmpty then acc else tighter acc (lines.getD j none)) groups

/-- The first valid plan with the mildest hard cap, and that hard cap (`none` if no plan is valid). -/
def mildestPlan (S : Season) (r : MatchRules) (lines : List (Option Nat)) (outs : List Out) (ins : List In) :
    Option (Plan × Option Nat) :=
  let G := groupCount outs ins
  ((labelings outs.length (G + 1)).flatMap fun og =>
    (labelings ins.length (G + r.tpes.length + 1)).filterMap fun ig =>
      if planOK r outs ins G og ig then some ((⟨og, ig⟩ : Plan), planLine S lines outs ins G og ig) else none).foldl
    (fun best p => match best with
      | none => some p
      | some b => if milder p.2 b.2 then some p else best) none

/-- The plan a side uses (none when it absorbs into cap room or has no valid plan). -/
def sidePlan (S : Season) (s : Side) : Option (Plan × Option Nat) :=
  if s.absorbs S then none else mildestPlan S (s.rules3 S) (s.tpes.map (·.line)) s.outs s.ins

/-- The hard cap a side's trade triggers: its plan's, and the second apron if it sends cash. -/
def sideTrigger (S : Season) (s : Side) : Option Nat :=
  tighter (match sidePlan S s with | some (_, l) => l | none => none)
    (if 0 < s.cashOut then some S.apron2 else none)

/-- How much of each usable exception the side's plan uses. -/
def tpeUse (S : Season) (s : Side) : List Nat :=
  match sidePlan S s with
  | none => s.tpes.map fun _ => 0
  | some (p, _) => (List.range s.tpes.length).map fun j =>
      ((members s.ins p.ig (groupCount s.outs s.ins + 1 + j)).map (·.salary)).sum

/-- Use up exceptions: `usable` is the sublist of `all` that could be used, `used` how much of
    each was used. A used exception keeps what's left; one used up is gone. -/
def consume : List Tpe → List Tpe → List Nat → List Tpe
  | e :: es, u :: us, n :: ns =>
    if e = u then (if e.amount ≤ n ∧ 0 < n then [] else [{ e with amount := e.amount - n }]) ++ consume es us ns
    else e :: consume es (u :: us) (n :: ns)
  | es, _, _ => es

/-- An exception is never enlarged or extended by being used. -/
theorem consume_le : ∀ (es us : List Tpe) (ns : List Nat) (e' : Tpe), e' ∈ consume es us ns →
    ∃ e ∈ es, e'.amount ≤ e.amount ∧ e'.expires = e.expires ∧ e'.line = e.line
  | [], _, _, e', h => by simp [consume] at h
  | e :: es, [], _, e', h => ⟨e', by simpa [consume] using h, Nat.le_refl _, rfl, rfl⟩
  | e :: es, _ :: _, [], e', h => ⟨e', by simpa [consume] using h, Nat.le_refl _, rfl, rfl⟩
  | e :: es, u :: us, n :: ns, e', h => by
    simp only [consume] at h
    split at h
    · rw [List.mem_append] at h
      rcases h with h | h
      · split at h
        · simp at h
        · simp only [List.mem_singleton] at h
          subst h
          exact ⟨e, by simp, by simp, rfl, rfl⟩
      · obtain ⟨e₀, h₀, h₁⟩ := consume_le es us ns e' h
        exact ⟨e₀, by simp [h₀], h₁⟩
    · rcases List.mem_cons.mp h with h | h
      · subst h; exact ⟨e', by simp, Nat.le_refl _, rfl, rfl⟩
      · obtain ⟨e₀, h₀, h₁⟩ := consume_le es (u :: us) (n :: ns) e' h
        exact ⟨e₀, by simp [h₀], h₁⟩

/-- A team's hard cap after a trade: the stricter of the one it had and the one it triggered. -/
def capAfter (had new : Option Nat) : Option Nat := tighter had new

/-- `Books.apply` plus what the trade triggers and uses, for every team in it: hard caps, and
    existing exceptions used up. -/
def Books.step (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras := {}) : Books :=
  { B.apply today t x with
    hardCap := fun tm => if (teams t x).contains tm then capAfter (B.hardCap tm) (sideTrigger S (side S B today t tm x)) else B.hardCap tm
    tpe := fun tm => if (teams t x).contains tm then
      consume (B.tpe tm) (side S B today t tm x).tpes (tpeUse S (side S B today t tm x)) else B.tpe tm }

theorem capAfter_some (line : Nat) (new : Option Nat) :
    ∃ l', capAfter (some line) new = some l' ∧ l' ≤ line := by
  cases new with
  | none => exact ⟨line, rfl, Nat.le_refl _⟩
  | some b => exact ⟨min line b, rfl, Nat.min_le_left _ _⟩

/-- A hard cap is never loosened by a trade: whatever a team had, it still has, or a stricter one. -/
theorem step_keeps_hard_cap (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras) (tm : Team) (line : Nat)
    (h : B.hardCap tm = some line) : ∃ l', (B.step S today t x).hardCap tm = some l' ∧ l' ≤ line := by
  simp only [Books.step]
  split
  · rw [h]; exact capAfter_some line _
  · exact ⟨line, h, Nat.le_refl _⟩

/-- Sending cash always leaves a team hard-capped, at the second apron or stricter. -/
theorem step_cash_hard_caps (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras) (tm : Team)
    (htm : tm ∈ teams t x) (hc : 0 < (side S B today t tm x).cashOut) :
    ∃ l', (B.step S today t x).hardCap tm = some l' ∧ l' ≤ S.apron2 := by
  simp only [Books.step, List.contains_iff_mem, htm, ite_true, sideTrigger, hc, capAfter]
  generalize (match sidePlan S (side S B today t tm x) with | some (_, l) => l | none => none) = a
  cases hb : B.hardCap tm <;> cases a <;> simp [tighter] <;> omega

/-- No exception gets larger or lasts longer after a trade. -/
theorem step_tpe_le (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras) (tm : Team) (e' : Tpe)
    (h : e' ∈ (B.step S today t x).tpe tm) : ∃ e ∈ B.tpe tm, e'.amount ≤ e.amount ∧ e'.expires = e.expires ∧ e'.line = e.line := by
  simp only [Books.step] at h
  split at h
  · exact consume_le _ _ _ e' h
  · exact ⟨e', h, Nat.le_refl _, rfl, rfl⟩

/-- A sequence of trades, each legal on the books the earlier ones left (hard caps they
    triggered, exceptions they used, cash and picks included), in date order: each trade is on
    or after the one before it. -/
def legalSeq (S : Season) : Books → List (Nat × Trade × Extras) → Bool
  | _, [] => true
  | B, [(d, t, x)] => legal S B d t x
  | B, (d, t, x) :: (d', t', x') :: rest => legal S B d t x && decide (d ≤ d') && legalSeq S (B.step S d t x) ((d', t', x') :: rest)

/-- Each date is on or after the one before it. -/
def datesInOrder : List Nat → Bool
  | a :: b :: rest => decide (a ≤ b) && datesInOrder (b :: rest)
  | _ => true

/-- A legal sequence is in date order. -/
theorem legalSeq_ordered (S : Season) : ∀ (B : Books) (l : List (Nat × Trade × Extras)),
    legalSeq S B l = true → datesInOrder (l.map Prod.fst) = true
  | _, [] => fun _ => rfl
  | _, [_] => fun _ => rfl
  | B, (d, t, x) :: (d', t', x') :: rest => fun h => by
    simp only [legalSeq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hd⟩, hr⟩ := h
    have := legalSeq_ordered S (B.step S d t x) ((d', t', x') :: rest) hr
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
    legalSeq season2026 books [(today, dallasGetsPair, {}),
      (today + 1, pairToClippers (books.apply today dallasGetsPair), {})] = false := by
  decide +kernel

/-- Two months later (Feb 9, before the deadline) the same second trade is legal. -/
theorem dallas_can_flip_after_two_months :
    legalSeq season2026 books [(today, dallasGetsPair, {}),
      (20270209, pairToClippers (books.apply today dallasGetsPair), {})] = true := by
  decide +kernel

/-- A sequence out of date order is rejected, even when each trade is legal on its own. -/
theorem dallas_out_of_order_rejected :
    legalSeq season2026 books [(today + 1, dallasGetsPair, {}),
      (today, pairToClippers (books.apply (today + 1) dallasGetsPair), {})] = false := by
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

/-- Charlotte's $40,770,520 exception from the LaMelo Ball trade absorbs Jalen Brunson
    ($37,739,521, Examples.lean); $3,030,999 of it is left for later trades. -/
theorem charlotte_exception_used :
    ((books.step season2026 today charlotteGetsBrunson).tpe .CHA).map (·.amount) =
      [2296274, 8200962, 110680, 3030999, 4538438, 9658536] := by
  decide +kernel

end CapLab
