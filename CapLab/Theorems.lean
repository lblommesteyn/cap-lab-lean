import CapLab.Rules
/-
  Theorems about the trade rules. Lean checks every proof; none are assumed.
-/
namespace CapLab
open Side

/-! ## Salary matching formula -/

/-- The matching allowance never goes down: sending more salary never lets a team take back less. -/
theorem tiered_monotone (a b buffer : Nat) (h : a ≤ b) : tiered a buffer ≤ tiered b buffer := by
  unfold tiered
  have h1 : a * 5 / 4 ≤ b * 5 / 4 := Nat.div_le_div_right (by omega)
  omega

/-- It is never less than 125% of what's sent plus $250K. -/
theorem tiered_at_least_125 (out buffer : Nat) : out * 5 / 4 + 250000 ≤ tiered out buffer := by
  unfold tiered; omega

/-- Matching two salaries separately never allows less than matching them together. -/
theorem tiered_split (a b buffer : Nat) : tiered (a + b) buffer ≤ tiered a buffer + tiered b buffer := by
  unfold tiered
  have : (a + b) * 5 / 4 ≤ a * 5 / 4 + b * 5 / 4 + 1 := by omega
  omega

/-- The Pacers' Siakam trade (Jan 2024, buffer $7.5M): $30,722,116 out allowed $38,652,645 back. -/
theorem siakam_example : tiered 30722116 7500000 = 38652645 := by decide

/-- The 2026-27 buffer, derived from the cap: $7.5M × 164,961,000 / 136,021,000 is
    $9,095,709.49, which rounds to $9,096,000. -/
theorem buffer_2026_27 : season2026.tpeBuffer = 9096000 := by decide
theorem buffer_unrounded : 7500000 * 164961000 / 136021000 = 9095709 := by decide

/-- The same rounding reproduces the league's published 2025-26 buffer, $8,527,000
    (cap $154,647,000). -/
theorem buffer_2025_26 : indexedBuffer 154647000 = 8527000 := by decide

/-! ## The checker is exactly the specification -/

theorem mem_labelings (k : Nat) : ∀ (n : Nat) (l : List Nat),
    l ∈ labelings n k ↔ l.length = n ∧ ∀ x ∈ l, x < k := by
  intro n
  induction n with
  | zero => intro l; cases l <;> simp [labelings]
  | succ n ih =>
    intro l
    cases l with
    | nil => simp [labelings]
    | cons y ys => simp [labelings, ih, and_assoc, and_left_comm, and_comm]

/-- **Soundness and completeness of the salary-matching search**: the checker says yes
    exactly when a valid plan exists. -/
theorem matchable_iff (r : MatchRules) (outs : List Out) (ins : List In) :
    matchable r outs ins = true ↔ Matchable r outs ins := by
  simp only [matchable, Matchable, List.any_eq_true, mem_labelings _ _]
  constructor
  · rintro ⟨og, ⟨hol, hog⟩, ig, ⟨hil, hig⟩, hp⟩
    exact ⟨og, ig, hol, fun x hx => by have := hog x hx; omega, hil, fun x hx => by have := hig x hx; omega, hp⟩
  · rintro ⟨og, ig, hol, hog, hil, hig, hp⟩
    exact ⟨og, ⟨hol, fun x hx => by have := hog x hx; omega⟩, ig, ⟨hil, fun x hx => by have := hig x hx; omega⟩, hp⟩

/-! ## Adding up over groups -/

/-- Sum of `h g` over the groups `g < G`. -/
def rsum (G : Nat) (h : Nat → Nat) : Nat := ((List.range G).map h).sum

theorem rsum_succ (G : Nat) (h : Nat → Nat) : rsum (G + 1) h = rsum G h + h G := by
  simp [rsum, List.range_succ, List.sum_append]

theorem rsum_zero (G : Nat) : rsum G (fun _ => 0) = 0 := by
  induction G with
  | zero => simp [rsum]
  | succ G ih => rw [rsum_succ, ih]

theorem rsum_add (G : Nat) (a b : Nat → Nat) : rsum G (fun g => a g + b g) = rsum G a + rsum G b := by
  induction G with
  | zero => simp [rsum]
  | succ G ih => rw [rsum_succ, rsum_succ, rsum_succ, ih]; omega

theorem rsum_single (G l c : Nat) : rsum G (fun g => if l = g then c else 0) = if l < G then c else 0 := by
  induction G with
  | zero => simp [rsum]
  | succ G ih =>
    rw [rsum_succ, ih]
    by_cases h1 : l < G
    · have : l ≠ G := by omega
      simp [h1, this, show l < G + 1 by omega]
    · by_cases h2 : l = G
      · simp [h1, h2]
      · simp [h1, h2, show ¬ l < G + 1 by omega]

theorem rsum_le (G : Nat) (a b : Nat → Nat) (h : ∀ g < G, a g ≤ b g) : rsum G a ≤ rsum G b := by
  induction G with
  | zero => simp [rsum]
  | succ G ih =>
    rw [rsum_succ, rsum_succ]
    have := ih (fun g hg => h g (by omega))
    have := h G (by omega)
    omega

theorem sum_members_cons {α : Type} (f : α → Nat) (x : α) (xs : List α) (l : Nat) (ls : List Nat) (g : Nat) :
    ((members (x :: xs) (l :: ls) g).map f).sum = (if l = g then f x else 0) + ((members xs ls g).map f).sum := by
  by_cases h : l = g <;> simp [members, h]

/-- The groups together never hold more than everyone. -/
theorem rsum_members_le {α : Type} (f : α → Nat) (G : Nat) :
    ∀ (xs : List α) (lab : List Nat), rsum G (fun g => ((members xs lab g).map f).sum) ≤ (xs.map f).sum
  | [], lab => by cases lab <;> simp [members, rsum_zero]
  | x :: xs, [] => by simp [members, rsum_zero]
  | x :: xs, l :: ls => by
    simp only [sum_members_cons]
    rw [rsum_add, rsum_single]
    have := rsum_members_le f G xs ls
    simp only [List.map_cons, List.sum_cons]
    split <;> omega

/-- When everyone is in some group, the groups hold everyone. -/
theorem rsum_members_eq {α : Type} (f : α → Nat) (G : Nat) :
    ∀ (xs : List α) (lab : List Nat), lab.length = xs.length → (∀ l ∈ lab, l < G) →
      rsum G (fun g => ((members xs lab g).map f).sum) = (xs.map f).sum
  | [], lab, _, _ => by cases lab <;> simp [members, rsum_zero]
  | x :: xs, [], h, _ => by simp at h
  | x :: xs, l :: ls, h, hl => by
    simp only [sum_members_cons]
    rw [rsum_add, rsum_single, rsum_members_eq f G xs ls (by simpa using h) (fun l' h' => hl l' (by simp [h']))]
    have : l < G := hl l (by simp)
    simp [this]

theorem mem_members {α : Type} : ∀ (xs : List α) (lab : List Nat) (g : Nat) (x : α),
    x ∈ members xs lab g → x ∈ xs
  | [], _, _, _, h => by simp [members] at h
  | _ :: _, [], _, _, h => by simp [members] at h
  | y :: ys, l :: ls, g, x, h => by
    by_cases hl : l = g
    · simp only [members, hl, ite_true, List.mem_cons] at h
      rcases h with h | h
      · simp [h]
      · exact List.mem_cons_of_mem _ (mem_members ys ls g x h)
    · simp only [members, hl, ite_false] at h
      exact List.mem_cons_of_mem _ (mem_members ys ls g x h)

/-- A valid group at 100% takes back no more than it sends. -/
theorem groupOK_100 (r : MatchRules) (hr : ∀ o, r.allow o = o) (O : List Out) (I : List Nat)
    (h : groupOK r O I = true) : I.sum ≤ (O.map (·.salary)).sum := by
  unfold groupOK at h
  cases hI : I.isEmpty
  · simp only [hI, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    have := h.1.2; rw [hr] at this; exact this
  · simp [List.isEmpty_iff.mp hI]

/-- **At 100% matching, however the trade is split into groups, a team takes back no more
    than it sends**, when no minimum contracts come in (`hmin`). -/
theorem plan_100 (r : MatchRules) (hr : ∀ o, r.allow o = o) (outs : List Out) (ins : List In)
    (G : Nat) (og ig : List Nat) (hp : planOK r outs ins G og ig = true)
    (hil : ig.length = ins.length) (hig : ∀ x ∈ ig, x ≤ G) (hmin : ∀ x ∈ ins, x.minOK = false) :
    (ins.map (·.salary)).sum ≤ (outs.map (·.salary)).sum := by
  simp only [planOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hp
  have hall := rsum_members_eq (·.salary) (G + 1) ins ig hil (fun l h => Nat.lt_succ_of_le (hig l h))
  rw [rsum_succ] at hall
  have hG : members ins ig G = [] := by
    cases h : members ins ig G with
    | nil => rfl
    | cons x xs =>
      have hx : x ∈ members ins ig G := by rw [h]; simp
      have h1 := hp.1.2 x hx
      have h2 := hmin x (mem_members _ _ _ _ hx)
      rw [h1] at h2; exact absurd h2 (by decide)
  rw [hG] at hall
  have hle : rsum G (fun g => ((members ins ig g).map (·.salary)).sum) ≤
      rsum G (fun g => ((members outs og g).map (·.salary)).sum) := by
    apply rsum_le
    intro g hg
    exact groupOK_100 r hr _ _ (hp.1.1 g hg)
  have := rsum_members_le (·.salary) G outs og
  simp at hall
  omega

/-! ## Sides -/

/-- If a side's salary matching passes, it either fits in cap room or some plan matches. -/
theorem matchProblems_nil (S : Season) (tm : Team) (s : Side) (h : matchProblems S tm s = []) :
    s.absorbs S = true ∨ matchable (s.rules0 S) s.outs s.ins = true := by
  unfold matchProblems at h
  by_cases ha : s.absorbs S = true
  · exact Or.inl ha
  · right
    simp only [ha] at h
    cases hm : matchable (s.rules0 S) s.outs s.ins
    · simp [hm] at h
    · rfl

/-- The core fact behind every apron theorem: a side at 100% matching that doesn't fit in
    cap room takes in no more than it sends (minimum contracts aside, `hmin`; and with no
    existing traded player exception to absorb salary into, `htpe`). -/
theorem inn_le_out (S : Season) (tm : Team) (s : Side) (h1 : s.overApron1 S = true) (htpe : s.tpes = [])
    (hna : s.absorbs S = false) (hsum : (s.outs.map (·.salary)).sum = s.out) (hin : (s.ins.map (·.salary)).sum = s.inn) (hmin : ∀ x ∈ s.ins, x.minOK = false)
    (hm : matchProblems S tm s = []) : s.inn ≤ s.out := by
  rcases matchProblems_nil S tm s hm with ha | hmt
  · rw [hna] at ha; exact absurd ha (by decide)
  · obtain ⟨og, ig, _, _, hil, hig, hp⟩ := (matchable_iff _ _ _).mp hmt
    have hr : ∀ o, (s.rules0 S).allow o = o := by
      intro o; simp [rules0, Side.allow, h1]
    have hT : (s.rules0 S).tpes.length = 0 := by simp [rules0, tpeRooms, htpe]
    have := plan_100 _ hr _ _ _ og ig hp hil (fun x hx => by have := hig x hx; omega) hmin
    omega

/-- A team already over the first apron can't add salary in a trade. Assumptions: the
    season's lines are ordered (`hcap`), apron and cap salary agree (`hsame`, true for
    every team in this snapshot), and the side's numbers add up (`hsum`, `hout`; true for
    every side built by `side`), no minimum contracts come in (`hmin`), no player with unlikely
    incentives moves (`houtA`, `hinnA`), and the team has no existing traded player exception
    to absorb salary into (`htpe`). -/
theorem over_apron1_cannot_add_salary (S : Season) (tm : Team) (s : Side) (htpe : s.tpes = [])
    (hcap : S.cap + S.roomCushion ≤ S.apron1) (hover : S.apron1 < s.beforeApron) (hsame : s.beforeApron = s.before) (houtA : s.outA = s.out) (hinnA : s.innA = s.inn)
    (hout : s.out ≤ s.before) (hsum : (s.outs.map (·.salary)).sum = s.out) (hin : (s.ins.map (·.salary)).sum = s.inn) (hmin : ∀ x ∈ s.ins, x.minOK = false) (hroom : s.roomIn = s.inn)
    (hm : matchProblems S tm s = []) : s.after ≤ s.before := by
  by_cases h : S.apron1 < s.afterApron
  · -- still over after the trade: 100% matching in every group
    have h1 : s.overApron1 S = true := by simp [overApron1, h]
    have hna : s.absorbs S = false := by
      unfold afterApron at h
      unfold absorbs
      simp only [decide_eq_false_iff_not]
      omega
    have := inn_le_out S tm s h1 htpe hna hsum hin hmin hm
    unfold after; omega
  · -- under the apron after it: it ended below where it started
    unfold afterApron at h; unfold after; omega

/-- **No matched trade can push a team over its hard cap.** If a team starts at or under a
    hard cap set at either apron, any deal that passes salary matching ends at or under it,
    unless the team takes in minimum contracts (`hmin`) or absorbs salary into an existing
    traded player exception (`htpe`). Crossing the first apron switches the team to 100%
    matching, so it can't take back more than it sends. -/
theorem hard_cap_never_crossed (S : Season) (tm : Team) (s : Side) (line : Nat) (htpe : s.tpes = [])
    (hcap : S.cap + S.roomCushion ≤ S.apron1) (hline : S.apron1 ≤ line) (hsame : s.beforeApron = s.before) (houtA : s.outA = s.out) (hinnA : s.innA = s.inn)
    (hstart : s.beforeApron ≤ line) (hout : s.out ≤ s.before)
    (hsum : (s.outs.map (·.salary)).sum = s.out) (hin : (s.ins.map (·.salary)).sum = s.inn) (hmin : ∀ x ∈ s.ins, x.minOK = false) (hroom : s.roomIn = s.inn)
    (hm : matchProblems S tm s = []) : s.afterApron ≤ line := by
  by_cases h : s.afterApron ≤ S.apron1
  · omega
  · have h1 : s.overApron1 S = true := by simp [overApron1]; omega
    have hna : s.absorbs S = false := by
      unfold afterApron at h
      unfold absorbs
      simp only [decide_eq_false_iff_not]
      omega
    have := inn_le_out S tm s h1 htpe hna hsum hin hmin hm
    unfold afterApron; omega

/-- So unless minimum contracts are coming in, or players with unlikely incentives move
    (`houtA`, `hinnA`: matching compares salaries, but incentives count toward the apron), the
    hard-cap check never decides a trade: whenever salary matching passes, the hard cap holds. -/
theorem hard_cap_check_redundant (S : Season) (tm : Team) (s : Side) (line : Nat) (htpe : s.tpes = [])
    (hcap : S.cap + S.roomCushion ≤ S.apron1) (hline : S.apron1 ≤ line) (hsame : s.beforeApron = s.before) (houtA : s.outA = s.out) (hinnA : s.innA = s.inn)
    (hstart : s.beforeApron ≤ line) (hout : s.out ≤ s.before)
    (hsum : (s.outs.map (·.salary)).sum = s.out) (hin : (s.ins.map (·.salary)).sum = s.inn) (hmin : ∀ x ∈ s.ins, x.minOK = false) (hroom : s.roomIn = s.inn)
    (hc : s.hardCap = some line) (hm : matchProblems S tm s = []) : s.hardCapOK = true := by
  have := hard_cap_never_crossed S tm s line htpe hcap hline hsame houtA hinnA hstart hout hsum hin hmin hroom hm
  simp [hardCapOK, hc, this]

/-- A side over the first apron before the trade takes in no more than it sends. -/
theorem over_inn_le_out (S : Season) (tm : Team) (s : Side) (htpe : s.tpes = [])
    (hcap : S.cap + S.roomCushion ≤ S.apron1) (hover : S.apron1 < s.beforeApron) (hsame : s.beforeApron = s.before) (houtA : s.outA = s.out) (hinnA : s.innA = s.inn)
    (hout : s.out ≤ s.before) (hsum : (s.outs.map (·.salary)).sum = s.out) (hin : (s.ins.map (·.salary)).sum = s.inn) (hmin : ∀ x ∈ s.ins, x.minOK = false) (hroom : s.roomIn = s.inn)
    (hm : matchProblems S tm s = []) : s.inn ≤ s.out := by
  have := over_apron1_cannot_add_salary S tm s htpe hcap hover hsame houtA hinnA hout hsum hin hmin hroom hm
  unfold after at this; omega

/-- **Two teams over the first apron can only trade if the salaries match to the dollar**
    (apart from minimum contracts and existing traded player exceptions). Each may take back at most what it sends, so in a
    two-team deal each side's outgoing salary bounds the other's. -/
theorem over_apron_trades_match_exactly (S : Season) (ta tb : Team) (a b : Side) (hta : a.tpes = []) (htb : b.tpes = [])
    (hcap : S.cap + S.roomCushion ≤ S.apron1)
    (ha : S.apron1 < a.beforeApron) (hb : S.apron1 < b.beforeApron)
    (hsa : a.beforeApron = a.before) (hsb : b.beforeApron = b.before)
    (haA : a.outA = a.out) (haI : a.innA = a.inn) (hbA : b.outA = b.out) (hbI : b.innA = b.inn)
    (hab : a.inn = b.out) (hba : b.inn = a.out)
    (hao : a.out ≤ a.before) (hbo : b.out ≤ b.before)
    (hua : (a.outs.map (·.salary)).sum = a.out) (hub : (b.outs.map (·.salary)).sum = b.out)
    (hia : (a.ins.map (·.salary)).sum = a.inn) (hib : (b.ins.map (·.salary)).sum = b.inn)
    (hma : ∀ x ∈ a.ins, x.minOK = false) (hmb : ∀ x ∈ b.ins, x.minOK = false)
    (hra : a.roomIn = a.inn) (hrb : b.roomIn = b.inn)
    (ma : matchProblems S ta a = []) (mb : matchProblems S tb b = []) : a.out = b.out := by
  have := over_inn_le_out S ta a hta hcap ha hsa haA haI hao hua hia hma hra ma
  have := over_inn_le_out S tb b htb hcap hb hsb hbA hbI hbo hub hib hmb hrb mb
  omega

/-- A team that would end a trade above the second apron can't aggregate: if the trade has
    no plan where every incoming player is matched by a single outgoing salary, it fails. -/
theorem apron2_no_aggregation (S : Season) (tm : Team) (s : Side)
    (hna : s.absorbs S = false) (hfit : matchable (s.rules1 S) s.outs s.ins = false) :
    matchProblems S tm s ≠ [] := by
  unfold matchProblems
  simp only [hna, hfit, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
  split <;> simp

/-- The 2026-27 numbers satisfy the theorems' assumptions. -/
theorem season2026_ordered : season2026.cap + season2026.roomCushion ≤ season2026.apron1 := by decide

/-! ## Legal trades -/

/-- `legal` and `problems` can't disagree: legal means no problems. -/
theorem legal_iff_no_problems (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras := {}) :
    legal S B today t x = true ↔ problems S B today t x = [] := by
  simp [legal, List.isEmpty_iff]

theorem illegal_of_mem {S : Season} {B : Books} {today : Nat} {t : Trade} {x : Extras} {p : Problem}
    (h : p ∈ problems S B today t x) : legal S B today t x = false := by
  cases hl : legal S B today t x
  · rfl
  · rw [legal_iff_no_problems S B today t x] at hl; rw [hl] at h; simp at h

/-- Where a problem can come from. -/
theorem mem_problems {S : Season} {B : Books} {today : Nat} {t : Trade} {x : Extras} {p : Problem} :
    p ∈ problems S B today t x ↔
      p ∈ capProblems S B today t x ∨ p ∈ cashProblems S B today t x ∨ p ∈ pickProblems S B today t x ∨
      p ∈ dateProblems S B today t x ∨ p ∈ moveProblems B t x ∨ p ∈ seasonProblems S today := by
  simp only [problems, List.mem_append, or_assoc]

theorem mem_teams_of_mem {t : Trade} {x : Extras} {m : Move} (hm : m ∈ t) : m.player.team ∈ teams t x := by
  simp only [teams, List.mem_eraseDups, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨m, hm, rfl⟩))))

theorem mem_sends_of_mem {t : Trade} {m : Move} (hm : m ∈ t) : m.player ∈ sends t m.player.team := by
  simp only [sends, List.mem_map, List.mem_filter]
  exact ⟨m, ⟨hm, by simp⟩, rfl⟩

/-- Any problem on one team's side makes the whole trade illegal. -/
theorem side_problem_blocks {S : Season} {B : Books} {today : Nat} {t : Trade} {x : Extras} {tm : Team} {p : Problem}
    (htm : tm ∈ teams t x) (hx : p ∈ sideProblems S tm (side S B today t tm x)) : legal S B today t x = false :=
  illegal_of_mem (p := p) (mem_problems.mpr (Or.inl (by
    simp only [capProblems, List.mem_flatMap]
    exact ⟨tm, htm, hx⟩)))

/-- **Any** trade that includes a player before his trade date is illegal,
    whatever else is in it and wherever he is going. -/
theorem not_tradable_blocks (S : Season) (B : Books) (today : Nat) (t : Trade) (m : Move) {x : Extras}
    (hm : m ∈ t) (hd : today < m.player.tradableOn) : legal S B today t x = false :=
  illegal_of_mem (p := .notTradableYet m.player.name m.player.tradableOn) (mem_problems.mpr (by
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    simp only [dateProblems, List.mem_append, List.mem_flatMap]
    refine Or.inl ⟨m.player.team, mem_teams_of_mem hm, m.player, mem_sends_of_mem hm, ?_⟩
    simp [playerProblems, Nat.not_le.mpr hd]))

/-- A trade must use the league's own records: a move whose player record isn't on his
    team's official roster (a made-up salary, a wrong date, a player who doesn't exist)
    makes the trade illegal. -/
theorem unknown_player_blocks (S : Season) (B : Books) (today : Nat) (t : Trade) (m : Move) {x : Extras}
    (hm : m ∈ t) (hu : (B.roster m.player.team).contains m.player = false) : legal S B today t x = false :=
  illegal_of_mem (p := .unknownPlayer m.player.name) (mem_problems.mpr (by
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    simp only [moveProblems, List.mem_append, List.mem_filterMap]
    exact Or.inl (Or.inl (Or.inr ⟨m, hm, by
      have : m.player ∉ B.roster m.player.team := fun h => by
        have := List.elem_eq_true_of_mem h; simp_all
      simp [this]⟩))))

/-- The empty trade is not a trade. -/
theorem empty_trade_illegal (S : Season) (B : Books) (today : Nat) : legal S B today [] = false :=
  illegal_of_mem (p := .emptyTrade) (mem_problems.mpr (by simp [moveProblems]))

/-- No trade is legal on a day that isn't on the calendar (e.g. 20261399), whatever the
    trade and the books: dates are checked before they are compared. -/
theorem bad_date_illegal (S : Season) (B : Books) (today : Nat) (t : Trade) {x : Extras}
    (h : validDate today = false) : legal S B today t x = false :=
  illegal_of_mem (p := .badDate) (mem_problems.mpr (by simp [seasonProblems, h]))

/-! ## Existing traded player exceptions -/

/-- **Exceptions are never combined.** A team sending no players and taking in one player who
    isn't a minimum contract can do it exactly when one of its exceptions alone fits his salary
    (6(j)(1)): two exceptions can't be added together. -/
theorem one_exception_per_player (r : MatchRules) (i : In) (hmin : i.minOK = false) :
    Matchable r [] [i] ↔ ∃ j < r.tpes.length, i.salary ≤ r.tpes.getD j 0 := by
  constructor
  · rintro ⟨og, ig, hol, _, hil, hig, hp⟩
    match ig, hil with
    | [l], _ =>
      have hl : l ≤ 0 + r.tpes.length := by simpa [groupCount] using hig l (by simp)
      simp only [planOK, groupCount, List.length_nil, Nat.zero_min, List.range_zero, List.all_nil,
        Bool.true_and, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hp
      obtain ⟨h0, hT⟩ := hp
      cases l with
      | zero => simp [members, hmin] at h0
      | succ j =>
        refine ⟨j, by omega, ?_⟩
        have := hT j (by omega)
        simpa [members, show 0 + 1 + j = j + 1 by omega] using this
  · rintro ⟨j, hj, hfit⟩
    refine ⟨[], [j + 1], rfl, by simp, rfl, by simp [groupCount]; omega, ?_⟩
    simp only [planOK, groupCount, List.length_nil, Nat.zero_min, List.range_zero, List.all_nil,
      Bool.true_and, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    refine ⟨by simp [members], fun k hk => ?_⟩
    by_cases h : j + 1 = 0 + 1 + k
    · have : k = j := by omega
      subst this; simpa [members, h] using hfit
    · simp [members, h]

/-- Below the first apron an exception absorbs $250K more than its amount; above it, its amount. -/
theorem tpe_room (S : Season) (s : Side) :
    s.tpeRooms S = s.tpes.map (fun e => if s.overApron1 S then e.amount else e.amount + 250000) := by
  unfold tpeRooms; split <;> simp

/-! ## Cash -/

theorem cash_problem_blocks {S : Season} {B : Books} {today : Nat} {t : Trade} {x : Extras} {p : Problem}
    (h : p ∈ cashProblems S B today t x) : legal S B today t x = false :=
  illegal_of_mem (mem_problems.mpr (Or.inr (Or.inl h)))

/-- **A team above the second apron after a trade can't send cash in it** (2(e)). -/
theorem cash_over_second_apron_blocks (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras) (tm : Team)
    (htm : tm ∈ teams t x) (hc : 0 < (side S B today t tm x).cashOut)
    (ha : (side S B today t tm x).overApron2 S = true) : legal S B today t x = false :=
  cash_problem_blocks (p := .cashOverSecondApron tm) (by
    simp only [cashProblems, List.mem_append, List.mem_flatMap]
    exact Or.inl ⟨tm, htm, by simp [hc, ha]⟩)

/-- **Cash over the season's limit**, counting what the team has sent so far, is illegal. -/
theorem cash_limit_blocks (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras) (tm : Team)
    (htm : tm ∈ teams t x) (hc : 0 < (side S B today t tm x).cashOut)
    (hl : S.cashLimit < B.cashSent tm + (side S B today t tm x).cashOut) : legal S B today t x = false :=
  cash_problem_blocks (p := .cashLimitSent tm) (by
    simp only [cashProblems, List.mem_append, List.mem_flatMap]
    exact Or.inl ⟨tm, htm, by simp [hc, hl]⟩)

/-! ## Draft picks -/

theorem pick_problem_blocks {S : Season} {B : Books} {today : Nat} {t : Trade} {x : Extras} {m : PickMove} {p : Problem}
    (hm : m ∈ x.picks) (h : p ∈ pickMoveProblems S B today x m) : legal S B today t x = false :=
  illegal_of_mem (p := p) (mem_problems.mpr (Or.inr (Or.inr (Or.inl (by
    simp only [pickProblems, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inr ⟨m, hm, h⟩))))))

theorem pickMoveProblems_ne_nil {S : Season} {B : Books} {today : Nat} {x : Extras} {m : PickMove}
    (h : pickMoveProblems S B today x m ≠ []) {t : Trade} (hm : m ∈ x.picks) : legal S B today t x = false := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h
  exact pick_problem_blocks hm hp

/-- **The seven-year rule**: no trade can send a pick more than seven drafts ahead. -/
theorem seven_year_rule (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras) (m : PickMove)
    (hm : m ∈ x.picks) (hy : S.lastDraft < m.pick.year) : legal S B today t x = false :=
  pickMoveProblems_ne_nil (by simp [pickMoveProblems, hy]) hm

/-- **A team can trade only picks it holds**: a pick held by another team (outright or
    protected) can't be sent. -/
theorem pick_not_held_blocks (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras) (m : PickMove) (sl : PickSlot)
    (hm : m ∈ x.picks) (hs : B.slot m.pick = some sl) (hh : sl.holder ≠ m.src) : legal S B today t x = false := by
  apply pickMoveProblems_ne_nil _ hm
  unfold pickMoveProblems
  simp only [hs]
  (repeat' split) <;> simp_all

/-- **A frozen first can't be traded**, by anyone, in any package. -/
theorem frozen_first_blocks (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras) (m : PickMove)
    (hm : m ∈ x.picks) (hr : m.pick.round = 1) (hf : B.frozenFirst m.pick.orig m.pick.year = true) :
    legal S B today t x = false := by
  apply pickMoveProblems_ne_nil _ hm
  unfold pickMoveProblems
  (repeat' split) <;> simp_all

/-! ## Roster limits: a separate verdict -/

/-- **The roster verdict never makes a trade illegal**: `status` is illegal exactly when `legal`
    says so. -/
theorem status_illegal_iff (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras := {}) :
    status S B today t x = .illegal ↔ legal S B today t x = false := by
  unfold status
  cases legal S B today t x <;> simp <;> split <;> simp

/-- A trade is conditional exactly when it is legal and needs another move (a waiver or signings). -/
theorem status_conditional_iff (S : Season) (B : Books) (today : Nat) (t : Trade) (x : Extras := {}) :
    status S B today t x = .conditional ↔ legal S B today t x = true ∧ rosterNeeds S B today t x ≠ [] := by
  unfold status
  cases legal S B today t x <;> simp <;> split <;> simp_all [List.isEmpty_iff]

end CapLab
