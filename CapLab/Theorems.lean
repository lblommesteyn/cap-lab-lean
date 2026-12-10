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
      have h1 := hp.2 x hx
      have h2 := hmin x (mem_members _ _ _ _ hx)
      rw [h1] at h2; exact absurd h2 (by decide)
  rw [hG] at hall
  have hle : rsum G (fun g => ((members ins ig g).map (·.salary)).sum) ≤
      rsum G (fun g => ((members outs og g).map (·.salary)).sum) := by
    apply rsum_le
    intro g hg
    exact groupOK_100 r hr _ _ (hp.1 g hg)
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
    cap room takes in no more than it sends (minimum contracts aside, `hmin`). -/
theorem inn_le_out (S : Season) (tm : Team) (s : Side) (h1 : s.overApron1 S = true)
    (hna : s.absorbs S = false) (hsum : (s.outs.map (·.salary)).sum = s.out) (hin : (s.ins.map (·.salary)).sum = s.inn) (hmin : ∀ x ∈ s.ins, x.minOK = false)
    (hm : matchProblems S tm s = []) : s.inn ≤ s.out := by
  rcases matchProblems_nil S tm s hm with ha | hmt
  · rw [hna] at ha; exact absurd ha (by decide)
  · obtain ⟨og, ig, _, _, hil, hig, hp⟩ := (matchable_iff _ _ _).mp hmt
    have hr : ∀ o, (s.rules0 S).allow o = o := by
      intro o; simp [rules0, Side.allow, h1]
    have := plan_100 _ hr _ _ _ og ig hp hil hig hmin
    omega

/-- A team already over the first apron can't add salary in a trade. Assumptions: the
    season's lines are ordered (`hcap`), apron and cap salary agree (`hsame`, true for
    every team in this snapshot), and the side's numbers add up (`hsum`, `hout`; true for
    every side built by `side`), no minimum contracts come in (`hmin`), and no player with unlikely
    incentives moves (`houtA`, `hinnA`). -/
theorem over_apron1_cannot_add_salary (S : Season) (tm : Team) (s : Side)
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
    have := inn_le_out S tm s h1 hna hsum hin hmin hm
    unfold after; omega
  · -- under the apron after it: it ended below where it started
    unfold afterApron at h; unfold after; omega

/-- **No matched trade can push a team over its hard cap.** If a team starts at or under a
    hard cap set at either apron, any deal that passes salary matching ends at or under it,
    unless the team takes in minimum contracts (`hmin`). Crossing the first apron switches
    the team to 100% matching, so it can't take back more than it sends. -/
theorem hard_cap_never_crossed (S : Season) (tm : Team) (s : Side) (line : Nat)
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
    have := inn_le_out S tm s h1 hna hsum hin hmin hm
    unfold afterApron; omega

/-- So unless minimum contracts are coming in, or players with unlikely incentives move
    (`houtA`, `hinnA`: matching compares salaries, but incentives count toward the apron), the
    hard-cap check never decides a trade: whenever salary matching passes, the hard cap holds. -/
theorem hard_cap_check_redundant (S : Season) (tm : Team) (s : Side) (line : Nat)
    (hcap : S.cap + S.roomCushion ≤ S.apron1) (hline : S.apron1 ≤ line) (hsame : s.beforeApron = s.before) (houtA : s.outA = s.out) (hinnA : s.innA = s.inn)
    (hstart : s.beforeApron ≤ line) (hout : s.out ≤ s.before)
    (hsum : (s.outs.map (·.salary)).sum = s.out) (hin : (s.ins.map (·.salary)).sum = s.inn) (hmin : ∀ x ∈ s.ins, x.minOK = false) (hroom : s.roomIn = s.inn)
    (hc : s.hardCap = some line) (hm : matchProblems S tm s = []) : s.hardCapOK = true := by
  have := hard_cap_never_crossed S tm s line hcap hline hsame houtA hinnA hstart hout hsum hin hmin hroom hm
  simp [hardCapOK, hc, this]

/-- A side over the first apron before the trade takes in no more than it sends. -/
theorem over_inn_le_out (S : Season) (tm : Team) (s : Side)
    (hcap : S.cap + S.roomCushion ≤ S.apron1) (hover : S.apron1 < s.beforeApron) (hsame : s.beforeApron = s.before) (houtA : s.outA = s.out) (hinnA : s.innA = s.inn)
    (hout : s.out ≤ s.before) (hsum : (s.outs.map (·.salary)).sum = s.out) (hin : (s.ins.map (·.salary)).sum = s.inn) (hmin : ∀ x ∈ s.ins, x.minOK = false) (hroom : s.roomIn = s.inn)
    (hm : matchProblems S tm s = []) : s.inn ≤ s.out := by
  have := over_apron1_cannot_add_salary S tm s hcap hover hsame houtA hinnA hout hsum hin hmin hroom hm
  unfold after at this; omega

/-- **Two teams over the first apron can only trade if the salaries match to the dollar**
    (apart from minimum contracts). Each may take back at most what it sends, so in a
    two-team deal each side's outgoing salary bounds the other's. -/
theorem over_apron_trades_match_exactly (S : Season) (ta tb : Team) (a b : Side)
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
  have := over_inn_le_out S ta a hcap ha hsa haA haI hao hua hia hma hra ma
  have := over_inn_le_out S tb b hcap hb hsb hbA hbI hbo hub hib hmb hrb mb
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
theorem legal_iff_no_problems (S : Season) (B : Books) (today : Nat) (t : Trade) :
    legal S B today t = true ↔ problems S B today t = [] := by
  simp [legal, List.isEmpty_iff]

theorem illegal_of_mem {S : Season} {B : Books} {today : Nat} {t : Trade} {x : Problem}
    (h : x ∈ problems S B today t) : legal S B today t = false := by
  cases hl : legal S B today t
  · rfl
  · rw [legal_iff_no_problems] at hl; rw [hl] at h; simp at h

theorem mem_teams_of_mem {t : Trade} {m : Move} (hm : m ∈ t) : m.player.team ∈ teams t := by
  simp only [teams, List.mem_eraseDups, List.mem_append, List.mem_map]
  exact Or.inl ⟨m, hm, rfl⟩

theorem mem_sends_of_mem {t : Trade} {m : Move} (hm : m ∈ t) : m.player ∈ sends t m.player.team := by
  simp only [sends, List.mem_map, List.mem_filter]
  exact ⟨m, ⟨hm, by simp⟩, rfl⟩

/-- Any problem on one team's side makes the whole trade illegal. -/
theorem side_problem_blocks {S : Season} {B : Books} {today : Nat} {t : Trade} {tm : Team} {x : Problem}
    (htm : tm ∈ teams t) (hx : x ∈ sideProblems S tm (side S B today t tm)) : legal S B today t = false :=
  illegal_of_mem (x := x) (by
    simp only [problems, capProblems, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inl (Or.inl ⟨tm, htm, hx⟩)))

/-- **Any** trade that includes a player before his trade date is illegal,
    whatever else is in it and wherever he is going. -/
theorem not_tradable_blocks (S : Season) (B : Books) (today : Nat) (t : Trade) (m : Move)
    (hm : m ∈ t) (hd : today < m.player.tradableOn) : legal S B today t = false :=
  illegal_of_mem (x := .notTradableYet m.player.name m.player.tradableOn) (by
    simp only [problems, dateProblems, List.mem_append, List.mem_flatMap]
    refine Or.inl (Or.inl (Or.inr (Or.inl ⟨m.player.team, mem_teams_of_mem hm, m.player, mem_sends_of_mem hm, ?_⟩)))
    simp [playerProblems, Nat.not_le.mpr hd])

/-- A trade must use the league's own records: a move whose player record isn't on his
    team's official roster (a made-up salary, a wrong date, a player who doesn't exist)
    makes the trade illegal. -/
theorem unknown_player_blocks (S : Season) (B : Books) (today : Nat) (t : Trade) (m : Move)
    (hm : m ∈ t) (hu : (B.roster m.player.team).contains m.player = false) : legal S B today t = false :=
  illegal_of_mem (x := .unknownPlayer m.player.name) (by
    simp only [problems, moveProblems, List.mem_append, List.mem_filterMap]
    exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr ⟨m, hm, by
      have : m.player ∉ B.roster m.player.team := fun h => by
        have := List.elem_eq_true_of_mem h; simp_all
      simp [this]⟩)))))

/-- The empty trade is not a trade. -/
theorem empty_trade_illegal (S : Season) (B : Books) (today : Nat) : legal S B today [] = false :=
  illegal_of_mem (x := .emptyTrade) (by simp [problems, moveProblems])

/-- No trade is legal on a day that isn't on the calendar (e.g. 20261399), whatever the
    trade and the books: dates are checked before they are compared. -/
theorem bad_date_illegal (S : Season) (B : Books) (today : Nat) (t : Trade)
    (h : validDate today = false) : legal S B today t = false :=
  illegal_of_mem (x := .badDate) (by simp [problems, seasonProblems, h])

end CapLab
