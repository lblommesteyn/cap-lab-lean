import CapLab.Theorems
import CapLab.Data
/-
  Real 2026-27 trades, checked by Lean on December 8, 2026.
-/
namespace CapLab
open CapLab.Data

/-! ## From a legal trade to its sides -/

theorem mem_teams_of_mem {t : Trade} {m : Move} (hm : m ∈ t) : m.player.team ∈ teams t := by
  simp only [teams, List.mem_eraseDups, List.mem_append, List.mem_map]
  exact Or.inl ⟨m, hm, rfl⟩

theorem mem_sends_of_mem {t : Trade} {m : Move} (hm : m ∈ t) : m.player ∈ sends t m.player.team := by
  simp only [sends, List.mem_map, List.mem_filter]
  exact ⟨m, ⟨hm, by simp⟩, rfl⟩

/-- A legal trade is legal for every team in it, and every player sent is eligible. -/
theorem legal_side {S : Season} {B : Books} {today : Nat} {t : Trade} {tm : Team}
    (h : legal S B today t = true) (htm : tm ∈ teams t) :
    (side B t tm).legal S = true ∧
      ∀ p ∈ sends t tm, eligible today p (sends t tm).length ((side B t tm).fitsAlone S) = true := by
  simp only [legal, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1.1 tm htm

/-- **Any** trade that includes a player before his trade date is illegal,
    whatever else is in it and wherever he is going. -/
theorem not_tradable_blocks (S : Season) (B : Books) (today : Nat) (t : Trade) (m : Move)
    (hm : m ∈ t) (hd : today < m.player.tradableOn) : legal S B today t = false := by
  cases hl : legal S B today t
  · rfl
  · have := (legal_side hl (mem_teams_of_mem hm)).2 _ (mem_sends_of_mem hm)
    simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at this
    omega

/-! ## Steph Curry -/

/-- His extension makes him ineligible until Feb 12, 2027, the day after the Feb 11 deadline. -/
theorem curry_tradable_date : stephenCurry.tradableOn = 20270212 := rfl

/-- On any day up to and including the trade deadline, every trade that sends Curry
    anywhere, in any package, with any number of teams, is illegal. -/
theorem nobody_can_trade_for_curry_this_season (t : Trade) (dest : Team) (day : Nat)
    (hday : day ≤ 20270211) (hm : ⟨stephenCurry, dest⟩ ∈ t) :
    legal season2026 books day t = false :=
  not_tradable_blocks _ _ _ t _ hm (by simp [stephenCurry]; omega)

/-! ## Tatum, Thybulle, Vanderbilt and Luka -/

def tatumForThybulle : Trade := [⟨jaysonTatum, .LAL⟩, ⟨matisseThybulle, .BOS⟩]

/-- Tatum for Thybulle breaks three rules at once: salary matching and the hard cap
    for the Lakers, and Thybulle can't be traded until Dec 15. -/
theorem tatum_for_thybulle_breaks_three_rules :
    problems season2026 books today tatumForThybulle =
      [.salaryMatching .LAL, .hardCap .LAL, .notTradableYet "Matisse Thybulle" 20261215] := by
  decide +kernel

/-- Swapping in Vanderbilt still fails. -/
theorem tatum_for_vanderbilt_is_illegal :
    legal season2026 books today [⟨jaysonTatum, .LAL⟩, ⟨jarredVanderbilt, .BOS⟩] = false := by
  decide +kernel

/-- Adding Luka makes it legal. -/
theorem add_luka_and_it_is_legal :
    legal season2026 books today
      [⟨jaysonTatum, .LAL⟩, ⟨jarredVanderbilt, .BOS⟩, ⟨lukaDoncic, .BOS⟩] = true := by
  decide +kernel

/-! ## Denver and the second apron -/

theorem denver_over_second_apron : season2026.apron2 < books.payroll .DEN := by decide

/-- Denver starts above the second apron, but the aggregation ban looks at salary after the
    trade. This three-team deal combines five Denver salaries and is legal, because it takes
    Denver below the second apron (and the first): Gordon, Strawther and Holmes to Milwaukee
    for Herro; Nnaji and Brazile to Brooklyn for Traoré. -/
def denverGetsUnder : Trade :=
  [⟨aaronGordon, .MIL⟩, ⟨julianStrawther, .MIL⟩, ⟨daRonHolmes, .MIL⟩, ⟨tylerHerro, .DEN⟩,
   ⟨zekeNnaji, .BKN⟩, ⟨trevonBrazile, .BKN⟩, ⟨nolanTraore, .DEN⟩]

theorem denver_can_combine_salaries_to_get_under :
    legal season2026 books today denverGetsUnder = true := by decide +kernel

theorem denver_ends_under_first_apron :
    (side books denverGetsUnder .DEN).after < season2026.apron1 := by decide +kernel

/-- But in any trade that leaves Denver above the second apron, Denver can't combine
    salaries: if it sends two or more players and an incoming player needs two of them, the
    trade is illegal. -/
theorem denver_no_combining_if_still_over (t : Trade) (h2 : 2 ≤ (sends t .DEN).length)
    (hden : Team.DEN ∈ teams t) (hover : season2026.apron2 < (side books t .DEN).after)
    (hfit : (side books t .DEN).fitsAlone season2026 = false) :
    legal season2026 books today t = false := by
  cases hl : legal season2026 books today t
  · rfl
  · have hs := (legal_side hl hden).1
    have := apron2_no_aggregation season2026 (side books t .DEN) hover (by simp [side]; omega) hfit
    rw [this] at hs
    exact absurd hs (by decide)

/-! ## Who can trade for Jokić? -/

/-- Every package of at most `k` players from a roster. -/
def packages : List Player → Nat → List (List Player)
  | _, 0 => [[]]
  | [], _ => [[]]
  | p :: ps, k + 1 => (packages ps k).map (p :: ·) ++ packages ps (k + 1)

/-- Can `acq` get `target` in a two-team trade sending at most `k` of its players? -/
def anyDeal (acq : Team) (target : Player) (k : Nat) : Bool :=
  (packages (roster acq) k).any fun pkg =>
    !pkg.isEmpty && legal season2026 books today (⟨target, acq⟩ :: pkg.map (fun p => ⟨p, target.team⟩))

def allTeams : List Team :=
  [.ATL, .BOS, .BKN, .CHA, .CHI, .CLE, .DAL, .DEN, .DET, .GSW, .HOU, .IND, .LAC, .LAL, .MEM,
   .MIA, .MIL, .MIN, .NOP, .NYK, .OKC, .ORL, .PHI, .PHX, .POR, .SAC, .SAS, .TOR, .UTA, .WAS]

/-- Denver and these six teams are all over the first apron, so by
    `over_apron_trades_match_exactly` they could only swap Jokić ($59,033,114) for a
    package worth exactly that much. -/
theorem jokic_suitors_over_apron :
    [Team.DEN, .GSW, .MIN, .NYK, .OKC, .ORL, .PHX].all (fun t => decide (season2026.apron1 < books.payroll t)) = true := by
  decide

/-- Exactly six teams have no legal two-team trade for Jokić with up to four players:
    the Warriors, Timberwolves, Knicks, Thunder, Magic and Suns.

    This searches every package (about 1,940 per team), so it is checked by compiled
    evaluation (`native_decide`), which also trusts Lean's compiler. Everything else in
    this repo is checked by Lean's kernel. -/
theorem six_teams_cannot_trade_for_jokic :
    (allTeams.filter fun a => a != .DEN && !anyDeal a nikolaJokic 4) =
      [.GSW, .MIN, .NYK, .OKC, .ORL, .PHX] := by
  native_decide

end CapLab
