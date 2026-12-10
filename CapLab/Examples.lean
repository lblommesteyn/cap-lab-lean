import CapLab.Theorems
import CapLab.Data
/-
  Real 2026-27 trades, checked by Lean on December 8, 2026.
-/
namespace CapLab
open CapLab.Data

/-! ## Steph Curry -/

/-- His extension makes him ineligible until Feb 12, 2027, the day after the Feb 11 deadline. -/
theorem curry_tradable_date : stephenCurry.tradableOn = 20270212 := rfl

/-- On any day up to and including the trade deadline, every trade that sends Curry
    anywhere, in any package, with any number of teams, with any cash or picks, is illegal. -/
theorem nobody_can_trade_for_curry_this_season (t : Trade) (x : Extras) (dest : Team) (day : Nat)
    (hday : day ≤ 20270211) (hm : ⟨stephenCurry, dest⟩ ∈ t) :
    legal season2026 books day t x = false :=
  not_tradable_blocks _ _ _ t _ hm (by simp [stephenCurry]; omega)

/-- Every team, listed. -/
def allTeams : List Team :=
  [.ATL, .BOS, .BKN, .CHA, .CHI, .CLE, .DAL, .DEN, .DET, .GSW, .HOU, .IND, .LAC, .LAL, .MEM,
   .MIA, .MIL, .MIN, .NOP, .NYK, .OKC, .ORL, .PHI, .PHX, .POR, .SAC, .SAS, .TOR, .UTA, .WAS]

theorem mem_allTeams (t : Team) : t ∈ allTeams := by cases t <;> decide

/-- The only "Stephen Curry" on any roster is the real record. -/
theorem only_one_curry :
    allTeams.all (fun tm => (books.roster tm).all (fun p => p.name != "Stephen Curry" || p == stephenCurry)) = true := by
  decide +kernel

/-- **Stronger**: no trade can move any player record named Stephen Curry before the
    deadline. A record that isn't the league's (say, Curry at $1 with no restriction) is
    rejected as unknown; the real one isn't tradable until Feb 12. -/
theorem no_record_named_curry_is_tradable (t : Trade) (x : Extras) (m : Move) (day : Nat)
    (hday : day ≤ 20270211) (hm : m ∈ t) (hname : m.player.name = "Stephen Curry") :
    legal season2026 books day t x = false := by
  cases hc : (books.roster m.player.team).contains m.player
  · exact unknown_player_blocks _ _ _ t m hm hc
  · have hin : m.player ∈ books.roster m.player.team := by simpa using hc
    have hall := only_one_curry
    simp only [List.all_eq_true] at hall
    have := hall m.player.team (mem_allTeams _) m.player hin
    have heq : m.player = stephenCurry := by simpa [hname] using this
    exact not_tradable_blocks _ _ _ t m hm (by rw [heq]; simp [stephenCurry]; omega)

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

theorem denver_over_first_apron : season2026.apron1 < books.payroll .DEN := by decide

/-- Counting the unlikely incentives of Cameron Johnson and Aaron Gordon, Denver's Apron Team
    Salary is over the second apron (reported about $2-3M over). -/
theorem denver_over_second_apron : season2026.apron2 < books.apronPayroll .DEN := by decide

/-- Denver starts above the second apron (Apron Team Salary, incentives included), and the
    aggregation ban looks at salary after the trade. This three-team deal combines five Denver
    salaries and is legal, because it takes Denver below the second apron (Gordon's incentive
    leaves with him): Gordon, Strawther and Holmes to Milwaukee for Herro; Nnaji and Brazile to
    Brooklyn for Traoré. -/
def denverGetsUnder : Trade :=
  [⟨aaronGordon, .MIL⟩, ⟨julianStrawther, .MIL⟩, ⟨daRonHolmes, .MIL⟩, ⟨tylerHerro, .DEN⟩,
   ⟨zekeNnaji, .BKN⟩, ⟨trevonBrazile, .BKN⟩, ⟨nolanTraore, .DEN⟩]

theorem denver_can_combine_salaries_to_get_under :
    legal season2026 books today denverGetsUnder = true := by decide +kernel

theorem denver_ends_under_second_apron :
    (side season2026 books today denverGetsUnder .DEN).afterApron < season2026.apron2 := by decide +kernel

/-- But in any trade that leaves Denver above the second apron, Denver can't aggregate:
    `rules1` is salary matching with the second-apron ban switched on exactly when Denver
    ends above that apron. If no plan passes it (and Denver can't fit in cap room), the trade
    is illegal. -/
theorem denver_no_combining_if_still_over (t : Trade) (hden : Team.DEN ∈ teams t)
    (hna : (side season2026 books today t .DEN).absorbs season2026 = false)
    (hfit : matchable ((side season2026 books today t .DEN).rules1 season2026)
      (side season2026 books today t .DEN).outs (side season2026 books today t .DEN).ins = false) :
    legal season2026 books today t = false := by
  have hne := apron2_no_aggregation season2026 .DEN _ hna hfit
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  exact side_problem_blocks hden (p := x) (by simp only [sideProblems, List.mem_append]; exact Or.inl (Or.inl hx))

/-! ## Separate matching (the Dec 8 audit's counterexamples) -/

/-- Brooklyn sends Mann ($15.5M) and Brown ($8.8M) to Atlanta for McCollum ($21.0M) and Dort
    ($17.7M). Pooled, Brooklyn's allowance is $33,383,000, short of $38,722,222; matched
    separately (Mann for McCollum, Brown for Dort) it works. -/
def brooklynSplit : Trade :=
  [⟨teranceMann, .ATL⟩, ⟨mikelBrownJr, .ATL⟩, ⟨cJMcCollum, .BKN⟩, ⟨luguentzDort, .BKN⟩]

theorem brooklyn_pooled_would_fail : tiered (15500000 + 8787000) < 21000000 + 17722222 := by decide
theorem brooklyn_split_is_legal : legal season2026 books today brooklynSplit = true := by decide +kernel

/-- Atlanta's old example (Daniels and Finney-Smith for Randle and Mann) is no longer legal:
    with its unlikely incentives (Dort, Wiggins) Atlanta would end over the first apron, so it
    gets 100% matching and would cross its hard cap. -/
def atlantaSplit : Trade :=
  [⟨dysonDaniels, .BKN⟩, ⟨dorianFinneySmith, .BKN⟩, ⟨juliusRandle, .ATL⟩, ⟨teranceMann, .ATL⟩]

theorem atlanta_split_now_illegal : legal season2026 books today atlantaSplit = false := by decide +kernel

/-- Oklahoma City sends Jalen Williams, Caruso and Clifford (acquired by trade, can't be
    aggregated until Jan 8) to Boston for Tatum. Williams and Caruso cover Tatum together;
    Clifford goes in a group of his own, so the restriction doesn't block the trade. -/
theorem clifford_does_not_block_okc :
    matchProblems season2026 .OKC (side season2026 books today
      [⟨jalenWilliams, .BOS⟩, ⟨alexCaruso, .BOS⟩, ⟨niqueClifford, .BOS⟩, ⟨jaysonTatum, .OKC⟩] .OKC) = [] := by
  decide +kernel

/-- Phoenix ($216.2M, over the first apron) sends Booker and Murray (just acquired, can't be
    aggregated until Feb 3) to Brooklyn for Porter and Randle, ending at $200.5M, under the
    apron. The apron test reads salary after the trade, so Phoenix gets expanded matching:
    Booker covers Porter, Murray alone covers Randle. -/
theorem phoenix_ends_under_apron_and_splits :
    legal season2026 books today
      [⟨devinBooker, .BKN⟩, ⟨dejounteMurray, .BKN⟩, ⟨michaelPorterJr, .PHX⟩, ⟨juliusRandle, .PHX⟩] = true := by
  decide +kernel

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

/-- Denver and these six teams are all over the first apron, so by
    `over_apron_trades_match_exactly` they could only swap Jokić ($59,033,114) for a
    package worth exactly that much. -/
theorem jokic_suitors_over_apron :
    [Team.DEN, .GSW, .MIN, .NYK, .OKC, .ORL, .PHX].all (fun t => decide (season2026.apron1 < books.payroll t)) = true := by
  decide

/-- Exactly eight teams have no legal two-team trade for Jokić with up to four players:
    the Cavaliers, Warriors, Rockets, Timberwolves, Knicks, Thunder, Magic and Suns. (Houston
    joined once the poison pill was enforced: every Houston package that matches his salary
    includes a player on a rookie scale extension, whom Denver, over the apron at 100%, would
    have to count at his averaged salary.)

    This searches every package (about 1,940 per team) and, for each, every way of
    splitting the salary matching into groups, so it is checked by compiled
    evaluation (`native_decide`), which also trusts Lean's compiler. Everything else in
    this repo is checked by Lean's kernel. -/
theorem eight_teams_cannot_trade_for_jokic :
    (allTeams.filter fun a => a != .DEN && !anyDeal a nikolaJokic 4) =
      [.CLE, .GSW, .HOU, .MIN, .NYK, .OKC, .ORL, .PHX] := by
  native_decide

/-! ## Existing exceptions, cash, picks and roster limits (Dec 8) -/

/-- Charlotte absorbs Jalen Brunson ($37,739,521) into its $40,770,520 exception from the LaMelo
    Ball trade, sending nobody back. It ends at $208,971,631 of Apron Team Salary, just under the
    first apron where it is hard-capped. It would have 16 players, so the trade is legal on
    condition of a waiver. -/
def charlotteGetsBrunson : Trade := [⟨jalenBrunson, .CHA⟩]

theorem charlotte_absorbs_brunson :
    status season2026 books today charlotteGetsBrunson = .conditional ∧
      rosterNeeds season2026 books today charlotteGetsBrunson = [.waive .CHA 1] := by decide +kernel

/-- Without its existing exceptions Charlotte couldn't: it sends no salary and has no cap room. -/
theorem charlotte_needs_the_exception :
    problems season2026 { books with tpe := fun _ => [] } today charlotteGetsBrunson = [.salaryMatching .CHA] := by
  decide +kernel

/-- Cleveland has sent $7,350,000 in cash this season, so it can send $1,145,000 more with its 2033
    second-round pick, not $1,145,001. -/
theorem cleveland_cash_limit :
    legal season2026 books today [] { cash := [⟨.CLE, .BKN, 1145000⟩], picks := [⟨⟨2033, 2, .CLE⟩, .CLE, .BKN, none⟩] } = true ∧
    problems season2026 books today [] { cash := [⟨.CLE, .BKN, 1145001⟩], picks := [⟨⟨2033, 2, .CLE⟩, .CLE, .BKN, none⟩] } =
      [.cashLimitSent .CLE] := by decide +kernel

/-- Boston finished 2024-25 above the second apron, so its 2032 first is frozen: no trade, with
    any players, cash or other picks, can move it. -/
theorem boston_2032_first_frozen (t : Trade) (x : Extras) (day : Nat) (m : PickMove)
    (hm : m ∈ x.picks) (hp : m.pick = ⟨2032, 1, .BOS⟩) : legal season2026 books day t x = false :=
  frozen_first_blocks _ _ _ t x m hm (by rw [hp]) (by rw [hp]; decide)

/-- Portland holds Orlando's 2028 first, so Orlando can't trade its 2027 first: it would have no
    first in 2027 or 2028 (the Stepien rule). -/
theorem orlando_cannot_trade_2027_first :
    problems season2026 books today [] { picks := [⟨⟨2027, 1, .ORL⟩, .ORL, .BKN, none⟩] } = [.stepien .ORL] := by
  decide +kernel

end CapLab
