import CapLab.Certificate
import CapLab.Examples

/-!
# Prototypes: certificates and state updates on the Dec 8 league

Examples of the generic machinery in `CapLab/Certificate.lean` on the pinned snapshot
(`CapLab.Data`): a certificate for the Brooklyn split, and sequences of trades whose later
steps read the books the earlier ones left.
-/

namespace CapLab
open CapLab.Data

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
