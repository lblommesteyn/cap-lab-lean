# Cap Lab in Lean

[![Lean proofs check](https://github.com/lblommesteyn/cap-lab-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/lblommesteyn/cap-lab-lean/actions/workflows/lean.yml)

The NBA's 2026-27 trade rules, formalised in [Lean 4](https://lean-lang.org), with machine-checked proofs about them and real trades checked against them.

This is the formal core of **[Cap Lab](https://lblommesteyn.github.io/cap-lab/)**, a site that finds every legal trade for any player. The website runs a JavaScript engine; this repo states the same rules in Lean and proves that the two agree on hundreds of trades.

## What's in it

| File | What it is |
|---|---|
| [`CapLab/Rules.lean`](CapLab/Rules.lean) | The rules: salary matching, cap-room absorption (with the $250K cushion), the minimum-salary exception, the first-apron 100% rule, the second-apron aggregation ban (judged after the trade; sending several players is fine as long as no incoming player needs two outgoing salaries combined), hard caps, trade-eligibility dates, the no-aggregation window for recently acquired players and the trade deadline. `legal` decides a trade; `problems` lists every rule it breaks. |
| [`CapLab/Theorems.lean`](CapLab/Theorems.lean) | Proofs about the rules themselves, for every possible trade. |
| [`CapLab/Examples.lean`](CapLab/Examples.lean) | Real trades and claims about the league on Dec 8, 2026. |
| [`CapLab/Data.lean`](CapLab/Data.lean) | Generated: all 30 payrolls, 25 hard caps, 435 player contracts (waived contracts excluded) and the trade restrictions. |
| [`CapLab/CrossCheck.lean`](CapLab/CrossCheck.lean) | Generated: 300 distinct random trades judged by the website's engine. The file only compiles if Lean's rules reach the same verdict on every one. |

## Proved

**About the rules** (for every trade, not just the ones we tried):

- **The matching allowance never goes down.** Below the first apron a team may take back the greater of (the lesser of 200% + $250K and what it sends + $9.1M) and 125% + $250K, so sending more salary never lets it take back less (`tiered_monotone`). The formula reproduces the Pacers' Siakam trade exactly (`siakam_example`).
- **A team over the first apron can't add salary in a trade** (`over_apron1_cannot_add_salary`).
- **No matched trade can push a team over its hard cap.** Crossing the first apron already triggers 100% matching, so the hard-cap check only matters when a team takes in minimum contracts, which need no matching (`hard_cap_never_crossed`, `hard_cap_check_redundant`).
- **Two teams over the first apron can only trade if the salaries match to the dollar**, apart from minimum contracts (`over_apron_trades_match_exactly`). Each can take back at most what it sends, so each side's outgoing salary bounds the other's.
- **A team that would end a trade above the second apron can't combine salaries** (`apron2_no_aggregation`): it can send several players, but each incoming player must be covered by a single outgoing salary. The test is post-trade salary, so a team above the apron can still combine salaries in a deal that takes it below.

**About the league on Dec 8, 2026:**

- **Nobody can trade for Steph Curry this season.** Any trade that includes him, on any day up to the Feb 11 deadline, in any package, is illegal (`nobody_can_trade_for_curry_this_season`).
- **Tatum for Thybulle breaks three rules at once**: Lakers salary matching, the Lakers' hard cap, and Thybulle can't be traded until Dec 15. Tatum for Vanderbilt is still illegal. Add Luka Dončić and it's legal.
- **Denver can combine salaries, but only to get under.** It starts above the second apron, and the aggregation ban looks at salary *after* the trade: a three-team deal sending five Denver players out is legal because it takes Denver below both aprons (`denver_can_combine_salaries_to_get_under`). In any trade that leaves Denver above the second apron, no incoming player can be paid for with two Denver salaries combined (`denver_no_combining_if_still_over`).
- **Exactly six teams have no legal two-team trade for Nikola Jokić** sending up to four players: the Warriors, Timberwolves, Knicks, Thunder, Magic and Suns (`six_teams_cannot_trade_for_jokic`). All six are over the first apron, like Denver, so they'd need a package worth exactly $59,033,114.

## Build

```sh
# install Lean: https://lean-lang.org/install
lake build
```

`lake build` succeeding means every theorem above is proved and all 300 cross-checks agree. There is no `sorry`. Every theorem is checked by Lean's kernel using only Lean's standard axioms, except `six_teams_cannot_trade_for_jokic`: it searches about 11,000 packages, so it uses `native_decide` (compiled evaluation), which additionally trusts Lean's compiler. Run `#print axioms` on any theorem to see exactly what it relies on.

## Corrections

Formalising the rules is only as good as the reading of the CBA behind them. An independent audit against the Hoops Rumors CBA glossaries found these errors in the first version (Dec 8, 2026), all now fixed in the Lean rules, the website engine and the z3 encoding:

- **Matching formula.** It was encoded as three tiers by outgoing salary. The CBA's rule is "the greater of (the lesser of 200% + $250K and outgoing + $7.5M indexed) and 125% + $250K". The tiered version produced a $250K "cliff" at $9.1M that does not exist in the CBA, so the earlier `matching_not_monotone` theorem was a fact about the encoding, not the rules. It is replaced by `tiered_monotone`.
- **Second-apron aggregation** was tested on salary before or after the trade; the ban applies to salary after it. `denver_cannot_combine_salaries` was false and is replaced by `denver_can_combine_salaries_to_get_under`.
- **Minimum contracts** can be acquired without salary matching; this was missing. The hard-cap and apron-matching theorems now say so explicitly.
- **Cap room** allows ending up to $250K over the cap; this was missing.
- **Trade deadline**: trades after Feb 11, 2027 were not blocked.
- **Aggregation** was modelled as "sends two or more players". It means combining two or more outgoing salaries to cover one incoming player; several players can go out if each incoming one fits under a single outgoing salary.
- **Waived and stretched contracts** (31, e.g. Damian Lillard on Milwaukee, Bradley Beal on Phoenix) were listed as tradable players. They are dead money and are now removed, using Basketball-Reference's own marking.
- **Hard caps** now follow the Hoops Rumors 2026/27 tracker (25 teams): Milwaukee and New Orleans added, Cleveland at the first apron.
- **Cross-checks**: the random-trade generator cycled, so the original 300 cases contained only 65 distinct trades. They are now 300 distinct trades.

Found another? Open an issue.

## Data

`data/snapshot-2026-12-08.json` is the exact snapshot the website used. A contract counts as a minimum contract when it runs two years or fewer and either its salary is exactly on the 2026-27 minimum scale, or the player signed after opening night (a prorated minimum, from Basketball-Reference's transactions page) at no more than the top minimum salary. Regenerate `Data.lean` and `CrossCheck.lean` with:

```sh
node tools/export.mjs <path-to-cap-lab-site> 300
```

Sources: contracts from Basketball-Reference (including which contracts are waived); official cap totals and dead money from Spotrac; trade restrictions, minimum salary scale and hard caps from Hoops Rumors.

## What's not modelled

Draft picks and cash; existing trade exceptions and absorbing players into the non-taxpayer MLE or room exception; sign-and-trades; trade kickers and the poison-pill rule; the ban on reacquiring a traded player; hard caps triggered by a trade itself; roster limits; no-trade clauses. The $9.1M matching buffer is the $7.5M figure grown with the cap, not a published number. The rules are written from the CBA's structure as described by Hoops Rumors, not copied from its text.
