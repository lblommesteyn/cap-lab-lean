# Cap Lab in Lean

[![Lean proofs check](https://github.com/lblommesteyn/cap-lab-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/lblommesteyn/cap-lab-lean/actions/workflows/lean.yml)

The NBA's 2026-27 trade rules, formalised in [Lean 4](https://lean-lang.org), with machine-checked proofs about them and real trades checked against them.

This is the formal core of **[Cap Lab](https://lblommesteyn.github.io/cap-lab/)**, a site that finds every legal trade for any player. The website runs a JavaScript engine; this repo states the same rules in Lean and proves that the two agree on hundreds of trades.

## What's in it

| File | What it is |
|---|---|
| [`CapLab/Rules.lean`](CapLab/Rules.lean) | The rules: salary matching with the 2026-27 tiers, cap-room absorption, the first-apron 100% rule, the second-apron aggregation ban, hard caps, trade-eligibility dates and the no-aggregation window for recently acquired players. `legal` decides a trade; `problems` lists every rule it breaks. |
| [`CapLab/Theorems.lean`](CapLab/Theorems.lean) | Proofs about the rules themselves, for every possible trade. |
| [`CapLab/Examples.lean`](CapLab/Examples.lean) | Real trades and claims about the league on Dec 8, 2026. |
| [`CapLab/Data.lean`](CapLab/Data.lean) | Generated: all 30 payrolls, 23 hard caps, 466 contracts and 118 trade restrictions. |
| [`CapLab/CrossCheck.lean`](CapLab/CrossCheck.lean) | Generated: 300 random trades judged by the website's engine. The file only compiles if Lean's rules reach the same verdict on every one. |

## Proved

**About the rules** (for every trade, not just the ones we tried):

- **The matching rule has cliffs.** Sending $9,100,000 lets a team below the apron take back $18,450,000. Sending one dollar more allows only $18,200,001. Same at $35.2M (by $50,000). So "send more, take back more" is false (`matching_not_monotone`).
- **A team over the first apron can't add salary in a trade** (`over_apron1_cannot_add_salary`).
- **No trade can push a team over its hard cap.** Crossing the first apron already triggers 100% matching, so for trades the hard-cap check is redundant (`hard_cap_never_crossed`, `hard_cap_check_redundant`).
- **Two teams over the first apron can only trade if the salaries match to the dollar** (`over_apron_trades_match_exactly`). Each can take back at most what it sends, so each side's outgoing salary bounds the other's.
- **A team that would end a trade above the second apron can only send one salary in it** (`apron2_no_aggregation`). The test is post-trade salary, so a team above the apron can still aggregate in a deal that takes it below.

**About the league on Dec 8, 2026:**

- **Nobody can trade for Steph Curry this season.** Any trade that includes him, on any day up to the Feb 11 deadline, in any package, is illegal (`nobody_can_trade_for_curry_this_season`).
- **Tatum for Thybulle breaks three rules at once**: Lakers salary matching, the Lakers' hard cap, and Thybulle can't be traded until Dec 15. Tatum for Vanderbilt is still illegal. Add Luka Dončić and it's legal.
- **Denver can combine salaries, but only to get under.** It starts above the second apron, and the aggregation ban looks at salary *after* the trade: a three-team deal sending five Denver players out is legal because it takes Denver below both aprons (`denver_can_combine_salaries_to_get_under`). Any trade that leaves Denver above the second apron can send only one Denver player (`denver_one_salary_if_still_over`).
- **Exactly six teams have no legal two-team trade for Nikola Jokić** sending up to four players: the Warriors, Timberwolves, Knicks, Thunder, Magic and Suns (`six_teams_cannot_trade_for_jokic`). All six are over the first apron, like Denver, so they'd need a package worth exactly $59,033,114.

## Build

```sh
# install Lean: https://lean-lang.org/install
lake build
```

`lake build` succeeding means every theorem above is proved and all 300 cross-checks agree. There is no `sorry`. Every theorem is checked by Lean's kernel using only Lean's standard axioms, except `six_teams_cannot_trade_for_jokic`: it searches about 11,000 packages, so it uses `native_decide` (compiled evaluation), which additionally trusts Lean's compiler. Run `#print axioms` on any theorem to see exactly what it relies on.

## Data

`data/snapshot-2026-12-08.json` is the exact snapshot the website used. Regenerate `Data.lean` and `CrossCheck.lean` with:

```sh
node tools/export.mjs <path-to-cap-lab-site> 300
```

Sources: contracts from Basketball-Reference; official cap totals and dead money from Spotrac; trade restrictions from Hoops Rumors; hard caps from the JJNBA tracker.

## What's not modelled

Draft picks and cash, trade exceptions, sign-and-trades, roster limits, no-trade clauses, minimum-salary exceptions to aggregation, and in-season changes after Dec 8. The matching breakpoints ($9.1M, $35.2M) are the 2026-27 figures used across public trade tools; the rules are written from the CBA's structure, not copied from its text.
