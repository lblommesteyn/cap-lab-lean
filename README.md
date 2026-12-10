# Cap Lab in Lean

[![Lean proofs check](https://github.com/lblommesteyn/cap-lab-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/lblommesteyn/cap-lab-lean/actions/workflows/lean.yml)

The NBA's 2026-27 trade rules, formalised in [Lean 4](https://lean-lang.org), with machine-checked proofs about them and real trades checked against them.

This is the formal core of **[Cap Lab](https://lblommesteyn.github.io/cap-lab/)**, a site that finds every legal trade for any player. The website runs a JavaScript engine; this repo states the same rules in Lean, proves facts about them, checks hand-built cases taken from the CBA text, and checks that the two implementations agree on hundreds of trades.

## What's in it

| File | What it is |
|---|---|
| [`CapLab/Rules.lean`](CapLab/Rules.lean) | The rules. Salary matching is group by group: a team's outgoing players split into separate traded player exceptions, each covering the incoming players assigned to it, and the aggregation limits (second apron, recently acquired players, minimum contracts) apply to each group. A minimum contract can come in under the minimum-salary exception or join a group, and cap room can be combined with the minimum exception. A team that used the taxpayer MLE this season gets 100% + $250K instead of expanded matching (2(e)(2)(iii)(B)). The first-apron test reads salary after the trade. Dates outside the 2026-27 league year are rejected. Existing traded player exceptions can absorb incoming players, cash is limited, draft picks follow ownership, the seven-year rule, frozen firsts and the Stepien rule, and roster limits give a separate verdict (`status`). Plus cap room with the $250K cushion, the minimum-salary exception, first-apron 100% matching, hard caps, trade-eligibility dates, the deadline (each team can trade again once its season ends; expiring contracts can't), and checks that every player is the league's own record. `problems` lists every rule a trade breaks; `legal` means the list is empty. |
| [`CapLab/Theorems.lean`](CapLab/Theorems.lean) | Proofs about the rules themselves, for every possible trade, including that the matching search is sound and complete. |
| [`CapLab/Fixtures.lean`](CapLab/Fixtures.lean) | Hand-built cases in a small made-up league, one rule each, with answers worked out from the CBA text rather than from either implementation, including existing exceptions, cash, picks and roster limits. |
| [`CapLab/Examples.lean`](CapLab/Examples.lean) | Real trades and claims about the league on Dec 8, 2026. |
| [`CapLab/Data.lean`](CapLab/Data.lean) | Generated: all 30 payrolls, 25 hard caps, 436 player contracts (waived contracts excluded), the trade restrictions, 64 existing traded player exceptions, cash sent and received so far, all 420 future picks and the 4 frozen firsts. |
| [`CapLab/CrossCheck.lean`](CapLab/CrossCheck.lean) | Generated: 300 trades judged by the website's engine (about 25% built near the matching boundary, 15% around an existing exception, 63 with draft picks, 49 with cash, spread over six dates from Dec 8 to after the Finals), each with the website's verdict: legal (91), conditional on a roster move (57) or illegal (152). The file only compiles if Lean's `status` agrees on every one. Plus, for every team, the drafts where the website's Stepien check finds a gap before any trade. This shows agreement, not correctness; that's what the fixtures are for. |
| [`CapLab/MatchCheck.lean`](CapLab/MatchCheck.lean) | Generated: 200 random salary-matching problems (exact-dollar boundaries, minimum contracts, existing exceptions, every combination of limits) judged by the website's fast partition search. Lean's own `matchable` must reach the same verdict on each. |
| [`CapLab/CertCheck.lean`](CapLab/CertCheck.lean) | Generated: for each of the 148 cross-check trades the website finds legal or conditional, the website's own matching plan as a certificate (83 absorb a player into an existing exception). Lean proves each of these trades legal by checking its plan in one pass (`legal_of_cert`), without the matching search. |
| [`CapLab/Certificate.lean`](CapLab/Certificate.lean) | The certificate machinery, reading no data: `checkTradeCert`, `legal_of_cert` and `legal_iff_cert`; `Books.apply`, `Books.step` and `legalSeq`; and the lemmas a downloaded certificate states its verdict with (`status_legal_of_cert`, `status_conditional_of_cert`, `illegal_of_other`, `illegal_of_match`, `legalSeq_cons`). |
| [`CapLab/Prototype.lean`](CapLab/Prototype.lean) | Examples of that machinery on the Dec 8 league: the Brooklyn split's certificate, Dallas flipping a pair too soon, hard caps and exceptions carried forward. |
| [`tools/check-cert.sh`](tools/check-cert.sh) | Checks a certificate downloaded from the website (see below). |
| [`site/`](site) | The pinned copy of the website's engine, pick rules (`picks.js`) and data that CI regenerates the generated files from. |

## Proved

**About the rules** (for every trade, not just the ones we tried):

- **The matching search is exactly the rule** (`matchable_iff`). The rule is stated as "some way of splitting the trade into exceptions works" (`Matchable`), where an incoming player can also be absorbed into one of the team's existing exceptions; the checker tries every split, and is proved to say yes exactly when such a split exists.
- **Existing exceptions are never combined** (`one_exception_per_player`): a team sending nobody can take in a player exactly when one exception alone fits him. An exception absorbs its amount plus $250K below the first apron, its amount above it (`tpe_room`).
- **The matching allowance never goes down** (`tiered_monotone`), and **matching salaries separately never allows less than matching them together** (`tiered_split`). The formula reproduces the Pacers' Siakam trade exactly (`siakam_example`), and the $9,096,000 buffer is derived from the cap with the same rounding that gives the published 2025-26 figure (`buffer_2026_27`, `buffer_2025_26`).
- **At 100% matching, however a trade is split, a team takes back no more than it sends**, when no minimum contracts come in and no player goes into an existing exception (`plan_100`). From it:
  - **A team over the first apron can't add salary in a trade** (`over_apron1_cannot_add_salary`).
  - **No matched trade can push a team over its hard cap**, so the hard-cap check only matters when minimum contracts come in or a player with unlikely incentives moves (matching compares salaries; incentives count toward the apron) (`hard_cap_never_crossed`, `hard_cap_check_redundant`).
  - **Two teams over the first apron can only trade if the salaries match to the dollar**, apart from minimum contracts (`over_apron_trades_match_exactly`).
- **A team that would end a trade above the second apron can't aggregate** (`apron2_no_aggregation`).
- **A checked certificate proves a trade legal, and every legal trade has one** (`legal_iff_cert`), cash and picks included. A certificate is one matching plan per team, with players absorbed into existing exceptions labelled by exception; it is checked against every limit at once, while the rules apply the limits one at a time. The step between them is proved: a plan that passes stricter limits passes weaker ones (`groupOK_weaken`), so `legal_of_cert` needs only the certificate check and the rules other than matching (`otherProblems`).
- **Cash**: a team above the second apron after a trade can't send cash in it (`cash_over_second_apron_blocks`), and cash over the season's limit, counting what was sent before, is illegal (`cash_limit_blocks`). Sending cash hard-caps a team at the second apron or stricter (`step_cash_hard_caps`).
- **Picks**: no trade can send a pick more than seven drafts ahead (`seven_year_rule`), a pick the team doesn't hold (`pick_not_held_blocks`), or a frozen first (`frozen_first_blocks`).
- **Roster limits never make a trade illegal**: `status` is illegal exactly when `legal` is false (`status_illegal_iff`), and conditional exactly when the trade is legal but needs a waiver or signings (`status_conditional_iff`).
- **Exceptions only shrink**: after a trade no exception is larger or lasts longer than one the team had (`step_tpe_le`, from `consume_le`).
- **`legal` means no problems** (`legal_iff_no_problems`); **any trade with a player before his trade date is illegal** (`not_tradable_blocks`); **made-up player records are rejected** (`unknown_player_blocks`); **the empty trade is illegal** (`empty_trade_illegal`); **no trade is legal on a day that isn't on the calendar** (`bad_date_illegal`).

**About the league on Dec 8, 2026:**

- **Nobody can trade for Steph Curry this season.** Any trade that includes him, on any day up to the Feb 11 deadline, in any package, with any cash or picks, is illegal (`nobody_can_trade_for_curry_this_season`). This holds for any player record named Stephen Curry, not just the official one: a made-up record (say, Curry at $1) is rejected as unknown (`no_record_named_curry_is_tradable`).
- **Tatum for Thybulle breaks three rules at once**: Lakers salary matching, the Lakers' hard cap, and Thybulle can't be traded until Dec 15. Tatum for Vanderbilt is still illegal. Add Luka Dončić and it's legal.
- **Denver can combine salaries, but only to get under.** It starts above the first apron (just under the second, now that payroll is added up from contracts), and the aggregation ban looks at salary *after* the trade: a three-team deal sending five Denver players out is legal because it takes Denver below both aprons (`denver_can_combine_salaries_to_get_under`). In any trade that leaves Denver above the second apron, no incoming player can be paid for with two Denver salaries combined (`denver_no_combining_if_still_over`).
- **Matching in separate groups opens real trades**: Brooklyn can send Terance Mann and Mikel Brown Jr. to Atlanta for CJ McCollum and Lu Dort, which fails if the salaries are pooled (`brooklyn_split_is_legal`, `brooklyn_pooled_would_fail`). Atlanta's earlier example (Daniels and Finney-Smith for Randle and Mann) is no longer legal once Atlanta's unlikely incentives count: it would end over the first apron and its hard cap (`atlanta_split_now_illegal`). Oklahoma City's recently acquired Nique Clifford doesn't stop it combining Jalen Williams and Alex Caruso for Jayson Tatum (`clifford_does_not_block_okc`). Phoenix, over the first apron, can send Devin Booker and Dejounte Murray to Brooklyn for Michael Porter Jr. and Julius Randle: the deal takes it under the apron, so it gets expanded matching group by group (`phoenix_ends_under_apron_and_splits`).
- **Charlotte can absorb Jalen Brunson into its $40.8M exception from the LaMelo Ball trade**, sending nobody back, on condition of a waiver (16 players) (`charlotte_absorbs_brunson`); without its exceptions it couldn't (`charlotte_needs_the_exception`), and $3,030,999 of the exception is left afterwards (`charlotte_exception_used`).
- **Cleveland can still send $1,145,000 in cash this season, not $1,145,001** (`cleveland_cash_limit`). **Boston's 2032 first is frozen**: no trade can move it (`boston_2032_first_frozen`). **Orlando can't trade its 2027 first**: Portland holds its 2028 first, so the Stepien rule blocks it (`orlando_cannot_trade_2027_first`).
- **Exactly eight teams have no legal two-team trade for Nikola Jokić** sending up to four players: the Cavaliers, Warriors, Rockets, Timberwolves, Knicks, Thunder, Magic and Suns (`eight_teams_cannot_trade_for_jokic`). Houston joined once the poison pill was enforced: its packages that match his salary include a player on a rookie scale extension, whom Denver would have to count at his averaged salary.. Six are over the first apron, like Denver, so they'd need a package worth exactly $59,033,114. Cleveland is about $30K under it but hard-capped there, which leaves it the same problem.

## Build

```sh
# install Lean: https://lean-lang.org/install
lake build
```

`lake build` succeeding means every theorem above is proved, every fixture gives the CBA's answer, all 300 cross-checks agree and every certificate checks. A clean build takes about 40 seconds. CI also regenerates the generated files from `site/` and fails if they differ from the committed ones. There is no `sorry`. Every theorem is checked by Lean's kernel using only Lean's standard axioms, except `eight_teams_cannot_trade_for_jokic`: it searches about 11,000 packages and every way of splitting each, so it uses `native_decide` (compiled evaluation), which additionally trusts Lean's compiler. Run `#print axioms` on any theorem to see exactly what it relies on.

## Check a certificate

On the website, any trade in the Trade Machine (Share, then **Lean certificate**) and any plan from the planner (**Download Lean certificate**) downloads as a `.lean` file. To check one:

```sh
lake build                                     # once, in this repo
tools/check-cert.sh ~/Downloads/cap-lab-trade-BKN-ATL-2026-12-10.lean
# OK cap-lab-trade-BKN-ATL-2026-12-10.lean (0s): CapLab.status season books day trade extras = .legal
```

(`lake env lean <file>` checks it too; the script also refuses a file that imports anything but `CapLab.Certificate` or uses `sorry`, `native_decide`, new axioms, options or macros, and checks that the main theorem relies only on Lean's three standard axioms.) A certificate takes well under two seconds.

**What a certificate contains.** It doesn't use `CapLab.Data` (the pinned Dec 8 snapshot). It defines its own books from the website's live data, restricted to what the trade needs: the rosters of the teams in it (each player's salary, trade date, aggregation date, minimum-contract flags, last season, unlikely incentives, poison-pill trade salary), their Team Salary and Apron Team Salary, hard caps, taxpayer MLE, the day each season ends, existing traded player exceptions and cash sent and received so far; the picks those teams hold, owe or count on and any pick in the trade; and the frozen firsts. Then the date, the trade, its cash and picks, and:

- **A legal trade**: the website's matching plan for each team as a certificate (`cert`), `checkTradeCert … = true` and `otherProblems … = []`, both by `decide +kernel`; `legal … = true` by `legal_of_cert`, so the exponential matching search never runs; and `status … = .legal`, or `.conditional` with the roster move it needs, as the website showed.
- **An illegal trade**: one rule the website says it breaks, shown to be among Lean's problems: a rule other than matching directly (`illegal_of_other`), or a salary-matching failure by searching that one team's side (`illegal_of_match`); then `legal … = false` and `status … = .illegal`.
- **A plan**: for each step, its certificate on the books `Books.step` leaves after the steps before it (so Lean, not the website, computes the state: players moved and their new aggregation dates, payrolls, hard caps triggered, exceptions used, cash, picks), the step's verdict, and theorems that Lean's books after the step agree with the website planner's (Team Salary, Apron Team Salary, hard cap, exception amounts, cash); then `legalSeq … = true` in date order, built from the steps by `legalSeq_cons`, and the goal (the targets end on the team).

**What it doesn't prove.** That the data is right: the books are the website's, from public sources. The website's payroll ranges (its "close call" or uncertain verdict) aren't in Lean, so a certificate is for the website's point estimates; the header says when the website showed a close call. And everything under "What's not modelled" below.

The certificates are written by `site/lean-cert.js`, the same module the website runs and `tools/export.mjs` uses for `Data.lean`, so the generated files and the downloads can't drift. CI builds certificates for 24 random real trades (legal, conditional and illegal, some with cash or picks, over several dates) and three planner plans with `tools/gen-certs.mjs`, and checks each with `tools/check-cert.sh`. Before committing, 300 more trades from another seed were checked the same way: Lean agreed with the website on every verdict (119 illegal trades proved by a rule other than matching, 37 by a matching failure), and on every plan Lean's books after each step matched the planner's.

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

A second audit (also Dec 8) checked the rules against the CBA text itself and found:

- **Pooled matching.** All outgoing salary was matched as one exception. The CBA lets a team use several at once (6(j)(1)(i), one per outgoing player, or aggregated groups), which allows more: Atlanta's Daniels + Finney-Smith for Randle + Mann was wrongly rejected. Matching is now a search over every split, proved sound and complete (`matchable_iff`).
- **Recently acquired players** blocked aggregation for the whole trade. The CBA restricts only that player's own salary (6(j)(4)(i)); the rest of the team can still aggregate.
- **Minimum contracts in aggregation** (6(j)(4)(ii)) were missing: outside Dec 15 to the deadline, three or more salaries aggregated for fewer players may include only one minimum contract. "Minimum salary" (any length) and "minimum contract you can acquire without matching" (two years or fewer) are now separate fields.
- **Apron salary vs cap salary.** The aprons and hard caps read Apron Team Salary, which differs from Team Salary (2(e)(1)). They are now separate fields; our sources publish only Team Salary, so the data uses it for both.
- **Made-up records, empty trades, duplicates by name, sending more than a team's payroll**: all accepted before. Trades now must use the league's records, duplicates are checked by player ID, and the rest are problems.
- **Calendar.** After the deadline every team waited for the end of the Finals. Each team can trade once its own season ends, except players in the last year of their contract (8(c)). The two-month aggregation limit lifts from the day before the deadline for players acquired by Dec 16.
- **The buffer** is now derived from the cap (it was a hardcoded number). It was already right.
- **Cross-checks** used a biased shuffle, one date, and nothing near the matching boundary, and CI didn't regenerate them. All fixed, and hand-built fixtures now check the rules against the CBA independently.

A third audit (Dec 8) found these, now fixed:

- **The z3 deal builder still used the old pooled rules.** It now encodes matching groups, per-group aggregation limits, the minimum-contract choice and apron salary, the same rules as the engine. Checked on 200 random trades: z3 and the engine agree on every one.
- **The first-apron test also looked at salary before the trade.** With separate groups that matters: a team ending under the apron can take back more than it sends in one group. Now after-only, as 6(j)(3) says; the apron theorems are re-proved.
- **Minimum contracts were always sent through the minimum exception.** Sometimes counting them in a traded player exception is what makes a trade legal (a 3-for-3 instead of a 3-for-1 under 6(j)(4)(ii)). It's now a choice the search makes.
- **On the website:** single-team checks wrongly applied the "nobody is traded" test, which broke salary dumps; the sell search still blocked any package with a recently acquired player; multi-team searches kept only the first routing between teams (now every routing, the most even one shown); the get-under search pruned deals across partners and cut the list to 14 (now per partner, nothing cut); the z3 "proven" flag could be set with a gap still open; and `validateTrade` accepted made-up players, players nobody sends, duplicate teams and invalid salaries.
- **Dates outside the league year** were evaluated with this season's books. They're now rejected.

A fourth audit (Dec 8) found these, now fixed:

- **Cap room and the minimum exception** were treated as either-or. 6(j)(1)(v) bars combining room with traded player exceptions, not with the minimum exception, so a team can absorb one player into room and take a minimum contract on top.
- **The taxpayer MLE** was missing. A team that signed someone with it can't use expanded matching for the rest of the season (2(e)(2)(iii)(B)). Per Hoops Rumors' July tracker that's Golden State and Houston; Phoenix's second-apron cap came from sending cash, so the Phoenix example stands.
- **On the website:** the engine checked that players existed but then used the caller's copy of the record, so a changed salary, flag or name (e.g. Curry's ID under another name, dodging his trade restriction) got through. It now resolves every player to the league's record. Searches skipped sending nobody back. And z3 dropped untradable targets instead of reporting no deal, and ignored the calendar and payroll limits. z3 now encodes these, every model it returns is re-checked, and a rejected one is excluded and the question asked again. It agrees with the engine on 900 random trades over six dates.
- **Testing:** a differential test compares the website's fast matching search with a brute-force transcription of the Lean spec on thousands of random cases (exact-dollar boundaries, minimum contracts, every combination of limits) on every deploy.

The website's get-under search is now labelled a heuristic: every deal it shows is legal, but its pruning can miss the cheapest.

A fifth audit (Dec 8) found these, now fixed:

- **The website's whole-trade validator** accepted a one-team "trade", a player sent to nobody, and a team that doesn't exist. A trade now needs two or more real teams, every team listing who it gets, and every player going to exactly one other team; single-team what-ifs use a separate mode.
- **z3's search** moved its lower bound on a timeout as well as on a proof, which could wrongly rule out deals. Now only a proof moves it, and a timeout ends the search as unproven. Outgoing players can also be left out of every matching group, as in Lean.

Testing is now three-way: the website's matching search against a brute-force copy of the Lean spec (thousands of cases on every deploy), against Lean itself (`MatchCheck.lean`), and the z3 encoding against the engine (random trades on every deploy).

A sixth audit (Dec 8) judged this ready to publish as a bounded formalization of salary matching, and found small gaps, now fixed: the website rejects hostile team codes (e.g. `toString`) and impossible dates instead of crashing or accepting them; the z3 agreement test fails on a timeout or solver error instead of counting it as agreement, and z3 is now required (the website repo's CI installs it and runs every test); and z3's "best deal for you" is confirmed by asking for a strictly better one and getting a proof that none exists.

A seventh audit (Dec 9) found four small gaps, now fixed. Lean compared dates as numbers, so `20261399` counted as inside the league year: `validDate` now checks for a real calendar day (leap years included), an impossible day is a `badDate` problem, and `bad_date_illegal` proves no trade is legal on one; this matches the website. The website now checks the shape of every input before reading it (a team code given as a list, `incoming` as an object, a `NaN` or negative total) and rejects malformed input instead of accepting it or crashing. The z3 agreement test treats any z3 crash as a failure even if z3 printed `sat` first. And the website now tests its optimiser itself: on small made-up leagues every trade is tried by brute force, and z3's best deal, its proven bounds, protected players, required targets and timeouts must match. That test found a real bug, now fixed: z3 applied a team's hard cap even when the team wasn't in the deal, so a hard-capped team already over its line (possible with stale books) blocked every deal. No real team was over its line, so no live result was affected.

An eighth audit (Dec 9) called this a stable release candidate within its documented scope and found two gaps on the website, now fixed. The trade machine passed every selected team to the validator, so a selected team that sends and receives nobody could still fail the trade (a hard cap, for example); the website now drops such teams before checking, as Lean's `teams` always did. And the optimiser tests used the z3 command line, not the solver the website runs: they now also run the website's own z3 WebAssembly build (`z3-built.wasm`, called exactly as the browser calls it), against brute force and against the command line on real searches.

## Certificates

The website reports how it matched salaries: which outgoing players cover which incoming ones (`validateTrade(...).perTeam[i].groups`). `tools/export.mjs` turns that plan into a Lean certificate for each of the 143 legal cross-check trades, 30 of which have a team absorbing salary into cap room (a room team's plan isn't read). `CertCheck.lean` proves each trade legal with `legal_of_cert`: the kernel checks every plan in one pass and the non-matching rules directly, with no search, so a wrong plan from the website fails the build. `cert_of_legal` is the converse: every legal trade has a certificate. One detail it had to handle: when the recently-acquired stage of the rules fails it names the players who block it, so a side with none of them would report nothing; that can't happen, since without such a player the stage is the same as the one before (`matchable3_of_nil`).

Data review (Dec 9). Every team's books were checked against Fanspo, SalarySwish, Hoops Rumors and team reporting. The website now carries each player's unlikely incentives (28 players on 17 teams; they count toward Apron Team Salary, not Team Salary) and 46 sourced corrections to Basketball-Reference figures. Lean follows: `Player.unlikely`, and a side's apron salary moves by salary plus incentives (`Side.outA`, `Side.innA`), so a traded player's incentives leave with him. Consequences: Denver is over the second apron (`denver_over_second_apron`) and its five-salary deal now gets it under the second apron, not the first (`denver_ends_under_second_apron`); Atlanta's split example is illegal and Brooklyn's replaces it; and the apron theorems (`over_apron1_cannot_add_salary`, `hard_cap_never_crossed`, `hard_cap_check_redundant`, `over_inn_le_out`, `over_apron_trades_match_exactly`) now also assume no player with unlikely incentives moves, because matching compares salaries while incentives count toward the apron. The teams with no Jokić deal were unchanged by that review.

Review (Dec 10). Four changes. (1) The poison pill is modelled: `Player.tradeSalary` is what the receiving team counts for matching and cap room (`Player.inSalary`), the average of this season and the extension years for a rookie scale extension that hasn't started; the website now enforces it too (it was only a warning), and Houston joins the teams with no Jokić deal. (2) `legalSeq` requires trades in date order (`legalSeq_ordered`), so a sequence can't run the league's books out of order (`dallas_out_of_order_rejected`). (3) Hard caps a trade triggers are carried forward: `Books.step` is `Books.apply` plus the stricter of a team's hard cap and the one its mildest valid plan triggers (combining salaries: second apron; a group over 100% + $250K, the expanded exception: first apron), and `step_keeps_hard_cap` proves a hard cap is never loosened. Denver's five-salary deal hard-caps it at the second apron (`denver_hard_capped_after_combining`); the Brooklyn split hard-caps Brooklyn at the first (`brooklyn_hard_capped_after_split`), as the website says. (4) The website's "What's verified" table on the How it works page lists which rules have Lean proofs and which are checked by the site's tests only (exceptions, picks, cash, roster limits, projections).

Review (Dec 10, later). Existing exceptions, cash, picks and roster limits are now in Lean, matching the website's engine, so the cross-checks no longer switch the website's exceptions and cash off (with them on, 6 of the old 300 trades would have disagreed). See "Exceptions, cash, picks and rosters" below.

Still not modelled in Lean: new exceptions a trade creates, swaps and conditional picks (see below), the website's "uncertain" verdict (payroll ranges), and an independently written CBA specification that the executable rules are proved to refine.

## Exceptions, cash, picks and rosters

- **Existing traded player exceptions** (`Books.tpe`: amount, expiry, the hard cap using it triggers). In a matching plan an incoming player can be labelled with an exception (`groupCount + 1 + j`); the players an exception absorbs must fit in it together, and it has no outgoing players, so it is never combined with salaries or with another exception. It absorbs its amount plus $250K for a team below the first apron after the trade, its amount above it (the website's `tpRoom`). An expired exception, or one whose hard cap the team would end above (a prior-year exception: first apron; one from a sign-and-trade: second apron), can't be used. As on the website, one exception may absorb several players in a trade if they fit together. `Books.step` uses up what the team's mildest plan absorbs; what's left stays available.
- **Cash** (`Extras.cash`, `Books.cashSent`/`cashReceived`): sent and received are each limited to $8,495,000 a season counting earlier trades; no cash out by a team above the second apron after the trade; sending cash hard-caps a team at the second apron (`Books.step`), which records the cash.
- **Draft picks** (`Extras.picks`, `Books.picks`, `Books.frozen`): a team can trade only picks it holds, each once, 2027 to 2033 (2028 on from the 2027 draft), and not a frozen first. A protection (top N, optionally rolling and converting) can be added to a team's own first held free and clear, and every draft it can roll or convert to must be held free and clear, inside the window and not frozen. The Stepien rule follows the website: each protected first a team owes is a chain of drafts it may convey in, every combination of outcomes is checked, and only gaps the trade creates count. **Swaps and conditional picks are not modelled**: they can't be traded, and which teams can count on one as a certain first is the website's reading of its terms, carried as data (`PickSlot.certainFor`, `chainOf`). After a sequence of trades that reading isn't recomputed.
- **Roster limits** are a separate verdict: `rosterNeeds` lists the waivers (over 15 standard contracts in the season, 21 before opening night, only when the trade adds to the count) and signings (below 12 in the season) a trade needs, and `status` is legal, conditional or illegal, as the website's `withStatus`. They never change `legal`.

Besides the committed 300 cross-checks, 2,000 more trades from another seed were compared by evaluation: Lean and the website agree on all of them.

## Certificates and state updates (`CapLab/Certificate.lean`, examples in `CapLab/Prototype.lean`)

The generic machinery reads no data, so a downloaded certificate imports only `CapLab.Certificate`; `legal` is unchanged.

- **Certificates.** (Now checked against the website's engine, pinned copy in `site/`, see above.) A trade can carry its matching plan (the group labels the website reports). `checkPlan` checks a plan in one pass instead of searching, and `checkPlan_sound` proves a checked plan satisfies the specification `Matchable`. `brooklyn_certificate_checks` checks the Brooklyn split's certificate; `brooklyn_pooled_certificate_fails` rejects a wrong one.
- **State updates.** `Books.apply` moves players, cash and picks, updates both payrolls (`apply_payroll`: the new payroll is exactly the figure the rules checked; `apply_respects_hard_cap`), and marks acquired players unable to be aggregated for two months. `legalSeq` checks a sequence of trades, each on the books the earlier ones left. Example: Dallas gets CJ McCollum and Lu Dort for Kyrie Irving; flipping the pair to the Clippers for Darius Garland the next day is illegal (`dallas_cannot_flip_next_day`, both players can't be combined until Feb 8) but legal on Feb 9 (`dallas_can_flip_after_two_months`). `Books.step` also uses up existing exceptions and carries forward the hard caps a trade triggers (`legalSeq` takes cash and picks too). Not yet modelled: exceptions a trade creates.

The natural next step it suggests, and the biggest gap left: modelling how each trade changes the league (rosters, payrolls, hard caps, exceptions used, new trade restrictions), so whole sequences of moves can be checked, not just single trades.

Found another? Open an issue.

## Data

`data/snapshot-2026-12-08.json` is the exact snapshot the website used. A contract counts as a minimum contract when it runs two years or fewer and either its salary is exactly on the 2026-27 minimum scale, or the player signed after opening night (a prorated minimum, from Basketball-Reference's transactions page) at no more than the top minimum salary. Regenerate `Data.lean` (with exceptions, cash and picks), `CrossCheck.lean`, `MatchCheck.lean` and `CertCheck.lean` with:

```sh
node tools/export.mjs <path-to-cap-lab-site> 300
```

Sources: contracts from Basketball-Reference (including which contracts are waived); official cap totals and dead money from Spotrac; trade restrictions, minimum salary scale, hard caps, existing traded player exceptions (as of Dec 4), cash sent and received, and frozen picks from Hoops Rumors; draft picks from SalarySwish.

## What's not modelled

Trades between the end of a team's season and June 30 use this season's salaries; the CBA's offseason accounting (next season's salaries and minimums) isn't modelled. Minimum-contract eligibility is read from salary and years remaining; Basketball-Reference doesn't publish original contract length or bonuses, so a few players may be misclassified. The Lean matching search is brute force: fine for real trades (a few players a side) but exponential, while the website uses a faster partition search that isn't yet proved equivalent. The rules are stated as Lean functions with a proved-correct search over them; they aren't yet stated a second, independent way (for example, an inductive definition of each exception type). Swaps and conditional picks (only their effect on the Stepien rule, read by the website); protections other than top N; trade salary that differs from cap salary (non-guaranteed money, trade kickers); which teams' seasons have ended (until known, every team is assumed to play to the Finals); new traded player exceptions a trade creates, and absorbing players into the non-taxpayer MLE or room exception; sign-and-trades; trade kickers; the ban on reacquiring a traded player; the 12-13 player two-week grace period beyond the verdict; no-trade clauses. The rules are written from the CBA's structure as described by Hoops Rumors, not copied from its text.
