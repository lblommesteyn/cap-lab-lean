# Pinned website engine

`engine.js` and `data.js` from [lblommesteyn/cap-lab](https://github.com/lblommesteyn/cap-lab) at the local `integration` branch, commit `cfa21f5` (Dec 9, 2026: payroll rebuilt from contracts, wins model, more trade rules, picks, future books, return filters, then the final-review fixes; not pushed yet).

The export turns off existing traded player exceptions and cash (`RULES.tpe`, `RULES.cash`) before judging trades: Lean doesn't formalise them. With them on, 6 of the 300 cross-check trades would be legal that Lean calls illegal.

CI runs `node tools/export.mjs site 300` and fails if `CapLab/Data.lean`, `CapLab/CrossCheck.lean` or `data/` would change.
