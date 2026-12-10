# Pinned website engine

`engine.js`, `picks.js` and `data.js` from [lblommesteyn/cap-lab](https://github.com/lblommesteyn/cap-lab) at `main`, commit `8ae2f46` (Dec 10, 2026). `engine.js` and `data.js` are unchanged from the earlier pin; `picks.js` (draft pick rules) is new.

The export uses the website's existing traded player exceptions, cash history and draft picks as they are (`RULES.tpe`, `RULES.cash`, `PICKS`): Lean now models all three, so nothing is switched off.

CI runs `node tools/export.mjs site 300` and fails if `CapLab/Data.lean`, `CapLab/CrossCheck.lean`, `CapLab/MatchCheck.lean`, `CapLab/CertCheck.lean` or `data/` would change.
