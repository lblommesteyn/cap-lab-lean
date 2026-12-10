# Pinned website engine

`engine.js`, `picks.js`, `data.js`, `planner.js` and `lean-cert.js` from [lblommesteyn/cap-lab](https://github.com/lblommesteyn/cap-lab), branch `feat/certs` at `da497aa` (Dec 10, 2026). `engine.js` adds the planner's custom levels; `planner.js` (the sequential planner) and `lean-cert.js` (the Lean emitter) are new.

`lean-cert.js` is the one piece of code that writes Lean from the website's data: `tools/export.mjs` uses it for `CapLab/Data.lean` and the generated checks, and the website uses the same file for its "Download Lean certificate" buttons, so the two can't drift. `tools/gen-certs.mjs` uses it to build the certificates CI checks.

The export uses the website's existing traded player exceptions, cash history and draft picks as they are (`RULES.tpe`, `RULES.cash`, `PICKS`): Lean models all three, so nothing is switched off.

CI runs `node tools/export.mjs site 300` and fails if `CapLab/Data.lean`, `CapLab/CrossCheck.lean`, `CapLab/MatchCheck.lean`, `CapLab/CertCheck.lean` or `data/` would change. It then builds certificates for random trades and plans with `node tools/gen-certs.mjs site <dir> 24` and checks each with `tools/check-cert.sh`.
