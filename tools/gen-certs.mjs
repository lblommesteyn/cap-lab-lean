// Writes downloadable-style Lean certificates, exactly as the website builds them (the pinned
// site/lean-cert.js), for a batch of random real trades and a few planner plans, so CI can check
// each one with tools/check-cert.sh.
//
//   node tools/gen-certs.mjs <path-to-cap-lab-site> <out-dir> [trades=24] [seed=20261210]
//
// Writes <out-dir>/*.lean and <out-dir>/manifest.json ([{ file, kind, status }]): status is the
// website's verdict at its point estimates, which each file states and Lean must prove.
import fs from "node:fs";
import path from "node:path";

const [site, outDir] = process.argv.slice(2, 4);
const N = +(process.argv[4] || 24);
let seed = +(process.argv[5] || 20261210) >>> 0;
if (!site || !outDir) { console.error("usage: node tools/gen-certs.mjs <site> <out-dir> [trades] [seed]"); process.exit(2); }
const TODAY = "2026-12-10";
globalThis.window = { CAP_TODAY: TODAY, APP_V: "pinned site/ (CI)" };
for (const f of ["data.js", "engine.js", "picks.js", "planner.js", "lean-cert.js"]) (0, eval)(fs.readFileSync(path.join(site, f), "utf8"));
const LC = window.LEAN_CERT, PLAN = window.PLAN, PK = window.PICKS;
fs.mkdirSync(outDir, { recursive: true });

// mulberry32, as in export.mjs
const rnd = () => { seed = (seed + 0x6D2B79F5) >>> 0; let t = seed; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const pick = (a) => a[Math.floor(rnd() * a.length)];
const shuffle = (a) => { a = a.slice(); for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(rnd() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; };
const all = LC.players(LC.TEAMS);
const byTeam = (t) => all.filter((p) => p.team === t);
const DATES = [TODAY, TODAY, "2026-12-15", "2027-01-20", "2027-02-11", "2027-02-20"];

// a random trade in the Trade Machine's shape: two or three teams, a few players each, sometimes
// cash or a pick; or one built near the matching boundary
function randomTrade() {
  const three = rnd() < 0.2;
  const ts = [pick(LC.TEAMS)]; while (ts.length < (three ? 3 : 2)) { const t = pick(LC.TEAMS); if (!ts.includes(t)) ts.push(t); }
  const moves = [];
  if (!three && rnd() < 0.4) {
    const [a, b] = ts, outs = shuffle(byTeam(a)).slice(0, 1 + Math.floor(rnd() * 2));
    const outTot = outs.reduce((x, p) => x + p.salary, 0), lim = window.ENG.matchingCap(outTot);
    const target = byTeam(b).slice().sort((x, y) => Math.abs(x.salary - lim) - Math.abs(y.salary - lim))[Math.floor(rnd() * 2)];
    outs.forEach((p) => moves.push({ p, dest: b })); moves.push({ p: target, dest: a });
  } else for (const t of ts) for (const p of shuffle(byTeam(t)).slice(0, 1 + Math.floor(rnd() * 2))) moves.push({ p, dest: pick(ts.filter((x) => x !== t)) });
  const c = { date: pick(DATES), moves, cash: [], picks: [] };
  if (rnd() < 0.15) { const src = pick(ts); c.cash.push({ src, dest: pick(ts.filter((x) => x !== src)), amount: pick([1000000, 2500000, 8495001]) }); }
  if (rnd() < 0.2) {
    const src = pick(ts), held = PK.picks.filter((s) => s.holder === src && (s.kind === "own" || s.kind === "owned"));
    if (held.length) { const s = pick(held); c.picks.push({ pick: { y: s.y, r: s.r, orig: s.orig }, src, dest: pick(ts.filter((x) => x !== src)) }); }
  }
  return c;
}

const manifest = [];
const counts = { legal: 0, conditional: 0, illegal: 0 };
let i = 0, tries = 0;
while (i < N && tries++ < N * 20) {
  const c = randomTrade();
  const st = LC.judge(c).status;
  // keep about half legal or conditional
  if (st === "illegal" && counts.illegal > (counts.legal + counts.conditional) && rnd() < 0.8) continue;
  const cert = LC.tradeCert(c);
  const file = `trade-${String(++i).padStart(2, "0")}-${cert.status}.lean`;
  fs.writeFileSync(path.join(outDir, file), cert.text);
  manifest.push({ file, kind: "trade", status: cert.status, shown: cert.shown, lines: cert.lines, trade: LC.describe(c), date: c.date });
  counts[cert.status]++;
}

// plans: the planner's own search, from the league on Dec 10
const goals = [
  { kind: "under", team: "DEN", line: "apron2", stay: true, targets: ["BOS|Derrick White"] },   // a room-making trade, then the target
  { kind: "two", team: "DEN", targets: ["ATL|CJ McCollum", "WAS|Justin Champagnie"] },
  { kind: "two", team: "DET", targets: ["SAC|Keegan Murray", "UTA|Jusuf Nurkić"] },
];
let plans = 0;
for (const g of goals) {
  const real = g.targets.every((k) => { const [t, n] = [k.slice(0, 3), k.slice(4)]; return (window.ROSTERS[t] || []).some((p) => p.player === n); });
  if (!real) { console.log(`skip plan for ${g.team}: a target isn't on that roster`); continue; }
  const res = await PLAN.search(g, { maxMoves: 2 });
  const p = res.plans.find((x) => x.steps.length >= 2) || res.plans[0];
  if (!p) { console.log(`no plan for ${g.team}`); continue; }
  const cert = LC.planCert(p, res.start);
  const file = `plan-${plans + 1}-${g.team}-${p.steps.length}-steps.lean`;
  fs.writeFileSync(path.join(outDir, file), cert.text);
  manifest.push({ file, kind: "plan", status: cert.status, lines: cert.lines, steps: p.steps.length });
  plans++;
}
fs.writeFileSync(path.join(outDir, "manifest.json"), JSON.stringify(manifest, null, 1));
console.log(`certificates: ${i} trades (legal ${counts.legal}, conditional ${counts.conditional}, illegal ${counts.illegal}), ${plans} plans, in ${outDir}`);
if (plans < 2) { console.error("fewer than two plans found"); process.exit(1); }
if (N >= 10 && (!counts.illegal || !(counts.legal + counts.conditional))) { console.error("the batch needs both legal and illegal trades"); process.exit(1); }
