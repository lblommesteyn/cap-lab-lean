// Exports the Cap Lab website's data snapshot into Lean, and generates
// cross-check cases: random trades judged by the website's JavaScript engine,
// written as Lean statements that the Lean rules must reproduce exactly.
//
//   node tools/export.mjs <path-to-cap-lab-site> [cases=300]
//
// CI runs this against the pinned copy of the website's engine in site/ and fails if the
// generated files differ from the committed ones.
import fs from "node:fs";
import path from "node:path";

const site = process.argv[2];
const N = +(process.argv[3] || 300);
const TODAY = "2026-12-08";
globalThis.window = { CAP_TODAY: TODAY };
for (const f of ["data.js", "engine.js", "picks.js"]) (0, eval)(fs.readFileSync(path.join(site, f), "utf8"));
const E = window.ENG, R = window.ROSTERS, RULES = window.RULES, PE = window.PICKS_ENG, PK = window.PICKS;
// Existing traded player exceptions (RULES.tpe), cash (RULES.cash) and draft picks (PICKS) are
// all exported to Lean and used by the cross-checks, exactly as the website judges trades.
if (!RULES.tpe || !RULES.cash || !PK || !PE) throw new Error("exceptions, cash or picks missing from the site data");
const TEAMS = ["ATL","BOS","BKN","CHA","CHI","CLE","DAL","DEN","DET","GSW","HOU","IND","LAC","LAL","MEM","MIA","MIL","MIN","NOP","NYK","OKC","ORL","PHI","PHX","POR","SAC","SAS","TOR","UTA","WAS"];
const ymd = (iso) => +iso.replaceAll("-", "");

// ---------- snapshot ----------
const used = new Set();
const ident = (name, team) => {
  let base = name.normalize("NFD").replace(/[̀-ͯ]/g, "").replace(/[^A-Za-z0-9 ]/g, " ").trim().split(/\s+/)
    .map((w, i) => (i ? w[0].toUpperCase() + w.slice(1) : w[0].toLowerCase() + w.slice(1))).join("");
  if (/^[0-9]/.test(base)) base = "p" + base;
  let id = base; if (used.has(id)) id = base + team; used.add(id); return id;
};
const players = []; let synth = 900000;
for (const t of TEAMS) for (const p of R[t]) {
  const r = RULES.restrict[t + "|" + p.player];
  players.push({ id: p.id || synth++, ident: ident(p.player, t), name: p.player, team: t, salary: Math.round(p.salary),
    tradableOn: r && r.kind === "ban" ? ymd(r.until) : 0, aloneUntil: r && r.kind === "noagg" ? ymd(r.until) : 0,
    min: !!p.min, ms: !!(p.ms || p.min), expiring: !!(p.yrs && p.yrs.length === 1), ui: Math.round(p.ui || 0), ts: E.tradeSalaryIn(p) !== p.salary ? Math.round(E.tradeSalaryIn(p)) : 0, ref: { ...p } });
}
if (new Set(players.map((p) => p.id)).size !== players.length) throw new Error("duplicate player ids");
const books = Object.fromEntries(TEAMS.map((t) => [t, { payroll: Math.round(E.teamSalary(t)), apronPayroll: Math.round(E.apronSalary(t)),
  hardCap: E.hardCapLine(t) ?? null, seasonOver: ymd(E.seasonOver(t)), taxpayerMLE: E.usedTaxpayerMLE(t) }]));
const lineOf = (t) => (t.prior ? E.S.apron1 : t.sign_and_trade ? E.S.apron2 : null);
const tpes = Object.fromEntries(TEAMS.map((t) => [t, (Object.hasOwn(RULES.tpe, t) ? RULES.tpe[t] : []).map((x) => ({ amount: Math.round(x.amount), expires: ymd(x.expires), line: lineOf(x), source: x.from }))]));
const cash = Object.fromEntries(TEAMS.map((t) => [t, E.cashSoFar(t)]));

// ---------- picks ----------
// Swaps and conditional picks aren't modelled in Lean: they can't be traded, and which teams can
// count on one as a certain first (Stepien) is the website's reading of its terms, exported as
// data. This mirrors picks.js firstsModel with no trade: `credits` are the pending slots that give
// `team` a first (one per group of conditional picks), `part` the pending slots a protected first
// `team` owes rolls into.
const pkey = (p) => PE.key(p);
function pendingReading(team) {
  const all = PK.picks, part = new Set(), credits = new Set();
  for (const s of all) if (s.r === 1 && s.kind === "prot" && s.prot && s.orig === team && s.holder !== team) {
    const who = new Set([team, s.holder, ...(s.cands || [])]);
    for (const y of PE.atRisk(s.y, s.prot)) {
      const o = PE.slot({ y, r: 1, orig: team });
      if (o && o.kind === "cond" && !(o.notes || []).length && o.holder === team && (o.cands || []).every((c) => who.has(c))) part.add(pkey(o));
    }
  }
  const byYear = new Map();
  for (const s of all) if (s.r === 1) { if (!byYear.has(s.y)) byYear.set(s.y, []); byYear.get(s.y).push(s); }
  for (const [y, ss] of byYear) {
    const conds = [];
    for (const s of ss) {
      if (part.has(pkey(s))) continue;
      if (s.kind === "swap") { if ((!s.cands || s.cands.includes(s.orig)) && s.orig === team) credits.add(pkey(s)); }
      else if (s.kind === "cond" && s.cands) {
        const sideOf = !(s.notes || []).length && s.holder === s.orig && s.cands.includes(s.orig) &&
          s.cands.every((c) => c === s.orig || (PE.slot({ y, r: 1, orig: c }) || {}).kind === "swap");
        if (sideOf) { if (s.orig === team) credits.add(pkey(s)); } else conds.push(s);
      }
    }
    const seen = new Set();
    for (const s of conds) {
      if (seen.has(s)) continue;
      const grp = [s], cands = new Set(s.cands); seen.add(s);
      for (let grew = true; grew;) {
        grew = false;
        for (const o of conds) if (!seen.has(o) && o.cands.some((c) => cands.has(c))) { seen.add(o); grp.push(o); o.cands.forEach((c) => cands.add(c)); grew = true; }
      }
      if (grp.length === cands.size && !grp.some((g) => (g.notes || []).some((n) => /protect/i.test(n))) && cands.has(team)) credits.add(pkey(grp[0]));
    }
  }
  return { part, credits };
}
const reading = Object.fromEntries(TEAMS.map((t) => [t, pendingReading(t)]));
const protOfSlot = (pr) => {
  const roll = (pr.roll || []).length;
  (pr.roll || []).forEach((r, i) => { if (r.hi !== pr.hi || r.lo !== pr.lo) throw new Error("a roll year with a different protection"); });
  return { top: pr.hi, roll, conv: pr.conv === "free" ? "unprotected" : pr.conv === "2nd" ? "second" : "nothing" };
};
const slots = PK.picks.map((s) => {
  if (s.kind === "prot" && s.r === 1 && s.prot.lo !== 1) throw new Error("a first protected other than top-N");
  if (s.kind === "prot") (s.prot.roll || []).forEach((r, i) => { if (r.y !== s.y + 1 + i) throw new Error("roll years not consecutive"); });
  const pending = s.kind === "swap" || s.kind === "cond";
  return { y: s.y, r: s.r, orig: s.orig, holder: s.holder,
    kind: s.kind === "own" || s.kind === "owned" ? s.kind : s.kind === "prot" ? { prot: protOfSlot(s.prot) } : "pending",
    certainFor: pending ? TEAMS.filter((t) => reading[t].credits.has(pkey(s))) : [],
    chainOf: pending ? TEAMS.find((t) => reading[t].part.has(pkey(s))) || null : null };
});
const frozen = (PK.frozen ? PK.frozen.picks : []).map((f) => ({ team: f.team, y: f.y }));
const leanProt = (q) => `⟨${q.top}, ${q.roll || 0}, .${q.conv === "free" || q.conv === "unprotected" ? "unprotected" : q.conv === "2nd" || q.conv === "second" ? "second" : "nothing"}⟩`;
const leanKind = (k) => (typeof k === "string" ? `.${k}` : `(.prot ${leanProt(k.prot)})`);

fs.mkdirSync("data", { recursive: true });
fs.writeFileSync(`data/snapshot-${TODAY}.json`, JSON.stringify({ season: "2026-27", asOf: TODAY, season_lines: { cap: E.S.cap, tax: E.S.tax, apron1: E.S.apron1, apron2: E.S.apron2, cashLimit: E.S.cashLimit }, books,
  players: players.map(({ ref, ident, ...p }) => p), tpe: tpes, cash, picks: slots, frozen,
  sources: { ...RULES.sources, tpe: RULES.tpeMeta, cash: RULES.cashMeta, picks: { source: PK.source, fetched: PK.fetched }, frozen: PK.frozen && PK.frozen.source } }, null, 1));

const q = (s) => JSON.stringify(s);
let lean = `import CapLab.Rules
/-
  GENERATED by tools/export.mjs from the Cap Lab website snapshot (${TODAY}). Do not edit.
  Payroll = official cap salary (contracts + dead money). Restriction dates from Hoops Rumors,
  hard caps from the Hoops Rumors tracker, contracts from Basketball-Reference.
-/
namespace CapLab.Data
open CapLab

/-- The date every example in this repo is checked on. -/
def today : Nat := ${ymd(TODAY)}

`;
for (const p of players)
  lean += `def ${p.ident} : Player := { id := ${p.id}, name := ${q(p.name)}, team := .${p.team}, salary := ${p.salary}${p.tradableOn ? `, tradableOn := ${p.tradableOn}` : ""}${p.aloneUntil ? `, aloneUntil := ${p.aloneUntil}` : ""}${p.ms ? ", minSalary := true" : ""}${p.min ? ", minContract := true" : ""}${p.expiring ? ", expiring := true" : ""}${p.ui ? `, unlikely := ${p.ui}` : ""}${p.ts ? `, tradeSalary := ${p.ts}` : ""} }\n`;
lean += `\n/-- Every future pick, 2027 to 2033, both rounds (SalarySwish draft pages, via the website). Swaps and
    conditional picks are \`pending\`: not modelled, not tradable; \`certainFor\` and \`chainOf\` carry the
    website's reading of their terms for the Stepien rule. -/\ndef picks : List PickSlot := [\n${slots.map((x) =>
  `  ⟨⟨${x.y}, ${x.r}, .${x.orig}⟩, .${x.holder}, ${leanKind(x.kind)}, [${x.certainFor.map((t) => "." + t).join(", ")}], ${x.chainOf ? `some .${x.chainOf}` : "none"}⟩`).join(",\n")}]\n`;
lean += `\n/-- Every team's roster. -/\ndef roster : Team → List Player\n${TEAMS.map((t) => `  | .${t} => [${players.filter((p) => p.team === t).map((p) => p.ident).join(", ")}]`).join("\n")}

/-- The books: payrolls (Apron Team Salary counts unlikely incentives), hard caps, existing traded
    player exceptions (Hoops Rumors, with the hard cap each triggers), cash sent and received so
    far (Hoops Rumors cash tracker), picks and frozen firsts. -/
def books : Books where
  roster := roster
  payroll
${TEAMS.map((t) => `    | .${t} => ${books[t].payroll}`).join("\n")}
  apronPayroll
${TEAMS.map((t) => `    | .${t} => ${books[t].apronPayroll}`).join("\n")}
  hardCap
${TEAMS.map((t) => `    | .${t} => ${books[t].hardCap ? `some ${books[t].hardCap}` : "none"}`).join("\n")}
  seasonOver
${TEAMS.map((t) => `    | .${t} => ${books[t].seasonOver}`).join("\n")}
  taxpayerMLE
${TEAMS.map((t) => `    | .${t} => ${books[t].taxpayerMLE}`).join("\n")}
  tpe
${TEAMS.map((t) => `    | .${t} => [${tpes[t].map((x) => `{ amount := ${x.amount}, expires := ${x.expires}${x.line ? `, line := some ${x.line}` : ""}, source := ${q(x.source)} }`).join(", ")}]`).join("\n")}
  cashSent
${TEAMS.map((t) => `    | .${t} => ${cash[t].sent}`).join("\n")}
  cashReceived
${TEAMS.map((t) => `    | .${t} => ${cash[t].received}`).join("\n")}
  picks := picks
  frozen := [${frozen.map((f) => `(.${f.team}, ${f.y})`).join(", ")}]

end CapLab.Data
`;
fs.writeFileSync("CapLab/Data.lean", lean);

// ---------- cross-check cases ----------
// mulberry32: a 32-bit PRNG with integer math, identical in every JS engine
let seed = 20261208 >>> 0;
const rnd = () => { seed = (seed + 0x6D2B79F5) >>> 0; let t = seed; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const pick = (a) => a[Math.floor(rnd() * a.length)];
const shuffle = (a) => { a = a.slice(); for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(rnd() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; };   // Fisher-Yates
const byTeam = (t) => players.filter((p) => p.team === t);
// dates across the season: before Dec 15, Dec 15, mid-season, the day before the deadline, after it, after the Finals
const DATES = ["2026-12-08", "2026-12-15", "2027-01-09", "2027-02-10", "2027-02-12", "2027-06-26"];
// a case: player moves, cash moves {src, dest, amount} and pick moves {pick: {y, r, orig}, src, dest, prot?}
const caseTeams = (c) => [...new Set([...c.moves.flatMap((m) => [m.p.team, m.dest]), ...c.cash.flatMap((x) => [x.src, x.dest]), ...c.picks.flatMap((x) => [x.src, x.dest])])];
const sidesOf = (c) => caseTeams(c).map((t) => {
  const s = { abbr: t, outgoing: c.moves.filter((m) => m.p.team === t).map((m) => m.p.ref), incoming: c.moves.filter((m) => m.dest === t).map((m) => m.p.ref) };
  const co = c.cash.filter((x) => x.src === t).reduce((a, x) => a + x.amount, 0), ci = c.cash.filter((x) => x.dest === t).reduce((a, x) => a + x.amount, 0);
  if (co) s.cashOut = co;
  if (ci) s.cashIn = ci;
  const po = c.picks.filter((x) => x.src === t).map((x) => (x.prot ? { ...x.pick, prot: x.prot } : { ...x.pick }));
  const pi = c.picks.filter((x) => x.dest === t).map((x) => ({ ...x.pick }));
  if (po.length) s.picksOut = po;
  if (pi.length) s.picksIn = pi;
  return s;
});
const judge = (c) => {
  window.CAP_TODAY = c.date;
  const r = E.validateTrade(sidesOf(c));
  window.CAP_TODAY = TODAY;
  // the website's withStatus, without "uncertain" (payroll ranges aren't modelled in Lean)
  const needs = r.findings.filter((f) => f.code === "ROSTER_MAX" || (f.code === "ROSTER_MIN" && /right away/.test(f.msg)));
  return { r, status: !r.legal ? "illegal" : needs.length ? "conditional" : "legal" };
};
// a trade near the salary-matching boundary: the incoming player is the one whose salary is
// closest to what the outgoing package allows
const boundaryTrade = () => {
  const a = pick(TEAMS); let b = pick(TEAMS); while (b === a) b = pick(TEAMS);
  const outs = shuffle(byTeam(a)).slice(0, 1 + Math.floor(rnd() * 3));
  const outTot = outs.reduce((x, p) => x + p.salary, 0);
  const lim = E.apronSalary(a) - outTot > E.S.apron1 ? outTot : E.matchingCap(outTot);
  const target = byTeam(b).slice().sort((x, y) => Math.abs(x.salary - lim) - Math.abs(y.salary - lim))[Math.floor(rnd() * 2)];
  return [...outs.map((p) => ({ p, dest: b })), { p: target, dest: a }];
};
const randomTrade = () => {
  const three = rnd() < 0.25;
  const ts = [pick(TEAMS)]; while (ts.length < (three ? 3 : 2)) { const t = pick(TEAMS); if (!ts.includes(t)) ts.push(t); }
  const moves = [];
  for (const t of ts) {
    const k = 1 + Math.floor(rnd() * (rnd() < 0.6 ? 1 : 3));
    for (const p of shuffle(byTeam(t)).slice(0, k)) moves.push({ p, dest: pick(ts.filter((x) => x !== t)) });
  }
  return moves;
};
// an existing traded player exception at work: a team with one takes in a player whose salary is
// near what its exception absorbs, sending nobody back (or a player as well)
const tpeTeams = TEAMS.filter((t) => tpes[t].length);
const tpeTrade = () => {
  const b = pick(tpeTeams), e = pick(tpes[b]);
  let a = pick(TEAMS); while (a === b) a = pick(TEAMS);
  const lim = e.amount + 250000;
  const target = byTeam(a).slice().sort((x, y) => Math.abs(x.salary - lim) - Math.abs(y.salary - lim))[Math.floor(rnd() * 3)];
  const moves = [{ p: target, dest: b }];
  if (rnd() < 0.3) moves.push({ p: pick(byTeam(b)), dest: a });
  return moves;
};
const heldPicks = (t) => PK.picks.filter((s) => s.holder === t && (s.kind === "own" || s.kind === "owned" || s.kind === "prot"));
const ref = (s) => ({ y: s.y, r: s.r, orig: s.orig });
const CASH = [100000, 1000000, 1145000, 1145001, 2500000, 3995000, 3995001, 5000000, 8495000, 8495001];
// add draft picks: mostly picks the team holds, sometimes one it doesn't, one out of the window
// or a frozen first; sometimes a protection on its own first; sometimes two firsts (Stepien)
const addPicks = (c) => {
  const ts = caseTeams(c);
  const src = pick(ts), dest = pick(ts.filter((x) => x !== src));
  const held = heldPicks(src), u = rnd();
  let p;
  if (u < 0.08) p = ref(pick(PK.picks));
  else if (u < 0.12) p = { y: 2034, r: 1 + Math.floor(rnd() * 2), orig: src };
  else if (u < 0.17 && PK.frozen.picks.length) { const f = pick(PK.frozen.picks); p = { y: f.y, r: 1, orig: f.team }; }
  else if (held.length) p = ref(pick(held));
  else return;
  const mv = { pick: p, src, dest };
  const own = PE.slot(p);
  if (p.r === 1 && own && own.kind === "own" && own.holder === src && rnd() < 0.35) {
    const v = rnd();
    mv.prot = v < 0.6 ? { top: 1 + Math.floor(rnd() * 20) } : { top: 1 + Math.floor(rnd() * 14), roll: 1 + Math.floor(rnd() * 2), conv: pick(["2nd", "none", "free"]) };
  }
  c.picks.push(mv);
  if (p.r === 1 && rnd() < 0.3) {    // a second first from the same team, often the next draft
    const nxt = PE.slot({ y: p.y + 1, r: 1, orig: src });
    if (nxt && !c.picks.some((x) => PE.key(x.pick) === PE.key(nxt))) c.picks.push({ pick: ref(nxt), src, dest });
  }
};
const cases = []; let legalCount = 0, condCount = 0; const seen = new Set();
while (cases.length < N) {
  const u = rnd();
  const moves = u < 0.25 ? boundaryTrade() : u < 0.4 ? tpeTrade() : randomTrade();
  const c = { moves, cash: [], picks: [], date: rnd() < 0.6 ? TODAY : pick(DATES) };
  if (rnd() < 0.25) { addPicks(c); if (rnd() < 0.3) addPicks(c); }
  if (rnd() < 0.15) {
    const ts = caseTeams(c), src = rnd() < 0.3 && ts.includes("CLE") ? "CLE" : pick(ts);
    c.cash.push({ src, dest: pick(ts.filter((x) => x !== src)), amount: pick(CASH) });
  }
  // keep a healthy mix of legal and illegal trades
  const { status } = judge(c);
  const legal = status !== "illegal";
  if (!legal && legalCount < cases.length / 2 && rnd() < 0.85) continue;
  const sig = c.date + ":" + moves.map((m) => m.p.id + ">" + m.dest).sort().join(",") + "|" + c.cash.map((x) => x.src + x.dest + x.amount).join(",") +
    "|" + c.picks.map((x) => PE.key(x.pick) + x.src + x.dest + JSON.stringify(x.prot || "")).join(",");
  if (seen.has(sig)) continue;
  seen.add(sig);
  if (legal) legalCount++;
  if (status === "conditional") condCount++;
  cases.push({ ...c, legal, status });
}
const leanMoves = (c) => `[${c.moves.map((m) => `⟨${m.p.ident}, .${m.dest}⟩`).join(", ")}]`;
const leanExtras = (c) => {
  if (!c.cash.length && !c.picks.length) return "";
  const parts = [];
  if (c.cash.length) parts.push(`cash := [${c.cash.map((x) => `⟨.${x.src}, .${x.dest}, ${x.amount}⟩`).join(", ")}]`);
  if (c.picks.length) parts.push(`picks := [${c.picks.map((x) => `⟨⟨${x.pick.y}, ${x.pick.r}, .${x.pick.orig}⟩, .${x.src}, .${x.dest}, ${x.prot ? `some ${leanProt(x.prot)}` : "none"}⟩`).join(", ")}]`);
  return ` { ${parts.join(", ")} }`;
};
const protText = (q) => q ? ` (top ${q.top}${q.roll ? `, rolls ${q.roll}, then ${q.conv || "none"}` : ""})` : "";
const describe = (c) => [...c.moves.map((m) => `${m.p.name} (${m.p.team}) → ${m.dest}`),
  ...c.cash.map((x) => `$${x.amount.toLocaleString("en-US")} cash ${x.src} → ${x.dest}`),
  ...c.picks.map((x) => `${x.pick.y} ${x.pick.orig} ${x.pick.r === 1 ? "1st" : "2nd"}${protText(x.prot)} ${x.src} → ${x.dest}`)].join("; ");
const nExtras = cases.filter((c) => c.cash.length || c.picks.length).length, nCash = cases.filter((c) => c.cash.length).length, nPicks = cases.filter((c) => c.picks.length).length;
const nTpe = cases.filter((c) => c.legal && judge(c).r.perTeam.some((p) => (p.tpeUsed || []).length)).length;
let cc = `import CapLab.Data
/-
  GENERATED by tools/export.mjs. ${N} seeded trades (about 25% built near the salary-matching
  boundary, 15% built around an existing traded player exception, ${nPicks} with draft picks and
  ${nCash} with cash; spread over ${DATES.length} dates), each judged by the Cap Lab website's
  JavaScript engine. Every line states the engine's verdict (legal, conditional on a roster move,
  or illegal) and Lean checks it against \`CapLab.status\` with \`decide +kernel\`: the file only compiles
  if the two implementations agree on all ${N}.
  Legal: ${legalCount - condCount}, conditional: ${condCount}, illegal: ${N - legalCount}. Legal or conditional
  trades that use an existing exception: ${nTpe}.

  Then, for every team, the drafts where the website's Stepien check already finds a gap before
  any trade (\`stepienGaps\` with no picks moving), which tests the pick data and the protected
  pick chains directly.

  This shows the two implementations agree; it does not show either matches the CBA. For
  that, see the hand-built cases in Fixtures.lean.
-/
namespace CapLab.CrossCheck
open CapLab CapLab.Data

`;
cases.forEach((c) => {
  cc += `/-- ${c.date}: ${describe(c)} -/\nexample : status season2026 books ${ymd(c.date)} ${leanMoves(c)}${leanExtras(c)} = .${c.status} := by decide +kernel\n`;
});
cc += `\n/-! Stepien gaps before any trade, Dec 8 (drafts 2027 to 2032 that start a pair of drafts without a sure first). -/\n`;
for (const t of TEAMS) {
  const g = PE.stepienGaps(t);
  cc += `example : (List.range 6).map (fun i => (stepienGaps season2026 books today .${t} [] []).contains (2027 + i)) = [${[0, 1, 2, 3, 4, 5].map((i) => g.includes(2027 + i)).join(", ")}] := by decide\n`;
}
cc += `\nend CapLab.CrossCheck\n`;
fs.writeFileSync("CapLab/CrossCheck.lean", cc);
console.log(`players ${players.length}, cases ${N} (legal ${legalCount - condCount}, conditional ${condCount}, with extras ${nExtras}, cash ${nCash}, picks ${nPicks}, using an exception ${nTpe})`);

// ---------- synthetic matching cases (three-way testing, Lean side) ----------
// Random small matching problems (up to 3 out, 3 in, up to 2 existing exceptions) with exact-dollar
// boundaries, judged by the website's partition search; Lean's own `matchable` must reproduce every verdict.
const M = 200, ALLOW = [(o) => E.matchingCap(o), (o) => o, (o) => o + 250000];
const ri = (n) => Math.floor(rnd() * n), sumv = (a) => a.reduce((x, y) => x + y, 0);
let mc = `import CapLab.Rules
/-
  GENERATED by tools/export.mjs. ${M} random salary-matching problems (up to three players each
  way and up to two existing traded player exceptions; incoming salaries often exactly at, or $1
  over, an allowance), each judged by the website's partition search. Lean's \`matchable\` (proved
  equal to the \`Matchable\` spec) must reach the same verdict on every one.
-/
namespace CapLab.MatchCheck
open CapLab

/-- Allowance 0: expanded (2026-27 buffer); 1: 100%; 2: 100% + $250K. -/
def rules (k : Nat) (aggBan noagg minRule : Bool) (tpes : List Nat := []) : MatchRules :=
  { allow := fun o => if k = 0 then tiered o 9096000 else if k = 1 then o else o + 250000, aggBan, noagg, minRule, tpes }

`;
let mYes = 0;
for (let c = 0; c < M; c++) {
  const n = ri(4), m = ri(4), k = ri(3);
  const outs = Array.from({ length: n }, () => ({ salary: [1357763, 2000000, 5e6, 10e6, 18e6][ri(5)] + ri(3) * 1000000, noagg: rnd() < 0.2, ms: rnd() < 0.3 }));
  const tp = rnd() < 0.4 ? Array.from({ length: 1 + ri(2) }, () => [1000000, 2500000, 6000000, 9250000][ri(4)] + ri(2) * 250000) : [];
  const r = { allow: ALLOW[k], aggBan: rnd() < 0.3, noagg: rnd() < 0.5, minRule: rnd() < 0.5 };
  const ins = Array.from({ length: m }, () => {
    let s = [1357763, 3e6, 9e6, 15e6][ri(4)];
    if (n && rnd() < 0.6) s = r.allow(sumv(outs.slice(0, 1 + ri(n)).map((o) => o.salary))) + (rnd() < 0.5 ? 0 : 1) - ri(2) * ri(3000000);
    else if (tp.length && rnd() < 0.6) s = pick(tp) + (rnd() < 0.5 ? 0 : 1);
    return { salary: Math.max(1, s), min: rnd() < 0.2 };
  });
  const v = !!E.findMatching(outs, ins, { ...r, tpes: tp.map((room) => ({ room })) });
  if (v) mYes++;
  mc += `example : matchable (rules ${k} ${r.aggBan} ${r.noagg} ${r.minRule}${tp.length ? ` [${tp.join(", ")}]` : ""}) [${outs.map((o) => `⟨"", ${o.salary}, 0, ${o.noagg}, ${o.ms}⟩`).join(", ")}] [${ins.map((x) => `⟨${x.salary}, ${x.min}⟩`).join(", ")}] = ${v} := by decide\n`;
}
mc += `\nend CapLab.MatchCheck\n`;
fs.writeFileSync("CapLab/MatchCheck.lean", mc);
console.log(`matching cases ${M} (matchable ${mYes})`);

// ---------- certificates (CertCheck.lean) ----------
// For every cross-check trade the engine finds legal (or conditional), the engine's own matching
// plan (validateTrade(...).perTeam[i].groups) becomes a Lean certificate: a group label for each
// player in Lean's order (sends/gets keep the trade's order), unused outgoing players and
// minimum-exception incoming players labelled groupCount, and players absorbed into existing
// exception j (j-th usable one, in the books' order) labelled groupCount + 1 + j. Lean proves
// each trade legal with `legal_of_cert`: one pass over each plan plus the non-matching checks, no
// search. A team that absorbs into cap room gets the empty plan (everyone at groupCount); it isn't read.
const engineCert = (c) => {
  const { r: v } = judge(c);
  if (!v.legal) throw new Error("certificate for an illegal trade");
  window.CAP_TODAY = c.date;
  const sides = sidesOf(c);
  const out = sides.map((sd) => {
    const t = sd.abbr;
    const pt = v.perTeam.find((x) => x.abbr === t), outN = sd.outgoing.map((p) => p.player), inN = sd.incoming.map((p) => p.player);
    const G = Math.min(outN.length, inN.length), og = outN.map(() => G), ig = inN.map(() => G);
    // the exceptions Lean's side can use: not expired today, and not one whose hard cap the team ends above
    const usable = E.tpesFor(t).filter((x) => !x.line || pt.afterApron <= E.lineVal(x.line));
    // names map back to positions; a repeated name takes the next unlabelled position
    const put = (lab, names, name, g, lim) => { const i = names.findIndex((x, j) => x === name && lab[j] === G); if (i < 0 || g > lim) throw new Error(`bad group for ${name}`); lab[i] = g; };
    let gi = 0;
    for (const grp of pt.groups || []) {
      if (grp.tpe !== undefined) {
        const j = usable.findIndex((x) => x.from === grp.tpe);
        if (j < 0) throw new Error(`exception ${grp.tpe} not usable in Lean's order`);
        grp.in.forEach((n) => put(ig, inN, n, G + 1 + j, G + usable.length));
      } else {
        grp.out.forEach((n) => put(og, outN, n, gi, G - 1)); grp.in.forEach((n) => put(ig, inN, n, gi, G - 1));
        gi++;
      }
    }
    return { team: t, og, ig, absorbs: !pt.groups && inN.length > 0, tpe: (pt.tpeUsed || []).length > 0 };
  });
  window.CAP_TODAY = TODAY;
  return out;
};
const certCases = cases.filter((c) => c.legal);
let nAbsorb = 0, nTpeCert = 0;
let ce = `import CapLab.Data
import CapLab.Prototype
/-
  GENERATED by tools/export.mjs. Certificates for the ${certCases.length} cross-check trades
  (CrossCheck.lean) the website's engine finds legal or conditional. Each certificate is the
  engine's own matching plan: a group label for every player, as \`validateTrade\` reports in
  \`perTeam.groups\`, including players absorbed into an existing traded player exception. Lean
  proves each trade legal with \`legal_of_cert\`: the kernel checks every plan in one pass
  (\`checkTradeCert\`) and the non-matching rules (\`otherProblems\`, cash and picks included),
  without running the matching search. A team that absorbs into cap room carries an empty plan.
-/
namespace CapLab.CertCheck
open CapLab CapLab.Data

`;
certCases.forEach((c, i) => {
  const plans = engineCert(c);
  if (plans.some((p) => p.absorbs)) nAbsorb++;
  if (plans.some((p) => p.tpe)) nTpeCert++;
  const notes = [plans.some((p) => p.absorbs) ? `room: ${plans.filter((p) => p.absorbs).map((p) => p.team).join(", ")}` : "",
    plans.some((p) => p.tpe) ? `exception: ${plans.filter((p) => p.tpe).map((p) => p.team).join(", ")}` : ""].filter(Boolean).join("; ");
  ce += `/-- ${c.date}: ${describe(c)}${notes ? ` (${notes})` : ""} -/\n`;
  ce += `theorem cert${i} : legal season2026 books ${ymd(c.date)} ${leanMoves(c)}${leanExtras(c)} = true :=\n  legal_of_cert (cert := fun\n${plans.map((p) => `    | .${p.team} => ⟨[${p.og.join(", ")}], [${p.ig.join(", ")}]⟩`).join("\n")}\n    | _ => ⟨[], []⟩) (by decide +kernel) (by decide +kernel)\n`;
});
ce += `\nend CapLab.CertCheck\n`;
fs.writeFileSync("CapLab/CertCheck.lean", ce);
console.log(`certificates ${certCases.length} (with cap room ${nAbsorb}, with an existing exception ${nTpeCert})`);
