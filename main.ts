// Two-phase Rubik's cube solver searched from six views (three axes, each with the inverse cube).
// All work is bounded by a node count, never by the clock, so two runs give the same answer.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const BUDGET = 3e6;

// A cube is [perm, ori] over 20 pieces: 0-7 corners, 8-19 edges (the last four are the middle slice).
const dec = (s) => [...s].map((c) => parseInt(c, 36));
const mk = (p, o) => [dec(p), dec(o)];
const mul = (a, b) => {
  const p = [], o = [];
  for (let i = 0; i < 20; i++) {
    p[i] = a[0][b[0][i]];
    o[i] = (a[1][b[0][i]] + b[1][i]) % (i < 8 ? 3 : 2);
  }
  return [p, o];
};
const inv = (a) => {
  const p = [], o = [];
  for (let i = 0; i < 20; i++) {
    const n = i < 8 ? 3 : 2;
    p[a[0][i]] = i;
    o[a[0][i]] = (n - a[1][i]) % n;
  }
  return [p, o];
};
const ID = mk('0123456789abcdefghij', '00000000000000000000');
const BASE = [
  mk('30124567b89acdefghij', '00000000000000000000'),
  mk('41207563g9abjdefchi8', '20011002000000000000'),
  mk('152304678habcgef9dij', '12002100010001001100'),
  mk('0123567489abdefcghij', '00000000000000000000'),
  mk('0263415789ibcdhfgaej', '01200210000000000000'),
  mk('0137452689ajcdeighbf', '00120021000100010011'),
];
// The 18 moves: face * 3 + (turns - 1).
const M = [];
for (const b of BASE) {
  let c = ID;
  for (let k = 0; k < 3; k++) M.push((c = mul(c, b)));
}
// The whole-cube turn about the URF-DBL corner axis, and where it sends each face.
const S = mk('045137629gdhbjfi8cea','01011010010101010000');
const SI = inv(S);
const FMAP = BASE.map((b) => {
  const t = JSON.stringify(mul(mul(S, b), SI));
  return BASE.findIndex((x) => JSON.stringify(x) === t);
});

// Coordinates.
const twistOf = (c) => { let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + c[1][i]; return t; };
const flipOf = (c) => { let t = 0; for (let i = 18; i >= 8; i--) t = t * 2 + c[1][i]; return t; };
const CI = new Int16Array(4096), CM = [];
for (let m = 0; m < 4096; m++) {
  let n = 0;
  for (let x = m; x; x &= x - 1) n++;
  if (n === 4) { CI[m] = CM.length; CM.push(m); }
}
const sliceOf = (c) => { let m = 0; for (let i = 0; i < 12; i++) if (c[0][i + 8] > 15) m |= 1 << i; return CI[m]; };
const rank = (p, from, n) => {
  let r = 0;
  for (let i = 0; i < n; i++) {
    let k = 0;
    for (let j = i + 1; j < n; j++) if (p[from + j] < p[from + i]) k++;
    r = r * (n - i) + k;
  }
  return r;
};
const unrank = (r, n) => {
  const d = [], a = [], p = [];
  for (let i = n - 1; i >= 0; i--) { d[i] = r % (n - i); r = (r / (n - i)) | 0; }
  for (let i = 0; i < n; i++) a.push(i);
  for (let i = 0; i < n; i++) p.push(a.splice(d[i], 1)[0]);
  return p;
};
// Build a cube from one coordinate (the others solved).
const fromTwist = (t) => {
  const c = [ID[0], ID[1].slice()];
  let s = 0;
  for (let i = 0; i < 7; i++) { c[1][i] = t % 3; s += t % 3; t = (t / 3) | 0; }
  c[1][7] = (15 - s) % 3;
  return c;
};
const fromFlip = (t) => {
  const c = [ID[0], ID[1].slice()];
  let s = 0;
  for (let i = 8; i < 19; i++) { c[1][i] = t & 1; s += t & 1; t >>= 1; }
  c[1][19] = s & 1;
  return c;
};
const fromSlice = (t) => {
  const c = [ID[0].slice(), ID[1]];
  let a = 8, b = 16;
  for (let i = 0; i < 12; i++) c[0][i + 8] = (CM[t] >> i) & 1 ? b++ : a++;
  return c;
};
const fromPerm = (from, n) => (t) => {
  const c = [ID[0].slice(), ID[1]];
  unrank(t, n).forEach((x, i) => (c[0][from + i] = from + x));
  return c;
};
const table = (n, make, read) => {
  const t = new Uint16Array(n * 18);
  for (let i = 0; i < n; i++) {
    const c = make(i);
    for (let m = 0; m < 18; m++) t[i * 18 + m] = read(mul(c, M[m]));
  }
  return t;
};
const TW = table(2187, fromTwist, twistOf);
const FL = table(2048, fromFlip, flipOf);
const SL = table(495, fromSlice, sliceOf);
const CP = table(40320, fromPerm(0, 8), (c) => rank(c[0], 0, 8));
const EP = table(40320, fromPerm(8, 8), (c) => rank(c[0], 8, 8));
const SP = table(24, fromPerm(16, 4), (c) => rank(c[0], 16, 4));
const SOLVED_SLICE = CI[0xf00];
const ALL = [...Array(18).keys()];
const G1 = ALL.filter((m) => m % 9 < 3 || m % 3 === 1);
const isG1 = ALL.map((m) => G1.includes(m));

// Distance table over a pair of coordinates (a, b), b the smaller one.
const prune = (TA, na, TB, nb, start, moves) => {
  const t = new Int8Array(na * nb).fill(-1);
  t[start] = 0;
  for (let d = 0, more = 1; more; d++) {
    more = 0;
    for (let i = 0; i < t.length; i++) {
      if (t[i] !== d) continue;
      const a = (i / nb) | 0, b = i % nb;
      for (const m of moves) {
        const j = TA[a * 18 + m] * nb + TB[b * 18 + m];
        if (t[j] < 0) { t[j] = d + 1; more = 1; }
      }
    }
  }
  return t;
};
const PT = prune(TW, 2187, SL, 495, SOLVED_SLICE, ALL);
const PF = prune(FL, 2048, SL, 495, SOLVED_SLICE, ALL);
const PC = prune(CP, 40320, SP, 24, 0, G1);
const PE = prune(EP, 40320, SP, 24, 0, G1);

// Reading the facelet string.
const CF = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const NAME = CF.map((f) => f.map((x) => 'URFDLB'[(x / 9) | 0]).join(''));
const parse = (s) => {
  const p = [], o = [];
  for (let i = 0; i < 20; i++) {
    const n = CF[i].length;
    for (let r = 0; r < n; r++) {
      const j = NAME.indexOf(CF[i].map((_, k) => s[CF[i][(r + k) % n]]).join(''));
      if (j >= 0) { p[i] = j; o[i] = r; }
    }
  }
  return [p, o];
};

function solve(text) {
  const cube = parse(text);
  // Six views: the cube and its inverse, each turned 0, 1 or 2 times about the corner axis.
  const views = [];
  for (let q = 0; q < 2; q++) {
    let c = q ? inv(cube) : cube, f = [0, 1, 2, 3, 4, 5];
    for (let r = 0; r < 3; r++) {
      views.push({ c, f, q });
      c = mul(mul(SI, c), S);
      f = f.map((x) => FMAP[x]);
    }
  }
  let best = null, bestLen = 99, nodes = 0, view, d1;
  const path = [];

  const phase2 = (cp, ep, sp, togo, last, d) => {
    if (!togo) return !cp && !ep && !sp;
    nodes++;
    for (const m of G1) {
      const f = (m / 3) | 0;
      if (f === last || f + 3 === last) continue;
      const a = CP[cp * 18 + m], b = EP[ep * 18 + m], c = SP[sp * 18 + m];
      if (PC[a * 24 + c] >= togo || PE[b * 24 + c] >= togo) continue;
      path[d] = m;
      if (phase2(a, b, c, togo - 1, f, d + 1)) return true;
    }
    return false;
  };
  const toPhase2 = (last) => {
    let p = view.c[0];
    for (let i = 0; i < d1; i++) { const q = M[path[i]][0], n = []; for (let k = 0; k < 20; k++) n[k] = p[q[k]]; p = n; }
    const cp = rank(p, 0, 8), ep = rank(p, 8, 8), sp = rank(p, 16, 4);
    const h = Math.max(PC[cp * 24 + sp], PE[ep * 24 + sp]);
    const cap = best ? Math.min(bestLen - 1 - d1, 10) : 18;
    for (let d2 = h; d2 <= cap; d2++) {
      if (phase2(cp, ep, sp, d2, last, d1)) {
        bestLen = d1 + d2;
        let seq = path.slice(0, bestLen).map((m) => [view.f[(m / 3) | 0], m % 3]);
        if (view.q) seq = seq.reverse().map(([f, k]) => [f, 2 - k]);
        best = seq.map(([f, k]) => 'URFDLB'[f] + ['', '2', "'"][k]).join(' ');
        return;
      }
    }
  };
  const phase1 = (tw, fl, sl, togo, last) => {
    if (!togo) return toPhase2(last);
    if (++nodes > BUDGET) return;
    const d = d1 - togo;
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0;
      if (f === last || f + 3 === last || (togo === 1 && isG1[m])) continue;
      const a = TW[tw * 18 + m], b = FL[fl * 18 + m], c = SL[sl * 18 + m];
      if (PT[a * 495 + c] >= togo || PF[b * 495 + c] >= togo) continue;
      path[d] = m;
      phase1(a, b, c, togo - 1, f);
      if (d1 >= bestLen) return;
    }
  };
  for (d1 = 0; d1 < bestLen && nodes <= BUDGET; d1++) {
    for (view of views) {
      const tw = twistOf(view.c), fl = flipOf(view.c), sl = sliceOf(view.c);
      if (d1 < bestLen && PT[tw * 495 + sl] <= d1 && PF[fl * 495 + sl] <= d1) phase1(tw, fl, sl, d1, -1);
    }
  }
  return best;
}

for (const id of readdirSync(I).sort()) {
  const text = readFileSync(`${I}/${id}/cube.txt`, 'utf8').trim();
  mkdirSync(`${O}/${id}`, { recursive: true });
  writeFileSync(`${O}/${id}/solution.txt`, solve(text) + '\n');
}
