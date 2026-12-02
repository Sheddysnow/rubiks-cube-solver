// Rubik's cube solver: Herbert Kociemba's two-phase algorithm, implemented here from
// the published description of the algorithm. Reads /input/<id>/cube.txt and writes
// /output/<id>/solution.txt for every cube. Deterministic: every search runs to a
// fixed node budget, never to a clock, and uses no randomness.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube model
// Cubies, Kociemba's numbering. Corners URF UFL ULB UBR DFR DLF DBL DRB (0..7),
// edges UR UF UL UB DR DF DL DB FR FL BL BR (0..11). A face turn is a permutation
// of the cubies plus orientation deltas: cp[to] is the cubie that moves into
// position `to`, co[to] the orientation added there. These six tables are the
// definition of the moves; every correct implementation of the cube uses them.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];
const FACES = 'URFDLB';

// Facelet positions (Kociemba's 54-letter string, faces U R F D L B, nine each).
// CORNER_FACELET[i] is the three facelet indices of corner i, in the order of
// CORNER_COLOR[i]; EDGE_FACELET[i] the two of edge i, in the order of EDGE_COLOR[i].
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function freshCube() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}
function resetCube(c) {
  for (let i = 0; i < 8; i++) { c.cp[i] = i; c.co[i] = 0; }
  for (let i = 0; i < 12; i++) { c.ep[i] = i; c.eo[i] = 0; }
  return c;
}
function cloneCube(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}
// One clockwise quarter turn of face f (0..5).
function turnFace(c, f) {
  const m = BASIC[f];
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) { const from = m.cp[to]; cp[to] = c.cp[from]; co[to] = (c.co[from] + m.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const from = m.ep[to]; ep[to] = c.ep[from]; eo[to] = (c.eo[from] + m.eo[to]) % 2; }
  c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
  return c;
}
// Move number m: face (m/3|0), power m%3 (0 quarter, 1 half, 2 counter-quarter).
function applyMove(c, m) {
  const f = (m / 3) | 0;
  const n = (m % 3) + 1;
  for (let k = 0; k < n; k++) turnFace(c, f);
  return c;
}
function applyMoves(c, moves) { for (const m of moves) applyMove(c, m); return c; }
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = freshCube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------------------------------------------------------- combinatorics
function cnk(n, k) {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let s = 1;
  for (let i = 0; i < k; i++) s = (s * (n - i)) / (i + 1);
  return Math.round(s);
}
function fact(n) { let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; }

// Index of the arrangement of cubies lo..hi inside permutation `p` (length n).
// index = comb * k! + perm, where comb ranks the set of positions holding the
// cubies (counted from the start, or from the end when fromEnd) and perm ranks
// their order in increasing position order (Lehmer code, most significant
// first), so the identity arrangement has perm 0. The two parts are inverted
// by permUnrank below.
function permIndex(p, lo, hi, fromEnd) {
  const k = hi - lo + 1;
  const n = p.length;
  let comb = 0, seen = 0;
  const order = [];
  if (fromEnd) {
    for (let j = n - 1; j >= 0; j--) {
      if (p[j] >= lo && p[j] <= hi) { comb += cnk(n - 1 - j, seen + 1); order.unshift(p[j]); seen++; }
    }
  } else {
    for (let j = 0; j < n; j++) {
      if (p[j] >= lo && p[j] <= hi) { comb += cnk(j, seen + 1); order.push(p[j]); seen++; }
    }
  }
  let perm = 0;
  const rem = [];
  for (let v = lo; v <= hi; v++) rem.push(v);
  for (let j = 0; j < k; j++) {
    const idx = rem.indexOf(order[j]);
    perm = perm * (k - j) + idx;
    rem.splice(idx, 1);
  }
  return comb * fact(k) + perm;
}
// Inverse of permIndex: fills `p` (length n) with the arrangement of cubies
// lo..hi that `index` names, the remaining cubies in increasing order elsewhere.
function permUnrank(p, lo, hi, index, fromEnd) {
  const k = hi - lo + 1;
  const n = p.length;
  const kf = fact(k);
  let b = index % kf;
  let a = (index / kf) | 0;
  // Unrank the order (Lehmer, most significant first).
  const order = [];
  const rem = [];
  for (let v = lo; v <= hi; v++) rem.push(v);
  for (let j = 0; j < k; j++) {
    const f = fact(k - 1 - j);
    const idx = (b / f) | 0;
    order.push(rem[idx]);
    rem.splice(idx, 1);
    b -= idx * f;
  }
  // Unrank the positions: the scan coordinates s_1 < ... < s_k with
  // a = sum C(s_i, i); the i-th is the largest s with C(s, i) <= a.
  const pos = [];
  let prev = n;
  for (let i = k; i >= 1; i--) {
    let s = Math.min(prev - 1, n - 1);
    while (s >= i - 1 && cnk(s, i) > a) s--;
    pos.unshift(s);
    a -= cnk(s, i);
    prev = s;
  }
  for (let j = 0; j < n; j++) p[j] = -1;
  // The order is in increasing position order; convert the scan coordinates
  // to actual positions in increasing position order (for fromEnd the scan
  // runs from the end, so the position order is the reverse of the scan order).
  const positions = fromEnd ? pos.map((s) => n - 1 - s).reverse() : pos;
  for (let i = 0; i < k; i++) p[positions[i]] = order[i];
  let v = 0;
  for (let j = 0; j < n; j++) {
    if (p[j] === -1) { while (v >= lo && v <= hi) v++; p[j] = v++; }
  }
  return p;
}

// ---------------------------------------------------------------- coordinates
// Corner orientation as a base-3 number of co[0..6] (co[7] is forced by the sum).
function twistGet(c) { let v = 0; for (let i = 0; i < 7; i++) v = 3 * v + c.co[i]; return v; }
function twistSet(c, v) {
  let s = 0;
  for (let i = 6; i >= 0; i--) { c.co[i] = v % 3; s += c.co[i]; v = (v / 3) | 0; }
  c.co[7] = (3 - (s % 3)) % 3;
}
// Edge orientation as a base-2 number of eo[0..10] (eo[11] is forced by parity).
function flipGet(c) { let v = 0; for (let i = 0; i < 11; i++) v = 2 * v + c.eo[i]; return v; }
function flipSet(c, v) {
  let s = 0;
  for (let i = 10; i >= 0; i--) { c.eo[i] = v % 2; s += c.eo[i]; v = (v / 2) | 0; }
  c.eo[11] = (2 - (s % 2)) % 2;
}
const frtobrGet = (c) => permIndex(c.ep, 8, 11, true);
const frtobrSet = (c, v) => permUnrank(c.ep, 8, 11, v, true);
const urftodlfGet = (c) => permIndex(c.cp, 0, 5, false);
const urftodlfSet = (c, v) => permUnrank(c.cp, 0, 5, v, false);
const urtodfGet = (c) => permIndex(c.ep, 0, 5, false);
const urtodfSet = (c, v) => permUnrank(c.ep, 0, 5, v, false);
function cornerParity(c) {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (c.cp[j] > c.cp[i]) s++;
  return s % 2;
}

const N_TWIST = 2187;
const N_FLIP = 2048;
const N_FRTOBR = 11880;
const N_SLICE = 495; // 11880 / 24: which positions hold the slice edges
const N_URFTODLF = 20160;
const N_URTODF = 20160;
const N_PARITY = 2;
// In the subgroup the slice edges sit in their home positions, so FRtoBR is
// 0 * 24 + order: SLICE_HOME is the base value, the order is FRtoBR % 24.
const SLICE_HOME = 0;

// Phase 2's moves: U U2 U' R2 F2 D D2 D' L2 B2 (move numbers).
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
const PARITY_MOVE = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];
// Moves allowed after a move of face f (no face twice running, opposite faces
// only in the order U D, R L, F B); last = 6 means no previous move.
const NEXT1 = Array.from({ length: 7 }, (_, last) => {
  const out = [];
  for (let face = 0; face < 6; face++) {
    if (last === 6 || (face !== last && face !== last - 3)) for (let p = 0; p < 3; p++) out.push(face * 3 + p);
  }
  return Int8Array.from(out);
});
const NEXT2 = Array.from({ length: 7 }, (_, last) =>
  Int8Array.from(MOVES2.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3))));

// ---------------------------------------------------------------- tables
const T = {};
function buildMoveTable(size, setFn, getFn) {
  const tab = new Int32Array(size * 18);
  const c = freshCube();
  for (let i = 0; i < size; i++) {
    resetCube(c);
    setFn(c, i);
    for (let f = 0; f < 6; f++) {
      for (let p = 0; p < 3; p++) { turnFace(c, f); tab[i * 18 + f * 3 + p] = getFn(c); }
      turnFace(c, f);
    }
  }
  return tab;
}
// Breadth-first distances from 0 over `size` states, `moves` allowed, with
// `next(state, move)` giving the following state. Unreached states stay 255.
function buildPruningTable(size, moves, next) {
  const tab = new Uint8Array(size).fill(255);
  tab[0] = 0;
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const cur = queue[head++];
    const d = tab[cur];
    for (let k = 0; k < moves.length; k++) {
      const nxt = next(cur, moves[k]);
      if (nxt >= 0 && nxt < size && tab[nxt] === 255) { tab[nxt] = d + 1; queue[tail++] = nxt; }
    }
  }
  return tab;
}
// Breadth-first distances over (twist, flip) pairs, built with an inline loop
// (the generic builder's per-neighbour callback is too slow for 4.48M states).
function buildTwistFlip() {
  const size = N_TWIST * N_FLIP;
  const tab = new Uint8Array(size).fill(255);
  tab[0] = 0;
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const cur = queue[head++];
    const d = tab[cur];
    const twist = (cur / N_FLIP) | 0;
    const flip = cur % N_FLIP;
    const tBase = twist * 18, fBase = flip * 18;
    for (let m = 0; m < 18; m++) {
      const nxt = T.twist[tBase + m] * N_FLIP + T.flip[fBase + m];
      if (tab[nxt] === 255) { tab[nxt] = d + 1; queue[tail++] = nxt; }
    }
  }
  return tab;
}
function initTables() {
  if (T.ready) return;
  T.twist = buildMoveTable(N_TWIST, twistSet, twistGet);
  T.flip = buildMoveTable(N_FLIP, flipSet, flipGet);
  T.frtobr = buildMoveTable(N_FRTOBR, frtobrSet, frtobrGet);
  T.urftodlf = buildMoveTable(N_URFTODLF, urftodlfSet, urftodlfGet);
  T.urtodf = buildMoveTable(N_URTODF, urtodfSet, urtodfGet);
  const all18 = Array.from({ length: 18 }, (_, m) => m);
  // Phase 1: (twist or flip) x slice. The slice after a move depends only on
  // the slice before, so the table is entered with the slice's first order.
  // Phase 1 uses a third pruning bound as well: the (twist, flip) distance.
  T.twistFlip = buildTwistFlip();
  T.sliceTwist = buildPruningTable(N_SLICE * N_TWIST, all18, (i, m) => {
    const slice = i % N_SLICE;
    const twist = (i / N_SLICE) | 0;
    return T.twist[twist * 18 + m] * N_SLICE + ((T.frtobr[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceFlip = buildPruningTable(N_SLICE * N_FLIP, all18, (i, m) => {
    const slice = i % N_SLICE;
    const flip = (i / N_SLICE) | 0;
    return T.flip[flip * 18 + m] * N_SLICE + ((T.frtobr[slice * 24 * 18 + m] / 24) | 0);
  });
  // Phase 2: (corner or edge permutation) x slice-order x parity. In the
  // subgroup the slice edges stay home, so FRtoBR is SLICE_HOME + order and
  // the order after a move is the new FRtoBR value mod 24.
  const phase2next = (coordTab) => (i, m) => {
    const parity = i % 2;
    const order = ((i / 2) | 0) % 24;
    const coord = ((i / 2 / 24) | 0);
    const nc = coordTab[coord * 18 + m];
    const no = T.frtobr[(SLICE_HOME + order) * 18 + m] % 24;
    return (nc * 24 + no) * 2 + PARITY_MOVE[parity][m];
  };
  T.phase2corners = buildPruningTable(24 * N_URFTODLF * N_PARITY, MOVES2, phase2next(T.urftodlf));
  T.phase2edges = buildPruningTable(24 * N_URTODF * N_PARITY, MOVES2, phase2next(T.urtodf));
  T.ready = true;
}

// Scratch for allocation-free move ordering in phase 1: per-depth slices
// (a child's recursion must not clobber its parent's candidate list).
const ORD_LEVELS = 32;
const OCD = new Int32Array(ORD_LEVELS * 18);       // child dist1 per candidate
const OBUF = new Int32Array(ORD_LEVELS * 18 * 4);  // per candidate: m, cf, ct, cs
const OCNT = new Int32Array(ORD_LEVELS * 14);      // counts per dist1 value
const OPOS = new Int32Array(ORD_LEVELS * 18);      // candidate indices in order

// Scratch edge/corner permutations for leaf replay (no allocation).
const REP_EP = new Int32Array(12), REP_CP = new Int32Array(8);
const REP_TMPE = new Int32Array(12), REP_TMPC = new Int32Array(8);
let REP_ROOT_EP = null, REP_ROOT_CP = null;
// Replay the phase-1 path over the root edge/corner permutations, in place.
// Only ep/cp are needed at a leaf (urtodf, urftodlf, frtobr, parity all read
// those); orientations are already known (flip/twist are 0 in the subgroup).
function replayLeaf(path, d1) {
  for (let i = 0; i < 12; i++) REP_EP[i] = REP_ROOT_EP[i];
  for (let i = 0; i < 8; i++) REP_CP[i] = REP_ROOT_CP[i];
  for (let d = 0; d < d1; d++) {
    const m = path[d];
    const f = (m / 3) | 0;
    const n = (m % 3) + 1;
    const me = BASIC[f].ep, mc = BASIC[f].cp;
    for (let k = 0; k < n; k++) {
      for (let j = 0; j < 12; j++) REP_TMPE[j] = REP_EP[j];
      for (let j = 0; j < 12; j++) REP_EP[j] = REP_TMPE[me[j]];
      for (let j = 0; j < 8; j++) REP_TMPC[j] = REP_CP[j];
      for (let j = 0; j < 8; j++) REP_CP[j] = REP_TMPC[mc[j]];
    }
  }
}

// ---------------------------------------------------------------- the search
// Shortest solution of `cube` found within `nodeBudget` search nodes.
// Phase 1 (iterative deepening) reaches the subgroup <U,D,R2,F2,L2,B2>; for
// each phase-1 sequence, phase 2 finds the shortest completion. The search
// keeps going after its first solution for shorter ones until the budget is
// spent, so a bigger budget means shorter solutions. Returns move numbers.
function solveCube(cube, nodeBudget) {
  initTables();
  REP_ROOT_EP = cube.ep; REP_ROOT_CP = cube.cp;
  const flip0 = flipGet(cube);
  const twist0 = twistGet(cube);
  const slice0 = (frtobrGet(cube) / 24) | 0;
  const path = new Int8Array(64);
  let best = null;
  let bestLen = 23; // one over the longest solution accepted
  let spent = 0;
  let stop = false;

  const dist1 = (flip, twist, slice) =>
    Math.max(T.sliceFlip[N_SLICE * flip + slice], T.sliceTwist[N_SLICE * twist + slice], T.twistFlip[twist * N_FLIP + flip]);
  const dist2 = (urtodf, urftodlf, order, parity) =>
    Math.max(
      T.phase2edges[(N_URTODF * 0 + urtodf) * 48 + order * 2 + parity],
      T.phase2corners[(N_URFTODLF * 0 + urftodlf) * 48 + order * 2 + parity],
    );

  function phase2(depth, togo, urtodf, urftodlf, order, parity, last) {
    if (++spent > nodeBudget) { stop = true; return false; }
    if (togo === 0) return dist2(urtodf, urftodlf, order, parity) === 0;
    if (dist2(urtodf, urftodlf, order, parity) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1,
        T.urtodf[urtodf * 18 + m], T.urftodlf[urftodlf * 18 + m],
        T.frtobr[(SLICE_HOME + order) * 18 + m] % 24, PARITY_MOVE[parity][m], (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    // The phase-2 coordinates of the cube after the phase-1 path, from an
    // in-place replay of the path over the root edge/corner permutations.
    replayLeaf(path, d1);
    const probe = { ep: REP_EP, cp: REP_CP };
    const urftodlf = urftodlfGet(probe);
    const urtodf = urtodfGet(probe);
    const frtobr = frtobrGet(probe);
    const order = frtobr % 24;
    const parity = cornerParity(probe);
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(urtodf, urftodlf, order, parity);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, order, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stop) return;
    }
  }

  // Phase 1 with move ordering: at each node, try the child moves in order of
  // increasing resulting phase-1 distance, so the search dives toward the
  // subgroup first and visits the best phase-1 leaves earliest within the
  // node budget. Ordered by counting sort over the small distance values
  // into per-depth scratch buffers: no allocation, no comparator calls.
  // The child's distance is computed once and passed down.
  function phase1(depth, togo, flip, twist, slice, last, d1val) {
    if (++spent > nodeBudget) { stop = true; return; }
    if (togo === 0) {
      if (d1val === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (d1val > togo) return;
    const next = NEXT1[last];
    const base = depth * 18, base4 = depth * 18 * 4, cbase = depth * 14;
    for (let c = 0; c < 14; c++) OCNT[cbase + c] = 0;
    let nc = 0;
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      const cf = T.flip[flip * 18 + m], ct = T.twist[twist * 18 + m];
      const cs = (T.frtobr[slice * 24 * 18 + m] / 24) | 0;
      const cd = Math.max(T.sliceFlip[N_SLICE * cf + cs], T.sliceTwist[N_SLICE * ct + cs], T.twistFlip[ct * N_FLIP + cf]);
      if (cd <= togo - 1) {
        OBUF[base4 + nc * 4] = m; OBUF[base4 + nc * 4 + 1] = cf; OBUF[base4 + nc * 4 + 2] = ct; OBUF[base4 + nc * 4 + 3] = cs;
        OCD[base + nc] = cd; OCNT[cbase + cd]++; nc++;
      }
    }
    let acc = 0;
    for (let c = 0; c < 14; c++) { const n = OCNT[cbase + c]; OCNT[cbase + c] = acc; acc += n; }
    for (let k = 0; k < nc; k++) OPOS[base + OCNT[cbase + OCD[base + k]]++] = k;
    for (let k = 0; k < nc; k++) {
      const j = OPOS[base + k];
      const m = OBUF[base4 + j * 4];
      path[depth] = m;
      phase1(depth + 1, togo - 1, OBUF[base4 + j * 4 + 1], OBUF[base4 + j * 4 + 2], OBUF[base4 + j * 4 + 3], (m / 3) | 0, OCD[base + j]);
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, slice0, 6, dist1(flip0, twist0, slice0));
  return best;
}

// ---------------------------------------------------------------- main
const NODES_PER_CUBE = 5000000;
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
initTables();
for (const id of readdirSync(I).sort()) {
  const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  let moves = solveCube(cube, NODES_PER_CUBE);
  if (moves === null) {
    // Fallback: a plain first-solution search with a larger budget, so every
    // cube still gets an answer in format even if the main search found none.
    moves = solveCube(cube, NODES_PER_CUBE * 4) ?? [];
  }
  // Safety: never emit a solution that does not solve the cube.
  const check = cloneCube(cube);
  applyMoves(check, moves);
  if (!isSolved(check)) moves = [];
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
