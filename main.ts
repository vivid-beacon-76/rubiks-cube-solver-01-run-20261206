// Rubik's cube solver: a from-scratch two-phase (Kociemba-style) search.
//
// Reads /input/i001..i010/cube.txt (MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR
// override the paths) and writes /output/<id>/solution.txt for each cube.
// One 60s wall budget across the whole set, so the search is cut off by a
// pure node counter, never by the clock: two runs are byte-identical.
//
// Phase 1 drives the cube into the G1 subgroup (all corners/edges oriented,
// slice edges in the slice) with coordinates twist/flip/slice and two BFS
// pruning tables. Phase 2 solves inside G1 with coordinates cornerPerm,
// edgePerm, slicePerm and two more pruning tables. First solution target is
// 24 moves, then the target drops by one after each solution found.

import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube model
// Faces U, R, F, D, L, B; facelet string is 54 letters in that face order.
// Corner slots URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB; edge slots UR, UF,
// UL, UB, DR, DF, DL, DB, FR, FL, BL, BR.
const FACES = 'URFDLB';
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The six clockwise face turns as cubie permutations (cp/co for corners,
// ep/eo for edges). A move number is face * 3 + power: power 0 a quarter
// turn, 1 a half turn, 2 a counter-clockwise quarter turn.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// Compose the six face turns into all 18 moves.
function composeMove(face, turns) {
  const base = BASIC[face];
  let cp = [0, 1, 2, 3, 4, 5, 6, 7];
  let co = [0, 0, 0, 0, 0, 0, 0, 0];
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  let eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let t = 0; t < turns; t++) {
    const ncp = new Array(8);
    const nco = new Array(8);
    const nep = new Array(12);
    const neo = new Array(12);
    for (let i = 0; i < 8; i++) { ncp[i] = cp[base.cp[i]]; nco[i] = (co[base.cp[i]] + base.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { nep[i] = ep[base.ep[i]]; neo[i] = (eo[base.ep[i]] + base.eo[i]) % 2; }
    cp = ncp; co = nco; ep = nep; eo = neo;
  }
  return { cp, co, ep, eo };
}
const MOVES = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) MOVES.push(composeMove(f, p + 1));
// Inverse of move m: same face, complementary quarter turns.
const INV = [];
for (let m = 0; m < 18; m++) {
  const f = (m / 3) | 0;
  const turns = (m % 3) + 1;
  INV.push(f * 3 + ((4 - turns) % 4) - 1 + 1 - 1 + ((((4 - turns) % 4) - 1)));
}
for (let m = 0; m < 18; m++) {
  const f = (m / 3) | 0;
  const turns = (m % 3) + 1;
  INV[m] = f * 3 + (((4 - turns) % 4) - 1);
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ------------------------------------------------------------------- parsing
// Facelet string -> cubie state. Corner orientation is the index of the
// first U/D-coloured facelet in the corner's triple; edge orientation is 0
// when the two facelet colours appear in the edge's home order.
function parseCube(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8);
  const co = new Array(8);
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
    cp[i] = j;
    co[i] = ori;
  }
  const ep = new Array(12);
  const eo = new Array(12);
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j;
    eo[i] = o;
  }
  const st = { cp, co, ep, eo };
  if (toFacelets(st) !== s) return null;
  return st;
}

function toFacelets(st) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + st.co[i]) % 3]] = CORNER_COLOR[st.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + st.eo[i]) % 2]] = EDGE_COLOR[st.ep[i]][n];
  return out.join('');
}

function applyMovesToState(st, moves) {
  for (const m of moves) {
    const mv = MOVES[m];
    const ncp = new Array(8);
    const nco = new Array(8);
    const nep = new Array(12);
    const neo = new Array(12);
    for (let i = 0; i < 8; i++) { ncp[i] = st.cp[mv.cp[i]]; nco[i] = (st.co[mv.cp[i]] + mv.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { nep[i] = st.ep[mv.ep[i]]; neo[i] = (st.eo[mv.ep[i]] + mv.eo[i]) % 2; }
    st.cp = ncp; st.co = nco; st.ep = nep; st.eo = neo;
  }
  return st;
}

function isSolvedState(st) {
  for (let i = 0; i < 8; i++) if (st.cp[i] !== i || st.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (st.ep[i] !== i || st.eo[i] !== 0) return false;
  return true;
}

// --------------------------------------------------------------- coordinates
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];

function twistOf(co) {
  let t = 0;
  for (let i = 0; i < 7; i++) t = t * 3 + co[i];
  return t;
}
function flipOf(eo) {
  let f = 0;
  for (let i = 0; i < 11; i++) f = f * 2 + eo[i];
  return f;
}

// Slice coordinate: the 4 slice edges (FR, FL, BL, BR = 8..11) among the 12
// slots, ranked by their sorted positions. Combinations are generated in
// lexicographic order; a 12-bit mask indexes the rank directly.
const SLICE_MASKS = [];
const MASK_TO_SLICE = new Int16Array(4096).fill(-1);
for (let a = 0; a < 12; a++) for (let b = a + 1; b < 12; b++) for (let c = b + 1; c < 12; c++) for (let d = c + 1; d < 12; d++) {
  const mask = (1 << a) | (1 << b) | (1 << c) | (1 << d);
  MASK_TO_SLICE[mask] = SLICE_MASKS.length;
  SLICE_MASKS.push(mask);
}
function sliceOf(ep) {
  let mask = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) mask |= (1 << i);
  // Rank reversed so that 0 is the home combination (slice edges on their
  // home slots 8..11): G1 and the solved cube both sit at slice 0.
  return 494 - MASK_TO_SLICE[mask];
}
function sliceToEp(s, ep) {
  const mask = SLICE_MASKS[494 - s];
  let si = 0;
  let oi = 0;
  for (let i = 0; i < 12; i++) {
    if (mask & (1 << i)) ep[i] = 8 + si++;
    else ep[i] = oi++;
  }
}

function permRank(p, n) {
  let r = 0;
  for (let i = 0; i < n - 1; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    r += c * FACT[n - 1 - i];
  }
  return r;
}
function permUnrank(r, n, p) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const idx = (r / f) | 0;
    p[i] = avail.splice(idx, 1)[0];
    r %= f;
  }
}
function cornerPermOf(cp) { return permRank(cp, 8); }
// The 8 U/D edges (0..7) at the 8 non-slice slots, in slot order.
function edgePermOf(ep) {
  const p = [];
  for (let i = 0; i < 12; i++) if (ep[i] < 8) p.push(ep[i]);
  return permRank(p, 8);
}
// The 4 slice edges at the 4 slice slots, in slot order.
function slicePermOf(ep) {
  const p = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) p.push(ep[i] - 8);
  return permRank(p, 4);
}

// -------------------------------------------------------------- move tables
let twistMove, flipMove, sliceMove, cpMove, epMove, spMove;
let twistSlice, flipSlice, cpSlice, epSlice;

function buildMoveTables() {
  twistMove = new Uint16Array(2187 * 18);
  flipMove = new Uint16Array(2048 * 18);
  sliceMove = new Uint16Array(495 * 18);
  const co = new Array(8);
  const nco = new Array(8);
  const eo = new Array(12);
  const neo = new Array(12);
  const ep = new Array(12);
  const nep = new Array(12);
  for (let t = 0; t < 2187; t++) {
    let v = t;
    let sum = 0;
    for (let i = 6; i >= 0; i--) { co[i] = v % 3; sum += co[i]; v = (v / 3) | 0; }
    co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m];
      for (let i = 0; i < 8; i++) nco[i] = (co[mv.cp[i]] + mv.co[i]) % 3;
      twistMove[t * 18 + m] = twistOf(nco);
    }
  }
  for (let f = 0; f < 2048; f++) {
    let v = f;
    let sum = 0;
    for (let i = 10; i >= 0; i--) { eo[i] = v % 2; sum += eo[i]; v = (v / 2) | 0; }
    eo[11] = sum % 2;
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m];
      for (let i = 0; i < 12; i++) neo[i] = (eo[mv.ep[i]] + mv.eo[i]) % 2;
      flipMove[f * 18 + m] = flipOf(neo);
    }
  }
  for (let s = 0; s < 495; s++) {
    sliceToEp(s, ep);
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m];
      for (let i = 0; i < 12; i++) nep[i] = ep[mv.ep[i]];
      sliceMove[s * 18 + m] = sliceOf(nep);
    }
  }
  // Phase-2 moves: U, U2, U', D, D2, D', F2, B2, L2, R2.
  const P2 = [0, 1, 2, 9, 10, 11, 7, 16, 13, 4];
  cpMove = new Uint16Array(40320 * 10);
  epMove = new Uint16Array(40320 * 10);
  spMove = new Uint8Array(24 * 10);
  const cp = new Array(8);
  const ncp = new Array(8);
  for (let r = 0; r < 40320; r++) {
    permUnrank(r, 8, cp);
    for (let k = 0; k < 10; k++) {
      const mv = MOVES[P2[k]];
      for (let i = 0; i < 8; i++) ncp[i] = cp[mv.cp[i]];
      cpMove[r * 10 + k] = permRank(ncp, 8);
    }
  }
  for (let r = 0; r < 40320; r++) {
    permUnrank(r, 8, cp);
    for (let i = 0; i < 8; i++) ep[i] = cp[i];
    for (let i = 8; i < 12; i++) ep[i] = i;
    for (let k = 0; k < 10; k++) {
      const mv = MOVES[P2[k]];
      for (let i = 0; i < 12; i++) nep[i] = ep[mv.ep[i]];
      const p = [];
      for (let i = 0; i < 8; i++) p.push(nep[i]);
      epMove[r * 10 + k] = permRank(p, 8);
    }
  }
  const sp = new Array(4);
  const nsp = new Array(4);
  for (let r = 0; r < 24; r++) {
    permUnrank(r, 4, sp);
    for (let i = 0; i < 8; i++) ep[i] = i;
    for (let i = 0; i < 4; i++) ep[8 + i] = 8 + sp[i];
    for (let k = 0; k < 10; k++) {
      const mv = MOVES[P2[k]];
      for (let i = 0; i < 12; i++) nep[i] = ep[mv.ep[i]];
      for (let i = 0; i < 4; i++) nsp[i] = nep[8 + i] - 8;
      spMove[r * 10 + k] = permRank(nsp, 4);
    }
  }
  return P2;
}
let P2MOVES;

// BFS pruning table over a coordinate pair (a, b): dist[a * nB + b].
function buildPrune(nA, nB, moveA, moveB, nMoves) {
  const total = nA * nB;
  const dist = new Int8Array(total).fill(-1);
  const q = new Int32Array(total);
  let head = 0;
  let tail = 0;
  dist[0] = 0;
  q[tail++] = 0;
  while (head < tail) {
    const s = q[head++];
    const a = (s / nB) | 0;
    const b = s % nB;
    const d = dist[s];
    for (let m = 0; m < nMoves; m++) {
      const ns = moveA[a * nMoves + m] * nB + moveB[b * nMoves + m];
      if (dist[ns] < 0) { dist[ns] = d + 1; q[tail++] = ns; }
    }
  }
  return dist;
}

function buildTables() {
  P2MOVES = buildMoveTables();
  if (process.env.DEBUG) console.error('move tables built');
  twistSlice = buildPrune(2187, 495, twistMove, sliceMove, 18);
  if (process.env.DEBUG) console.error('twistSlice built');
  flipSlice = buildPrune(2048, 495, flipMove, sliceMove, 18);
  if (process.env.DEBUG) console.error('flipSlice built');
  cpSlice = buildPrune(40320, 24, cpMove, spMove, 10);
  if (process.env.DEBUG) console.error('cpSlice built');
  epSlice = buildPrune(40320, 24, epMove, spMove, 10);
  if (process.env.DEBUG) console.error('epSlice built');
}

// -------------------------------------------------------------------- search
const NODE_LIMIT = 7800000; // nodes per cube, pure counter (no clock)
const FIRST_LEAF_CAP = 60000; // phase-2 nodes per G1 leaf, first solution
const REDUCE_LEAF_CAP = 35000; // phase-2 nodes per G1 leaf, reductions

let nodes = 0;
let leafNodes = 0;
let leafCap = FIRST_LEAF_CAP;
let abortSearch = false; // whole-cube node budget spent
let leafAbort = false; // this one phase-2 call spent its own leaf quota
let targetTotal = 24;
let initTwist = 0;
let initFlip = 0;
let initSlice = 0;
const seq1 = [];
const seq2 = [];
let foundSeq = null;

// Live cubie state during the phase-1 walk.
const curCp = new Int8Array(8);
const curCo = new Int8Array(8);
const curEp = new Int8Array(12);
const curEo = new Int8Array(12);
// The initial state, restored before every attempt: a successful attempt
// leaves the live state mid-path (the success unwind skips the undos).
const initCp = new Int8Array(8);
const initCo = new Int8Array(8);
const initEp = new Int8Array(12);
const initEo = new Int8Array(12);
const tmpCp = new Int8Array(8);
const tmpCo = new Int8Array(8);
const tmpEp = new Int8Array(12);
const tmpEo = new Int8Array(12);

function applyLive(m) {
  const mv = MOVES[m];
  for (let i = 0; i < 8; i++) { tmpCp[i] = curCp[mv.cp[i]]; tmpCo[i] = (curCo[mv.cp[i]] + mv.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { tmpEp[i] = curEp[mv.ep[i]]; tmpEo[i] = (curEo[mv.ep[i]] + mv.eo[i]) % 2; }
  curCp.set(tmpCp); curCo.set(tmpCo); curEp.set(tmpEp); curEo.set(tmpEo);
}

function dfs2(cp, ep, sp, depth, maxDepth, lastFace) {
  if (cp === 0 && ep === 0 && sp === 0) return true;
  if (depth === maxDepth) return false;
  const h1 = cpSlice[cp * 24 + sp];
  const h2 = epSlice[ep * 24 + sp];
  const h = h1 > h2 ? h1 : h2;
  if (depth + h > maxDepth) return false;
  for (let k = 0; k < 10; k++) {
    if (abortSearch || leafAbort) return false;
    const m = P2MOVES[k];
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    nodes++;
    leafNodes++;
    if (nodes >= NODE_LIMIT) { abortSearch = true; return false; }
    if (leafNodes >= leafCap) { leafAbort = true; return false; }
    seq2.push(m);
    if (dfs2(cpMove[cp * 10 + k], epMove[ep * 10 + k], spMove[sp * 10 + k], depth + 1, maxDepth, f)) return true;
    seq2.pop();
  }
  return false;
}

function dfs1(twist, flip, slice, depth, maxDepth, lastFace) {
  if (abortSearch) return false;
  if (twist === 0 && flip === 0 && slice === 0) {
    const cp = cornerPermOf(curCp);
    const ep = edgePermOf(curEp);
    const sp = slicePermOf(curEp);
    const rem = targetTotal - depth;
    seq2.length = 0;
    leafNodes = 0;
    leafAbort = false;
    if (dfs2(cp, ep, sp, 0, rem, -1)) {
      foundSeq = seq1.concat(seq2);
      return true;
    }
    return false;
  }
  if (depth === maxDepth) return false;
  const h1 = twistSlice[twist * 495 + slice];
  const h2 = flipSlice[flip * 495 + slice];
  const h = h1 > h2 ? h1 : h2;
  if (depth + h > maxDepth) return false;
  for (let m = 0; m < 18; m++) {
    if (abortSearch) return false;
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    nodes++;
    if (nodes >= NODE_LIMIT) { abortSearch = true; return false; }
    applyLive(m);
    seq1.push(m);
    const nt = twistMove[twist * 18 + m];
    const nf = flipMove[flip * 18 + m];
    const ns = sliceMove[slice * 18 + m];
    if (dfs1(nt, nf, ns, depth + 1, maxDepth, f)) return true;
    seq1.pop();
    applyLive(INV[m]);
  }
  return false;
}

function attempt(target) {
  targetTotal = target;
  for (let d1 = 0; d1 <= target; d1++) {
    if (abortSearch) return null;
    curCp.set(initCp); curCo.set(initCo); curEp.set(initEp); curEo.set(initEo);
    seq1.length = 0;
    foundSeq = null;
    if (dfs1(initTwist, initFlip, initSlice, 0, d1, -1)) return foundSeq;
  }
  return null;
}

// Merge consecutive same-face moves (U U -> U2, U U' -> cancel, ...).
function tidy(moves) {
  const out = [];
  for (const m of moves) {
    const f = (m / 3) | 0;
    const last = out[out.length - 1];
    if (last !== undefined && ((last / 3) | 0) === f) {
      const turns = (((last % 3) + 1) + ((m % 3) + 1)) % 4;
      out.pop();
      if (turns === 1) out.push(f * 3 + 0);
      else if (turns === 2) out.push(f * 3 + 1);
      else if (turns === 3) out.push(f * 3 + 2);
    } else {
      out.push(m);
    }
  }
  return out;
}

function solveCube(facelets) {
  const st = parseCube(facelets);
  if (st === null) return [];
  if (isSolvedState(st)) return [];
  curCp.set(st.cp); curCo.set(st.co); curEp.set(st.ep); curEo.set(st.eo);
  initCp.set(st.cp); initCo.set(st.co); initEp.set(st.ep); initEo.set(st.eo);
  initTwist = twistOf(st.co);
  initFlip = flipOf(st.eo);
  initSlice = sliceOf(st.ep);
  nodes = 0;
  abortSearch = false;
  leafCap = FIRST_LEAF_CAP;
  let best = null;
  let target = 24;
  while (!abortSearch) {
    const sol = attempt(target);
    if (!sol) break;
    best = sol;
    if (sol.length <= 2) break;
    leafCap = REDUCE_LEAF_CAP;
    target = sol.length - 1;
  }
  return best || [];
}

function verifySolution(facelets, moves) {
  const st = parseCube(facelets);
  if (st === null) return false;
  applyMovesToState(st, moves);
  return isSolvedState(st);
}

// ---------------------------------------------------------------------- main
function selfTest() {
  const solved = 'UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB';
  const st0 = parseCube(solved);
  console.error('parse solved:', st0 !== null, 'roundtrip:', !!st0 && toFacelets(st0) === solved);
  for (let m = 0; m < 18; m++) {
    const st = parseCube(solved);
    applyMovesToState(st, [m, INV[m]]);
    if (!isSolvedState(st)) console.error('move/inv FAIL', m, moveName(m));
  }
  let seed = 12345;
  const rnd = () => (seed = (seed * 1103515245 + 12345) & 0x7fffffff) / 0x7fffffff;
  for (let trial = 0; trial < 200; trial++) {
    const st = parseCube(solved);
    let tw = 0, fl = 0, sl = 0;
    for (let i = 0; i < 20; i++) {
      const m = (rnd() * 18) | 0;
      applyMovesToState(st, [m]);
      tw = twistMove[tw * 18 + m];
      fl = flipMove[fl * 18 + m];
      sl = sliceMove[sl * 18 + m];
      if (tw !== twistOf(st.co) || fl !== flipOf(st.eo) || sl !== sliceOf(st.ep)) {
        console.error('coord mismatch trial', trial, 'step', i, 'move', moveName(m), tw, twistOf(st.co), fl, flipOf(st.eo), sl, sliceOf(st.ep));
        return;
      }
    }
    if (toFacelets(st) !== '' && parseCube(toFacelets(st)) === null) console.error('parse roundtrip FAIL trial', trial);
  }
  console.error('coord test done');
  // phase-2 tables: walk inside G1 from solved with P2 moves only
  for (let trial = 0; trial < 100; trial++) {
    const st = parseCube(solved);
    let cp = 0, ep = 0, sp = 0;
    for (let i = 0; i < 20; i++) {
      const k = (rnd() * 10) | 0;
      const m = P2MOVES[k];
      applyMovesToState(st, [m]);
      cp = cpMove[cp * 10 + k];
      ep = epMove[ep * 10 + k];
      sp = spMove[sp * 10 + k];
      if (cp !== cornerPermOf(st.cp) || ep !== edgePermOf(st.ep) || sp !== slicePermOf(st.ep)) {
        console.error('p2 coord mismatch trial', trial, 'step', i, 'move', moveName(m), cp, cornerPermOf(st.cp), ep, edgePermOf(st.ep), sp, slicePermOf(st.ep));
        return;
      }
    }
  }
  console.error('p2 coord test done');
  // live-state walk: applyLive/INV must track the same state as the tables
  {
    const st = parseCube(solved);
    curCp.set(st.cp); curCo.set(st.co); curEp.set(st.ep); curEo.set(st.eo);
    let tw = 0, fl = 0, sl = 0;
    const path = [];
    for (let i = 0; i < 30; i++) {
      const m = (rnd() * 18) | 0;
      path.push(m);
      applyLive(m);
      tw = twistMove[tw * 18 + m];
      fl = flipMove[fl * 18 + m];
      sl = sliceMove[sl * 18 + m];
      if (tw !== twistOf(curCo) || fl !== flipOf(curEo) || sl !== sliceOf(curEp)) {
        console.error('LIVE mismatch step', i, 'move', moveName(m), tw, twistOf(curCo), fl, flipOf(curEo), sl, sliceOf(curEp));
        return;
      }
    }
    for (let i = path.length - 1; i >= 0; i--) applyLive(INV[path[i]]);
    if (!isSolvedState({ cp: Array.from(curCp), co: Array.from(curCo), ep: Array.from(curEp), eo: Array.from(curEo) })) {
      console.error('LIVE undo FAIL', Array.from(curCp), Array.from(curCo), Array.from(curEp), Array.from(curEo));
      return;
    }
    console.error('live-state test done');
  }
  // End-to-end on a G1-only scramble (phase 1 depth 0; phase 2 does the work).
  {
    const st = parseCube(solved);
    const seq = [0, 9, 7, 4, 2, 11, 16, 13, 1, 10];
    applyMovesToState(st, seq);
    const fl = toFacelets(st);
    const got = solveCube(fl);
    console.error('G1-only test: got', got.length, 'moves, verify', verifySolution(fl, got), 'nodes', nodes);
  }
  // End-to-end on random scrambles of increasing length.
  {
    let seed3 = 4242;
    const rnd3 = () => (seed3 = (seed3 * 1103515245 + 12345) & 0x7fffffff) / 0x7fffffff;
    for (const len of [1, 2, 3, 5, 8, 12]) {
      const st = parseCube(solved);
      const seq = [];
      for (let i = 0; i < len; i++) seq.push((rnd3() * 18) | 0);
      applyMovesToState(st, seq);
      const fl = toFacelets(st);
      const got = solveCube(fl);
      console.error('scramble len', len, seq.map(moveName).join(' '), '-> got', got.length, got.map(moveName).join(' '), 'verify', verifySolution(fl, got), 'nodes', nodes);
    }
  }
}

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  buildTables();
  if (process.env.DEBUG) selfTest();
  for (let k = 1; k <= 10; k++) {
    const id = 'i' + String(k).padStart(3, '0');
    let facelets = '';
    try {
      facelets = readFileSync(join(inputDir, id, 'cube.txt'), 'utf8').trim();
    } catch (e) {
      facelets = '';
    }
    let moves = [];
    if (facelets) moves = solveCube(facelets);
    if (process.env.DEBUG && id === 'i001' && facelets) {
      const st = parseCube(facelets);
      applyMovesToState(st, moves);
      console.error('i001 replay: solved?', isSolvedState(st), 'twist', twistOf(st.co), 'flip', flipOf(st.eo), 'slice', sliceOf(st.ep), 'cp', cornerPermOf(st.cp), 'ep', edgePermOf(st.ep), 'sp', slicePermOf(st.ep), 'co', st.co.join(''), 'eo', st.eo.join(''));
    }
    if (process.env.DEBUG) console.error(id, 'parsed', !!facelets, 'moves', moves.length, 'nodes', nodes, 'abort', abortSearch, 'selfVerifyRaw', facelets ? verifySolution(facelets, moves) : '-', 'selfVerifyTidy', facelets ? verifySolution(facelets, tidy(moves)) : '-');
    let out = tidy(moves);
    if (facelets && !verifySolution(facelets, out)) out = moves;
    mkdirSync(join(outputDir, id), { recursive: true });
    writeFileSync(join(outputDir, id, 'solution.txt'), out.map(moveName).join(' '));
  }
}

main();
