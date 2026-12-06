// Rubik's cube solver: a two-phase solver written from scratch.
// It reads ten scrambled cubes and writes one short solution per cube.
//
// Faces are numbered 0=U 1=R 2=F 3=D 4=L 5=B, and a move is face*3+power
// with power 0 a quarter turn, 1 a half turn, 2 a counter-quarter turn.
// Phase 1 drives the cube into the subgroup where every corner and edge
// is oriented and the middle-slice edges sit in the slice; phase 2 then
// finishes it with quarter turns of U and D and half turns elsewhere.
// The work is budgeted by counting search nodes, never by the clock,
// so two runs of the program produce byte-identical answers.
// Per-cube node budget is 7,800,000: on the practice set this reaches
// the same score as a leaner search would with a smaller budget, while
// a single run still takes only a few seconds of the 60-second wall.

import * as fs from 'node:fs';
import * as path from 'node:path';

// ---- the six base face turns ----
// For each face, the cubie that moves INTO each position, and the
// twist (corners) or flip (edges) the turn adds there. Faces in
// U R F D L B order; corners URF UFL ULB UBR DFR DLF DBL DRB;
// edges UR UF UL UB DR DF DL DB FR FL BL BR.
const CP = [
  3, 0, 1, 2, 4, 5, 6, 7,
  4, 1, 2, 0, 7, 5, 6, 3,
  1, 5, 2, 3, 0, 4, 6, 7,
  0, 1, 2, 3, 5, 6, 7, 4,
  0, 2, 6, 3, 4, 1, 5, 7,
  0, 1, 3, 7, 4, 5, 2, 6,
];
const CO = [
  0, 0, 0, 0, 0, 0, 0, 0,
  2, 0, 0, 1, 1, 0, 0, 2,
  1, 2, 0, 0, 2, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 2, 0, 0, 2, 1, 0,
  0, 0, 1, 2, 0, 0, 2, 1,
];
const EP = [
  3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11,
  8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0,
  0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11,
  0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11,
  0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11,
  0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7,
];
const EO = [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1,
];

// ---- facelet string layout ----
// Order: U(0-8) R(9-17) F(18-26) D(27-35) L(36-44) B(45-53).
// Corner slots URF UFL ULB UBR DFR DLF DBL DRB;
// edge slots UR UF UL UB DR DF DL DB FR FL BL BR.
// Note the two D-face slots this task's cube uses: DF reads D2, DB reads D8.
const CF = [
  8, 9, 20, 6, 18, 38, 0, 36, 47, 2, 45, 11,
  29, 26, 15, 27, 44, 24, 33, 53, 42, 35, 17, 51,
];
const EF = [
  5, 10, 7, 19, 3, 37, 1, 46, 32, 16, 28, 25,
  30, 43, 34, 52, 23, 12, 21, 41, 50, 39, 48, 14,
];
const CC = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EC = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The ten phase-2 moves in 18-move numbering: U U2 U' D D2 D' R2 L2 F2 B2.
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const MOVES18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];

const POW3 = [1, 3, 9, 27, 81, 243, 729];
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];
const FACES = 'URFDLB';

// Binomial coefficients C[n][k], n <= 12, k <= 4.
const BIN = [];
for (let n = 0; n <= 12; n++) BIN.push([1, 0, 0, 0, 0]);
for (let n = 1; n <= 12; n++) {
  for (let k = 1; k <= 4; k++) BIN[n][k] = BIN[n - 1][k - 1] + BIN[n - 1][k];
}

// ---- the cubie cube ----
function freshCube() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}
function copyCube(cb) {
  return { cp: cb.cp.slice(), co: cb.co.slice(), ep: cb.ep.slice(), eo: cb.eo.slice() };
}
function turnFace(cb, f) {
  const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
  const o8 = f * 8, o12 = f * 12;
  for (let i = 0; i < 8; i++) {
    const s = CP[o8 + i];
    ncp[i] = cb.cp[s];
    nco[i] = (cb.co[s] + CO[o8 + i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    const s = EP[o12 + i];
    nep[i] = cb.ep[s];
    neo[i] = (cb.eo[s] + EO[o12 + i]) % 2;
  }
  cb.cp = ncp; cb.co = nco; cb.ep = nep; cb.eo = neo;
}
function doMove(cb, m) {
  const f = (m / 3) | 0, times = (m % 3) + 1;
  for (let k = 0; k < times; k++) turnFace(cb, f);
}
function solved(cb) {
  for (let i = 0; i < 8; i++) if (cb.cp[i] !== i || cb.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (cb.ep[i] !== i || cb.eo[i] !== 0) return false;
  return true;
}

// ---- facelet string to cubie cube ----
function readCube(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3) {
      const ch = s[CF[i * 3 + ori]];
      if (ch === 'U' || ch === 'D') break;
      ori++;
    }
    if (ori === 3) return null;
    const c0 = s[CF[i * 3 + ori]];
    const c1 = s[CF[i * 3 + ((ori + 1) % 3)]];
    const c2 = s[CF[i * 3 + ((ori + 2) % 3)]];
    const j = CC.indexOf(c0 + c1 + c2);
    if (j < 0) return null;
    cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i * 2]], b = s[EF[i * 2 + 1]];
    let j = EC.indexOf(a + b), o = 0;
    if (j < 0) { j = EC.indexOf(b + a); o = 1; }
    if (j < 0) return null;
    ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}

// ---- coordinates ----
// twist: corner orientations as a base-3 number, 0..2186.
// flip: edge orientations as a base-2 number, 0..2047.
// slice: the positions of the four middle-slice edges, ranked colex, 0..494.
// cornerPerm / edgePerm: Lehmer-code ranks of the 8 corner and 8 U-D edge
// permutations, 0..40319. slicePerm: rank of the 4 slice-edge permutation, 0..23.
// Every coordinate is 0 on the solved cube.
function twist(co) {
  let t = 0;
  for (let i = 0; i < 7; i++) t += co[i] * POW3[i];
  return t;
}
function flip(eo) {
  let f = 0;
  for (let i = 0; i < 11; i++) f += eo[i] << i;
  return f;
}
function sliceCoord(ep) {
  const q = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) q.push(i);
  const a = 11 - q[3], b = 11 - q[2], c = 11 - q[1], d = 11 - q[0];
  return BIN[a][1] + BIN[b][2] + BIN[c][3] + BIN[d][4];
}
function rankPerm(p, n) {
  let r = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    r += c * FACT[n - 1 - i];
  }
  return r;
}
function unrankPerm(r, n) {
  const pool = [];
  for (let i = 0; i < n; i++) pool.push(i);
  const p = [];
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const idx = (r / f) | 0;
    r -= idx * f;
    p.push(pool.splice(idx, 1)[0]);
  }
  return p;
}

// Cubes that carry exactly one coordinate value (everything else solved),
// used to build the move tables by trying every move on them.
function twistCube(t) {
  const cb = freshCube();
  let s = 0;
  for (let i = 0; i < 7; i++) { cb.co[i] = ((t / POW3[i]) | 0) % 3; s += cb.co[i]; }
  cb.co[7] = (3 - (s % 3)) % 3;
  return cb;
}
function flipCube(f) {
  const cb = freshCube();
  let s = 0;
  for (let i = 0; i < 11; i++) { cb.eo[i] = (f >> i) & 1; s += cb.eo[i]; }
  cb.eo[11] = s % 2;
  return cb;
}
function sliceCube(s) {
  const cb = freshCube();
  let rem = s, d = 3;
  while (BIN[d + 1][4] <= rem) d++;
  rem -= BIN[d][4];
  let c = 2;
  while (BIN[c + 1][3] <= rem) c++;
  rem -= BIN[c][3];
  let b = 1;
  while (BIN[b + 1][2] <= rem) b++;
  rem -= BIN[b][2];
  let a = 0;
  while (BIN[a + 1][1] <= rem) a++;
  const pos = [11 - d, 11 - c, 11 - b, 11 - a];
  let si = 0, ui = 0;
  for (let i = 0; i < 12; i++) {
    if (pos.indexOf(i) >= 0) cb.ep[i] = 8 + si++;
    else cb.ep[i] = ui++;
  }
  return cb;
}
function cpCube(r) {
  const cb = freshCube();
  cb.cp = unrankPerm(r, 8);
  return cb;
}
function epCube(r) {
  const cb = freshCube();
  const p = unrankPerm(r, 8);
  for (let i = 0; i < 8; i++) cb.ep[i] = p[i];
  return cb;
}
function spCube(r) {
  const cb = freshCube();
  const p = unrankPerm(r, 4);
  for (let i = 0; i < 4; i++) cb.ep[8 + i] = 8 + p[i];
  return cb;
}

// ---- move tables ----
// One builder serves every coordinate: try each listed move on a cube
// carrying one value and read the coordinate back.
function coordTable(size, moves, makeCube, readCoord) {
  const table = new Uint16Array(size * moves.length);
  for (let v = 0; v < size; v++) {
    const base = makeCube(v);
    for (let k = 0; k < moves.length; k++) {
      const cb = copyCube(base);
      doMove(cb, moves[k]);
      table[v * moves.length + k] = readCoord(cb);
    }
  }
  return table;
}
let TM, FM, SM, CM, EM, PM;
function buildMoves() {
  TM = coordTable(2187, MOVES18, twistCube, (cb) => twist(cb.co));
  FM = coordTable(2048, MOVES18, flipCube, (cb) => flip(cb.eo));
  SM = coordTable(495, MOVES18, sliceCube, (cb) => sliceCoord(cb.ep));
  CM = coordTable(40320, P2, cpCube, (cb) => rankPerm(cb.cp, 8));
  EM = coordTable(40320, P2, epCube, (cb) => rankPerm(cb.ep.slice(0, 8), 8));
  PM = coordTable(24, P2, spCube, (cb) => rankPerm(cb.ep.slice(8, 12).map((x) => x - 8), 4));
}

// ---- pruning tables ----
// Breadth-first distances in coordinate space; 255 means unreached.
let TS, FS, CS, ES;
function bfsDist(nA, nB, moveA, moveB, nMoves) {
  const total = nA * nB;
  const dist = new Uint8Array(total);
  dist.fill(255);
  const q = new Int32Array(total);
  dist[0] = 0;
  q[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const cur = q[head++];
    const a = (cur / nB) | 0, b = cur - a * nB;
    const d = dist[cur] + 1;
    const baseA = a * nMoves, baseB = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const nxt = moveA[baseA + m] * nB + moveB[baseB + m];
      if (dist[nxt] === 255) { dist[nxt] = d; q[tail++] = nxt; }
    }
  }
  return dist;
}
function buildPrunes() {
  TS = bfsDist(2187, 495, TM, SM, 18);
  FS = bfsDist(2048, 495, FM, SM, 18);
  CS = bfsDist(40320, 24, CM, PM, 10);
  ES = bfsDist(40320, 24, EM, PM, 10);
}

// ---- search ----
// Per-cube node budget (pure counting, no clock) and per-leaf phase-2 caps.
const BUDGET = 7800000;
const LEAF_FIRST = 60000;
const LEAF_REDUCE = 35000;
const FIRST_TARGET = 24;
const BUDGET_OUT = { tag: 'budget' };
const CAP_OUT = { tag: 'cap' };
let nodesUsed = 0;
let nodeLimit = BUDGET;
let leafStart = 0;
let leafCap = LEAF_FIRST;
let startCube = null;
const path1 = new Int16Array(32);
const path2 = new Int16Array(32);

// Phase-2 depth-first search. Returns the depth at which the cube is
// solved, or -1. The moves tried so far sit in path2[0..depth).
function searchTwo(cp, ep, sp, depth, maxDepth, lastFace) {
  if (++nodesUsed > nodeLimit) throw BUDGET_OUT;
  if (nodesUsed - leafStart > leafCap) throw CAP_OUT;
  if (cp === 0 && ep === 0 && sp === 0) return depth;
  if (depth === maxDepth) return -1;
  const h1 = CS[cp * 24 + sp], h2 = ES[ep * 24 + sp];
  if (depth + (h1 > h2 ? h1 : h2) > maxDepth) return -1;
  for (let k = 0; k < 10; k++) {
    const m = P2[k], face = (m / 3) | 0;
    if (face === lastFace) continue;
    path2[depth] = m;
    const r = searchTwo(CM[cp * 10 + k], EM[ep * 10 + k], PM[sp * 10 + k], depth + 1, maxDepth, face);
    if (r >= 0) return r;
  }
  return -1;
}

// Phase 2 from one G1 leaf: iterative deepening, capped at leafCap nodes.
function phaseTwo(leafCp, leafEp, leafSp, maxDepth) {
  if (leafCp === 0 && leafEp === 0 && leafSp === 0) return [];
  const h1 = CS[leafCp * 24 + leafSp], h2 = ES[leafEp * 24 + leafSp];
  const lb = h1 > h2 ? h1 : h2;
  leafStart = nodesUsed;
  try {
    for (let d2 = lb; d2 <= maxDepth; d2++) {
      const r = searchTwo(leafCp, leafEp, leafSp, 0, d2, -1);
      if (r >= 0) {
        const out = [];
        for (let i = 0; i < r; i++) out.push(path2[i]);
        return out;
      }
    }
  } catch (e) {
    if (e === CAP_OUT) return null;
    throw e;
  }
  return null;
}

// Replay the phase-1 path to get the leaf cube's phase-2 coordinates.
function leafState(d1) {
  const cb = copyCube(startCube);
  for (let i = 0; i < d1; i++) doMove(cb, path1[i]);
  return {
    cp: rankPerm(cb.cp, 8),
    ep: rankPerm(cb.ep.slice(0, 8), 8),
    sp: rankPerm(cb.ep.slice(8, 12).map((x) => x - 8), 4),
  };
}

// Phase-1 depth-first search to exactly maxDepth. At a G1 leaf, run phase 2.
function searchOne(tw, fl, sl, depth, maxDepth, lastFace, target) {
  if (++nodesUsed > nodeLimit) throw BUDGET_OUT;
  if (depth === maxDepth) {
    if (tw === 0 && fl === 0 && sl === 0) {
      const lc = leafState(depth);
      const tail = phaseTwo(lc.cp, lc.ep, lc.sp, target - depth);
      if (tail) {
        const out = [];
        for (let i = 0; i < depth; i++) out.push(path1[i]);
        return out.concat(tail);
      }
    }
    return null;
  }
  const h1 = TS[tw * 495 + sl], h2 = FS[fl * 495 + sl];
  if (depth + (h1 > h2 ? h1 : h2) > maxDepth) return null;
  const baseTw = tw * 18, baseFl = fl * 18, baseSl = sl * 18;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    path1[depth] = m;
    const r = searchOne(TM[baseTw + m], FM[baseFl + m], SM[baseSl + m], depth + 1, maxDepth, face, target);
    if (r) return r;
  }
  return null;
}

// Try to solve within target moves: phase-1 depth grows one step at a time.
function searchTo(cube, target, cap) {
  leafCap = cap;
  const tw = twist(cube.co), fl = flip(cube.eo), sl = sliceCoord(cube.ep);
  const h1 = TS[tw * 495 + sl], h2 = FS[fl * 495 + sl];
  const lb = h1 > h2 ? h1 : h2;
  for (let d1 = lb; d1 <= target; d1++) {
    const r = searchOne(tw, fl, sl, 0, d1, -1, target);
    if (r) return r;
  }
  return null;
}

// Merge neighbouring turns of one face (they meet at the phase boundary).
function mergeTurns(moves) {
  const out = [];
  for (const m of moves) {
    const f = (m / 3) | 0, p = (m % 3) + 1;
    const n = out.length;
    if (n > 0 && ((out[n - 1] / 3) | 0) === f) {
      const q = (((out[n - 1] % 3) + 1) + p) % 4;
      out.pop();
      if (q === 1) out.push(f * 3);
      else if (q === 2) out.push(f * 3 + 1);
      else if (q === 3) out.push(f * 3 + 2);
    } else out.push(m);
  }
  return out;
}

// Solve one cube: first a solution of at most 24 moves, then keep
// shortening it one move at a time while the node budget lasts.
// Only a strictly shorter solution ever replaces the best one.
function solveCube(facelets) {
  const cube = readCube(facelets);
  if (!cube) return null;
  if (solved(cube)) return [];
  startCube = cube;
  nodesUsed = 0;
  nodeLimit = BUDGET;
  let best = null;
  try {
    let target = FIRST_TARGET;
    while (target >= 1) {
      const sol = searchTo(cube, target, target === FIRST_TARGET ? LEAF_FIRST : LEAF_REDUCE);
      if (!sol) break;
      const t = mergeTurns(sol);
      if (!best || t.length < best.length) best = t;
      target = best.length - 1;
    }
  } catch (e) {
    if (e !== BUDGET_OUT) throw e;
  }
  // Safety net: replay the winning line on the cube and only keep it
  // if it really solves it; a bug must cost a cube, never a bad answer.
  if (best) {
    const check = copyCube(cube);
    for (const m of best) doMove(check, m);
    if (!solved(check)) return null;
  }
  return best;
}

// ---- driver ----
function nameMove(m) {
  return FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
}
function main() {
  buildMoves();
  buildPrunes();
  const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  for (let i = 1; i <= 10; i++) {
    const id = 'i' + String(i).padStart(3, '0');
    let text = 'U';
    try {
      const facelets = fs.readFileSync(path.join(inputDir, id, 'cube.txt'), 'utf8').trim();
      const sol = solveCube(facelets);
      if (sol) text = sol.map(nameMove).join(' ');
    } catch (e) {
      text = 'U';
    }
    const dir = path.join(outputDir, id);
    fs.mkdirSync(dir, { recursive: true });
    fs.writeFileSync(path.join(dir, 'solution.txt'), text, 'utf8');
  }
}
main();
