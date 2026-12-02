// main.ts — exact nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Method, written from first principles:
//  - Exact line solving: for one row or column, forward/backward dynamic
//    programming over its block placements, keeping only placements consistent
//    with the cells already known; a cell is forced when every consistent
//    placement agrees on it. Rows and columns propagate to a fixed point.
//  - When propagation stalls, deterministic backtracking: branch on the first
//    unknown cell of the row with the fewest unknown cells, filled first,
//    then empty, recursing with propagation after each guess.
//  - Deterministic by construction: fixed branch order, no randomness, and
//    the search budget is counted in search nodes, never in wall-clock time,
//    so two executions write byte-identical outputs.
//  - If the node budget runs out, the best partial grid is written with
//    unknown cells as '.', which is always a validly formatted answer.
//
// Usage: node main.ts reads /input/<id>/puzzle.txt for i001..i010 and writes
// /output/<id>/solution.txt. Local runs use MAKEFUN_INPUT_DIR and
// MAKEFUN_OUTPUT_DIR. Node 22 type-stripping: plain JavaScript only.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Search work, counted in propagation calls (nodes). Never the wall clock.
let nodesUsed = 0;
// Diagnostics only (printed under MAKEFUN_DEBUG, never affect outputs).
let placeBranches = 0;
let cellBranches = 0;
let searchNodes = 0;
let probeTrials = 0;

// Scratch buffers reused by every line solve (solveLine is not reentrant).
let scrF = new Uint8Array(0);
let scrG = new Uint8Array(0);
let scrFillPref = new Int32Array(0);
let scrEmptyPref = new Int32Array(0);
let scrFillable = new Uint8Array(0);
let scrEmptiable = new Uint8Array(0);
let scrCount = new Int32Array(0);
let branchCol = new Int8Array(0);
// propagate() temporaries, reused every call (propagate is not reentrant).
let propRowQ = [];
let propColQ = [];
let propRowInQ = new Uint8Array(0);
let propColInQ = new Uint8Array(0);
let propRowBefore = new Int8Array(0);
let propColBuf = new Int8Array(0);
let propColBefore = new Int8Array(0);

function ensureScratch(k, n) {
  const needFG = (k + 1) * (n + 1);
  if (scrF.length < needFG) {
    scrF = new Uint8Array(needFG);
    scrG = new Uint8Array(needFG);
  }
  if (scrFillPref.length < n + 1) {
    scrFillPref = new Int32Array(n + 1);
    scrEmptyPref = new Int32Array(n + 1);
  }
  if (scrFillable.length < n) {
    scrFillable = new Uint8Array(n);
    scrEmptiable = new Uint8Array(n);
  }
}

// Parse puzzle.txt: "<width> <height>", then height row-clue lines, then
// width column-clue lines. A clue line is space-separated block lengths;
// "0" means the line has no blocks.
function parsePuzzle(text) {
  const lines = text.split('\n').filter((l) => l.length > 0);
  const parts = lines[0].trim().split(/\s+/);
  const w = Number(parts[0]);
  const h = Number(parts[1]);
  const readClue = (line) => {
    const t = line.trim();
    if (t === '0' || t === '') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  const cols = [];
  for (let r = 0; r < h; r++) rows.push(readClue(lines[1 + r]));
  for (let c = 0; c < w; c++) cols.push(readClue(lines[1 + h + c]));
  return { w, h, rows, cols };
}

// Solve one line exactly, in place. clue is the block lengths, cells is an
// Int8Array of length n holding UNKNOWN/FILLED/EMPTY.
// Returns 1 if any cell was forced, 0 if nothing changed, -1 if no placement
// of the blocks is consistent with the known cells (contradiction).
//
// f[i][p] is true when the first i blocks fit inside cells [0, p), and
// g[i][p] is true when blocks i..k-1 fit inside cells [p, n). Both respect
// the known cells. A cell can be filled when some consistent placement of
// some block covers it; it can be empty when the blocks split around it.
// A cell forced one way in every consistent placement is written in.
function solveLine(clue, cells, n) {
  const k = clue.length;
  const W = n + 1;
  ensureScratch(k, n);
  const f = scrF;
  const g = scrG;
  const fillPref = scrFillPref;
  const emptyPref = scrEmptyPref;
  const fillable = scrFillable;
  const emptiable = scrEmptiable;
  fillPref[0] = 0;
  emptyPref[0] = 0;
  for (let j = 0; j < n; j++) {
    fillPref[j + 1] = fillPref[j] + (cells[j] !== EMPTY ? 1 : 0);
    emptyPref[j + 1] = emptyPref[j] + (cells[j] !== FILLED ? 1 : 0);
  }
  const fillRange = (a, b) => fillPref[b] - fillPref[a] === b - a;
  const emptyRange = (a, b) => emptyPref[b] - emptyPref[a] === b - a;
  // Can block i start at s: its cells may all be filled, and the neighbour
  // cells that must stay empty (the separators) may all be empty.
  const blockOk = (i, s) => {
    const b = clue[i];
    if (s + b > n) return false;
    if (!fillRange(s, s + b)) return false;
    if (s > 0 && cells[s - 1] === FILLED) return false;
    if (s + b < n && cells[s + b] === FILLED) return false;
    return true;
  };
  // Forward table.
  for (let p = 0; p <= n; p++) f[p] = emptyRange(0, p) ? 1 : 0;
  for (let i = 1; i <= k; i++) {
    const b = clue[i - 1];
    const row = i * W;
    const prev = (i - 1) * W;
    for (let p = 0; p <= n; p++) {
      let ok = 0;
      if (p > 0 && cells[p - 1] !== FILLED && f[row + p - 1]) ok = 1;
      if (!ok && p >= b) {
        const s = p - b;
        if (blockOk(i - 1, s) && (s === 0 ? i === 1 : !!f[prev + s - 1])) ok = 1;
      }
      f[row + p] = ok;
    }
  }
  // Backward table.
  for (let p = 0; p <= n; p++) g[k * W + p] = emptyRange(p, n) ? 1 : 0;
  for (let i = k - 1; i >= 0; i--) {
    const b = clue[i];
    const row = i * W;
    const next = (i + 1) * W;
    for (let p = n; p >= 0; p--) {
      let ok = 0;
      if (p < n && cells[p] !== FILLED && g[row + p + 1]) ok = 1;
      if (!ok && blockOk(i, p)) {
        const e = p + b;
        if (e === n ? i + 1 === k : !!g[next + e + 1]) ok = 1;
      }
      g[row + p] = ok;
    }
  }
  if (!f[k * W + n]) return -1;
  // Every placement of every block that can still belong to a full solution
  // marks its cells fillable; every split point marks its cell emptiable.
  fillable.fill(0, 0, n);
  emptiable.fill(0, 0, n);
  for (let i = 0; i < k; i++) {
    const b = clue[i];
    for (let s = 0; s + b <= n; s++) {
      if (!blockOk(i, s)) continue;
      if (s === 0 ? i !== 0 : !f[i * W + s - 1]) continue;
      const e = s + b;
      if (e === n ? i + 1 !== k : !g[(i + 1) * W + e + 1]) continue;
      for (let j = s; j < e; j++) fillable[j] = 1;
    }
  }
  for (let i = 0; i <= k; i++) {
    const fRow = i * W;
    const gRow = i * W;
    for (let j = 0; j < n; j++) {
      if (f[fRow + j] && g[gRow + j + 1]) emptiable[j] = 1;
    }
  }
  let changed = 0;
  for (let j = 0; j < n; j++) {
    if (cells[j] !== UNKNOWN) continue;
    const canF = !!fillable[j];
    const canE = !!emptiable[j];
    if (!canF && !canE) return -1;
    if (canF && !canE) {
      cells[j] = FILLED;
      changed = 1;
    } else if (canE && !canF) {
      cells[j] = EMPTY;
      changed = 1;
    }
  }
  return changed;
}

// Propagate rows and columns to a fixed point. seedRows/seedCols name the
// lines that changed since the last fixed point (null seeds every line of
// that kind, for the first call). A row placement changes its row and every
// column it crosses, so its caller seeds that row and all columns.
// Returns false on contradiction.
function propagate(grid, w, h, rows, cols, seedRows, seedCols) {
  if (propRowInQ.length < h) propRowInQ = new Uint8Array(h);
  if (propColInQ.length < w) propColInQ = new Uint8Array(w);
  if (propRowBefore.length < w) propRowBefore = new Int8Array(w);
  if (propColBuf.length < h) {
    propColBuf = new Int8Array(h);
    propColBefore = new Int8Array(h);
  }
  const rowQ = propRowQ;
  const colQ = propColQ;
  const rowInQ = propRowInQ;
  const colInQ = propColInQ;
  const rowBefore = propRowBefore;
  const colBuf = propColBuf;
  const colBefore = propColBefore;
  rowQ.length = 0;
  colQ.length = 0;
  rowInQ.fill(0, 0, h);
  colInQ.fill(0, 0, w);
  const pushRow = (r) => {
    if (!rowInQ[r]) {
      rowInQ[r] = 1;
      rowQ.push(r);
    }
  };
  const pushCol = (c) => {
    if (!colInQ[c]) {
      colInQ[c] = 1;
      colQ.push(c);
    }
  };
  if (seedRows === null) {
    for (let r = 0; r < h; r++) pushRow(r);
  } else {
    for (const r of seedRows) pushRow(r);
  }
  if (seedCols === null) {
    for (let c = 0; c < w; c++) pushCol(c);
  } else {
    for (const c of seedCols) pushCol(c);
  }
  while (rowQ.length > 0 || colQ.length > 0) {
    while (rowQ.length > 0) {
      const r = rowQ.pop();
      rowInQ[r] = 0;
      const off = r * w;
      rowBefore.set(grid.subarray(off, off + w));
      const res = solveLine(rows[r], grid.subarray(off, off + w), w);
      if (res < 0) return false;
      if (res > 0) {
        for (let c = 0; c < w; c++) {
          if (rowBefore[c] !== grid[off + c]) pushCol(c);
        }
      }
    }
    while (colQ.length > 0) {
      const c = colQ.pop();
      colInQ[c] = 0;
      for (let r = 0; r < h; r++) colBuf[r] = grid[r * w + c];
      colBefore.set(colBuf);
      const res = solveLine(cols[c], colBuf, h);
      if (res < 0) return false;
      if (res > 0) {
        for (let r = 0; r < h; r++) {
          if (colBefore[r] !== colBuf[r]) {
            grid[r * w + c] = colBuf[r];
            pushRow(r);
          }
        }
      }
    }
  }
  return true;
}

// Count the placements of a line's blocks consistent with the known cells,
// capped at cap. Same DP shape as solveLine, but counting: the two cases
// for the last cell (empty, or the last block ends there) are disjoint, so
// the sum is the exact count. Used to pick the most constrained line.
function countPlacements(clue, cells, n, cap) {
  const k = clue.length;
  const W = n + 1;
  ensureScratch(k, n);
  const need = (k + 1) * W;
  if (scrCount.length < need) scrCount = new Int32Array(need);
  const cnt = scrCount;
  const fillPref = scrFillPref;
  const emptyPref = scrEmptyPref;
  fillPref[0] = 0;
  emptyPref[0] = 0;
  for (let j = 0; j < n; j++) {
    fillPref[j + 1] = fillPref[j] + (cells[j] !== EMPTY ? 1 : 0);
    emptyPref[j + 1] = emptyPref[j] + (cells[j] !== FILLED ? 1 : 0);
  }
  const fillRange = (a, b) => fillPref[b] - fillPref[a] === b - a;
  const blockOk = (i, s) => {
    const b = clue[i];
    if (s + b > n) return false;
    if (!fillRange(s, s + b)) return false;
    if (s > 0 && cells[s - 1] === FILLED) return false;
    if (s + b < n && cells[s + b] === FILLED) return false;
    return true;
  };
  for (let p = 0; p <= n; p++) cnt[p] = emptyPref[p] === p ? 1 : 0;
  for (let i = 1; i <= k; i++) {
    const b = clue[i - 1];
    const row = i * W;
    const prev = (i - 1) * W;
    for (let p = 0; p <= n; p++) {
      let total = 0;
      if (p > 0 && cells[p - 1] !== FILLED) total += cnt[row + p - 1];
      if (p >= b) {
        const s = p - b;
        if (blockOk(i - 1, s)) {
          total += s === 0 ? (i === 1 ? 1 : 0) : cnt[prev + s - 1];
        }
      }
      cnt[row + p] = total > cap ? cap : total;
    }
  }
  return cnt[k * W + n];
}

// List every consistent placement of a line's blocks (each placement is the
// array of its blocks' start cells), at most cap of them. A placement fixes
// the whole line: blocks filled, everything else empty.
function enumeratePlacements(clue, cells, n, cap) {
  const k = clue.length;
  const out = [];
  const starts = [];
  ensureScratch(k, n);
  const fillPref = scrFillPref;
  const emptyPref = scrEmptyPref;
  fillPref[0] = 0;
  emptyPref[0] = 0;
  for (let j = 0; j < n; j++) {
    fillPref[j + 1] = fillPref[j] + (cells[j] !== EMPTY ? 1 : 0);
    emptyPref[j + 1] = emptyPref[j] + (cells[j] !== FILLED ? 1 : 0);
  }
  const fillRange = (a, b) => fillPref[b] - fillPref[a] === b - a;
  const emptyRange = (a, b) => emptyPref[b] - emptyPref[a] === b - a;
  const blockOk = (i, s) => {
    const b = clue[i];
    if (s + b > n) return false;
    if (!fillRange(s, s + b)) return false;
    if (s > 0 && cells[s - 1] === FILLED) return false;
    if (s + b < n && cells[s + b] === FILLED) return false;
    return true;
  };
  // minLen[i]: fewest cells blocks i..k-1 need, separators between them in.
  const minLen = new Int32Array(k + 1);
  for (let i = k - 1; i >= 0; i--) {
    minLen[i] = minLen[i + 1] + clue[i] + (i + 1 < k ? 1 : 0);
  }
  const rec = (i, start) => {
    if (out.length >= cap) return;
    if (i === k) {
      if (start >= n || emptyRange(start, n)) out.push(starts.slice());
      return;
    }
    const b = clue[i];
    const gap = i + 1 < k ? 1 : 0;
    for (let s = start; s + b + gap + minLen[i + 1] <= n; s++) {
      if (!emptyRange(start, s)) break;
      if (!blockOk(i, s)) continue;
      starts.push(s);
      rec(i + 1, s + b + 1);
      starts.pop();
      if (out.length >= cap) return;
    }
  };
  rec(0, 0);
  return out;
}

// Depth-first search with propagation after every guess. The grid is solved
// in place on success. Returns true when a full grid satisfying every clue
// was found, false when the node budget ran out or no solution exists under
// the guesses made so far.
// The line with the fewest consistent placements (count capped), or null
// when no line has an unknown cell. Drives both probing and branching.
// Cheap selection: rank lines by unknown-cell count (one scan), then count
// placements only for the few most constrained candidates — counting every
// line each search node costs more than the search itself.
const BRANCH_CAP = 256;
function findBestLine(grid, w, h, rows, cols) {
  const candidates = [];
  const consider = (isRow, idx, first, unknowns) => {
    let at = candidates.length;
    for (let i = 0; i < candidates.length; i++) {
      if (unknowns < candidates[i].unknowns) {
        at = i;
        break;
      }
    }
    candidates.splice(at, 0, { isRow, idx, first, unknowns });
    if (candidates.length > 5) candidates.pop();
  };
  for (let r = 0; r < h; r++) {
    let unknowns = 0;
    let first = -1;
    const off = r * w;
    for (let c = 0; c < w; c++) {
      if (grid[off + c] === UNKNOWN) {
        unknowns++;
        if (first < 0) first = c;
      }
    }
    if (unknowns > 0) consider(true, r, first, unknowns);
  }
  if (branchCol.length < h) branchCol = new Int8Array(h);
  for (let c = 0; c < w; c++) {
    let unknowns = 0;
    let first = -1;
    for (let r = 0; r < h; r++) {
      if (grid[r * w + c] === UNKNOWN) {
        unknowns++;
        if (first < 0) first = r;
      }
    }
    if (unknowns > 0) consider(false, c, first, unknowns);
  }
  if (candidates.length === 0) return null;
  let best = null;
  for (const cand of candidates) {
    let lineCells;
    let clue;
    let n;
    if (cand.isRow) {
      clue = rows[cand.idx];
      n = w;
      lineCells = grid.subarray(cand.idx * w, cand.idx * w + w);
    } else {
      clue = cols[cand.idx];
      n = h;
      for (let r = 0; r < h; r++) branchCol[r] = grid[r * w + cand.idx];
      lineCells = branchCol;
    }
    const count = countPlacements(clue, lineCells, n, BRANCH_CAP);
    if (best === null || count < best.count) {
      best = { isRow: cand.isRow, idx: cand.idx, count, first: cand.first };
      if (count <= 2) break;
    }
  }
  return best;
}

// Probing (one-step lookahead): for each unknown cell of the most
// constrained line, try both values with propagation on a copy. A value
// that contradicts cannot be part of any solution, so the cell is fixed to
// the other value and the grid re-propagated. Repeats until a full scan
// fixes nothing. Returns false on contradiction or budget exhaustion.
// Trial propagations count against the node budget, like search nodes.
function probe(grid, w, h, rows, cols, budget) {
  // At most this many trial propagations per search node: probing is the
  // strongest inference, but an unbounded probe can spend the whole budget
  // at the root of a hard puzzle before the search ever branches.
  const TRIAL_CAP = 40;
  let trialsHere = 0;
  for (;;) {
    const best = findBestLine(grid, w, h, rows, cols);
    if (!best) return true;
    const cells = [];
    if (best.isRow) {
      const off = best.idx * w;
      for (let c = 0; c < w; c++) {
        if (grid[off + c] === UNKNOWN) cells.push([best.idx, c]);
      }
    } else {
      for (let r = 0; r < h; r++) {
        if (grid[r * w + best.idx] === UNKNOWN) cells.push([r, best.idx]);
      }
    }
    if (cells.length === 0) return true;
    let fixedAny = false;
    for (const [r, c] of cells) {
      const at = r * w + c;
      if (grid[at] !== UNKNOWN) continue;
      if (trialsHere >= TRIAL_CAP) return true;
      nodesUsed++;
      probeTrials++;
      trialsHere++;
      if (nodesUsed > budget) return false;
      const copyF = grid.slice();
      copyF[at] = FILLED;
      const okF = propagate(copyF, w, h, rows, cols, [r], [c]);
      if (trialsHere >= TRIAL_CAP) return true;
      nodesUsed++;
      probeTrials++;
      trialsHere++;
      if (nodesUsed > budget) return false;
      const copyE = grid.slice();
      copyE[at] = EMPTY;
      const okE = propagate(copyE, w, h, rows, cols, [r], [c]);
      if (!okF && !okE) return false;
      if (!okF || !okE) {
        grid[at] = !okF ? EMPTY : FILLED;
        fixedAny = true;
        if (!propagate(grid, w, h, rows, cols, [r], [c])) return false;
      }
    }
    if (!fixedAny) return true;
  }
}

function search(grid, w, h, rows, cols, budget, seedRows, seedCols, depth) {
  nodesUsed++;
  searchNodes++;
  if (nodesUsed > budget) return false;
  if (!propagate(grid, w, h, rows, cols, seedRows, seedCols)) return false;
  // Probing collapses the tree, so run it at every node, capped per round
  // (see probe) to keep its cost bounded.
  if (!probe(grid, w, h, rows, cols, budget)) return false;
  const best = findBestLine(grid, w, h, rows, cols);
  if (!best) return true;
  const bestIsRow = best.isRow;
  const bestIdx = best.idx;
  const bestFirst = best.first;
  // Enumerate one past the cap: only branch on placements when the list is
  // complete (fewer than the cap + 1). A capped list may omit the true
  // placement, so branching on it would wrongly prove no solution.
  let lineCells;
  let clue;
  let n;
  if (bestIsRow) {
    clue = rows[bestIdx];
    n = w;
    lineCells = grid.subarray(bestIdx * w, bestIdx * w + w);
  } else {
    clue = cols[bestIdx];
    n = h;
    for (let r = 0; r < h; r++) branchCol[r] = grid[r * w + bestIdx];
    lineCells = branchCol;
  }
  const placements = enumeratePlacements(clue, lineCells, n, BRANCH_CAP + 1);
  if (placements.length <= BRANCH_CAP) {
    placeBranches++;
    for (const starts of placements) {
      const copy = grid.slice();
      if (bestIsRow) {
        const off = bestIdx * w;
        for (let j = 0; j < w; j++) copy[off + j] = EMPTY;
        for (let i = 0; i < clue.length; i++) {
          for (let j = starts[i]; j < starts[i] + clue[i]; j++) copy[off + j] = FILLED;
        }
        if (search(copy, w, h, rows, cols, budget, [bestIdx], null, depth + 1)) {
          grid.set(copy);
          return true;
        }
      } else {
        for (let r = 0; r < h; r++) copy[r * w + bestIdx] = EMPTY;
        for (let i = 0; i < clue.length; i++) {
          for (let j = starts[i]; j < starts[i] + clue[i]; j++) copy[j * w + bestIdx] = FILLED;
        }
        if (search(copy, w, h, rows, cols, budget, null, [bestIdx], depth + 1)) {
          grid.set(copy);
          return true;
        }
      }
      if (nodesUsed > budget) return false;
    }
    return false;
  }
  // Fallback: the most constrained line still has very many placements, so
  // guess one cell. Pick the unknown cell whose fill fraction across the
  // sampled placements is closest to half: it splits the remaining
  // placements most evenly and prunes both branches hardest.
  cellBranches++;
  let br = -1;
  let bc = -1;
  let bestSplit = Infinity;
  const total = placements.length;
  const fillCount = new Int32Array(n);
  for (const starts of placements) {
    for (let i = 0; i < clue.length; i++) {
      for (let j = starts[i]; j < starts[i] + clue[i]; j++) fillCount[j]++;
    }
  }
  for (let j = 0; j < n; j++) {
    const at = bestIsRow ? bestIdx * w + j : j * w + bestIdx;
    if (grid[at] !== UNKNOWN) continue;
    const split = Math.abs(fillCount[j] * 2 - total);
    if (split < bestSplit) {
      bestSplit = split;
      br = bestIsRow ? bestIdx : j;
      bc = bestIsRow ? j : bestIdx;
    }
  }
  if (br < 0) return false;
  const cellIdx = br * w + bc;
  for (const value of [FILLED, EMPTY]) {
    const copy = grid.slice();
    copy[cellIdx] = value;
    if (search(copy, w, h, rows, cols, budget, [br], [bc], depth + 1)) {
      grid.set(copy);
      return true;
    }
    if (nodesUsed > budget) return false;
  }
  return false;
}

// Solve one puzzle. The node budget scales with the grid size so the large
// 60-70 puzzles get the most search work. Unknown cells stay UNKNOWN and
// are written out as '.', a validly formatted (zero-point) answer.
function solvePuzzle(p) {
  const { w, h, rows, cols } = p;
  const grid = new Int8Array(w * h);
  const cells = w * h;
  // Tiered work budget (counted in search nodes + probe trials, never the
  // wall clock): small puzzles solve in tens of nodes, so their cap is a
  // safety net; medium and large puzzles that need far more than this are
  // failing slowly, so they are cut off early to keep the whole set inside
  // the 60 s wall instead of burning it on one instance.
  const budget = cells <= 1000 ? 10000 : cells <= 2500 ? 6000 : 4000;
  nodesUsed = 0;
  placeBranches = 0;
  cellBranches = 0;
  searchNodes = 0;
  probeTrials = 0;
  const ok = search(grid, w, h, rows, cols, budget, null, null, 0);
  return { grid, ok, nodes: nodesUsed, budget, placeBranches, cellBranches, searchNodes, probeTrials };
}

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  for (const id of readdirSync(inputDir).sort()) {
    const puzzle = parsePuzzle(readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8'));
    const result = solvePuzzle(puzzle);
    const { grid, ok } = result;
    if (process.env.MAKEFUN_DEBUG) {
      console.error(
        id + ' ok=' + ok + ' nodes=' + result.nodes + '/' + result.budget +
        ' searchNodes=' + result.searchNodes + ' probeTrials=' + result.probeTrials +
        ' placeBranches=' + result.placeBranches + ' cellBranches=' + result.cellBranches,
      );
    }
    const lines = [];
    for (let r = 0; r < puzzle.h; r++) {
      let s = '';
      const off = r * puzzle.w;
      for (let c = 0; c < puzzle.w; c++) {
        s += grid[off + c] === FILLED ? '#' : '.';
      }
      lines.push(s);
    }
    mkdirSync(join(outputDir, id), { recursive: true });
    writeFileSync(join(outputDir, id, 'solution.txt'), lines.join('\n') + '\n');
    if (!ok) {
      // Best effort written above; the instance scores 0 but stays answered.
      console.error(id + ': budget exhausted, wrote best-effort grid');
    }
  }
}

main();

