// Nonogram solver — written from scratch for make.fun's nonogram-solver-01.
// Reads /input/<id>/puzzle.txt (or $MAKEFUN_INPUT_DIR), writes
// /output/<id>/solution.txt (or $MAKEFUN_OUTPUT_DIR) for every instance.
//
// Method: exact line solving by forward/backward placement DP, constraint
// propagation to a fixed point, single-cell probing, and depth-first search
// that branches on the placements of the most constrained line (falling back
// to branching on one cell). Everything is budgeted by counted work, never by
// the wall clock, so two runs on the same input produce byte-identical output.
//
// No dependencies, no network, no clock reads, no randomness.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Work budget: counted in line solves. Deterministic across runs.
// The whole set has one 60 s wall budget on 1 CPU; these counts keep a local
// run far inside it while leaving the search room to finish hard puzzles.
// ---------------------------------------------------------------------------
let work = 0;
let workLimit = 0;

function outOfWork() {
  return work > workLimit;
}

// ---------------------------------------------------------------------------
// Puzzle parsing
// ---------------------------------------------------------------------------
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

// ---------------------------------------------------------------------------
// Exact line solving.
//
// solveLine(line, clue, out): every placement of the blocks consistent with
// the known cells is considered (via forward/backward reachability DP). Cells
// that are filled in every placement become FILLED, cells empty in every
// placement become EMPTY, the rest stay UNKNOWN. Returns false on
// contradiction (no placement fits). Known cells are passed through.
// ---------------------------------------------------------------------------
// Scratch buffers for solveLine, reused across calls (solveLine is never
// re-entered). Avoids per-call allocation, which dominates the run time.
let scrL = 0;
let scrK = 0;
let scrPreEmpty = new Int32Array(0);
let scrPreFilled = new Int32Array(0);
let scrFwd = new Uint8Array(0);
let scrBwd = new Uint8Array(0);
let scrCanEmpty = new Uint8Array(0);
let scrFillMark = new Int32Array(0);

function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  const W = L + 1;
  if (L > scrL || k > scrK) {
    scrL = Math.max(scrL, L);
    scrK = Math.max(scrK, k);
    const n = (scrK + 1) * (scrL + 1);
    scrPreEmpty = new Int32Array(scrL + 1);
    scrPreFilled = new Int32Array(scrL + 1);
    scrFwd = new Uint8Array(n);
    scrBwd = new Uint8Array(n);
    scrCanEmpty = new Uint8Array(scrL);
    scrFillMark = new Int32Array(scrL + 1);
  }
  const preEmpty = scrPreEmpty;
  const preFilled = scrPreFilled;
  const fwd = scrFwd;
  const bwd = scrBwd;
  const canEmpty = scrCanEmpty;
  const fillMark = scrFillMark;
  // The DP loops below never write fwd[j][0] (j >= 1) or bwd[j][L] (j < k);
  // a fresh array used to zero them — with reused scratch, clear them here.
  for (let j = 1; j <= k; j++) fwd[j * W] = 0;
  for (let j = 0; j < k; j++) bwd[j * W + L] = 0;
  for (let i = 0; i < L; i++) {
    preEmpty[i + 1] = preEmpty[i] + (line[i] === EMPTY ? 1 : 0);
    preFilled[i + 1] = preFilled[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => preEmpty[b] - preEmpty[a] === 0;
  const noFilled = (a, b) => preFilled[b] - preFilled[a] === 0;

  // fwd[j * W + i]: blocks 0..j-1 can be placed inside [0, i).
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
      if (!ok) {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
        }
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W + L] !== 1) return false;

  // bwd[j * W + i]: blocks j..k-1 can be placed inside [i, L).
  for (let i = 0; i <= L; i++) bwd[k * W + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
      if (!ok) {
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
        }
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }

  // canEmpty[c]: some placement leaves c empty.
  // fillMark: difference array over placements, marking cells some placement fills.
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    canEmpty[c] = 0;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] === 1 && bwd[j * W + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  fillMark.fill(0, 0, W);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    const prev = j * W;
    const next = (j + 1) * W;
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W + e] === 1 : e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    if (line[c] !== UNKNOWN) {
      out[c] = line[c];
      continue;
    }
    const canFill = run > 0;
    const canEmp = canEmpty[c] === 1;
    if (!canFill && !canEmp) return false;
    out[c] = canFill && canEmp ? UNKNOWN : canFill ? FILLED : EMPTY;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Propagation to a fixed point over the whole grid.
// Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
// Only lines flagged dirty are re-solved; setting a cell dirties its cross line.
// ---------------------------------------------------------------------------
let propRowBuf = new Int8Array(0);
let propRowOut = new Int8Array(0);
let propColBuf = new Int8Array(0);
let propColOut = new Int8Array(0);

function propagate(puz, grid, rowDirty, colDirty) {
  const W = puz.width;
  const H = puz.height;
  if (propRowBuf.length < W) {
    propRowBuf = new Int8Array(W);
    propRowOut = new Int8Array(W);
  }
  if (propColBuf.length < H) {
    propColBuf = new Int8Array(H);
    propColOut = new Int8Array(H);
  }
  const rowBuf = propRowBuf.subarray(0, W);
  const rowOut = propRowOut.subarray(0, W);
  const colBuf = propColBuf.subarray(0, H);
  const colOut = propColOut.subarray(0, H);
  for (;;) {
    let moved = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) {
        // Fully known but dirtied: verify it against its clue now, so a
        // wrong line prunes this branch instead of lingering to the end.
        if (!lineMatches(rowBuf, puz.rows[y])) return 'contradiction';
        continue;
      }
      if (++work > workLimit) return 'budget';
      if (!solveLine(rowBuf, puz.rows[y], rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          moved = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) {
        if (!lineMatches(colBuf, puz.cols[x])) return 'contradiction';
        continue;
      }
      if (++work > workLimit) return 'budget';
      if (!solveLine(colBuf, puz.cols[x], colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          moved = true;
        }
      }
    }
    if (!moved) break;
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(puz, grid) ? 'solved' : 'contradiction';
}

function allDirty(puz) {
  return {
    rows: new Uint8Array(puz.height).fill(1),
    cols: new Uint8Array(puz.width).fill(1),
  };
}

/** Whether a fully known line (FILLED/EMPTY cells) matches its clue. */
function lineMatches(line, clue) {
  let bi = 0;
  let run = 0;
  for (let i = 0; i < line.length; i++) {
    if (line[i] === FILLED) run++;
    else if (run > 0) {
      if (bi >= clue.length || clue[bi] !== run) return false;
      bi++;
      run = 0;
    }
  }
  if (run > 0) {
    if (bi >= clue.length || clue[bi] !== run) return false;
    bi++;
  }
  return bi === clue.length;
}

function verify(puz, grid) {
  const W = puz.width;
  const H = puz.height;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  const clueOf = (cells) => {
    const out = [];
    let r = 0;
    for (const c of cells) {
      if (c === FILLED) r++;
      else if (r > 0) {
        out.push(r);
        r = 0;
      }
    }
    if (r > 0) out.push(r);
    return out;
  };
  for (let y = 0; y < H; y++) {
    if (!same(clueOf(grid.subarray(y * W, (y + 1) * W)), puz.rows[y])) return false;
  }
  const col = new Int8Array(H);
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!same(clueOf(col), puz.cols[x])) return false;
  }
  return true;
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// ---------------------------------------------------------------------------
// Placement enumeration for one line (cells + clue), capped at `cap`.
// Returns { placements: Int8Array[] (0/1 per cell: 0 empty, 1 filled), total }
// where total is the true count when <= cap, else cap+1 (meaning "more").
// Aborts early (total = cap+1) when the enumeration itself runs too long.
function enumeratePlacements(line, clue, cap) {
  const L = line.length;
  const k = clue.length;
  const placements = [];
  let total = 0;
  let steps = 0;
  const STEP_CAP = 20000;
  const cur = new Int8Array(L); // 1 filled, 0 empty-so-far
  function rec(j, pos) {
    if (total > cap || steps > STEP_CAP) return;
    if (j === k) {
      for (let i = pos; i < L; i++) if (line[i] === FILLED) return;
      total++;
      if (total <= cap) placements.push(cur.slice());
      return;
    }
    const len = clue[j];
    let minTail = 0;
    for (let t = j + 1; t < k; t++) minTail += clue[t] + 1;
    const last = L - len - minTail;
    for (let s = pos; s <= last; s++) {
      if (++steps > STEP_CAP) return;
      let ok = true;
      for (let i = pos; i < s; i++) if (line[i] === FILLED) { ok = false; break; }
      if (!ok) break; // further starts only push the filled cell further right: still blocked
      for (let i = s; i < s + len; i++) if (line[i] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      if (j < k - 1 && line[s + len] === FILLED) continue;
      for (let i = s; i < s + len; i++) cur[i] = 1;
      rec(j + 1, s + len + 1);
      for (let i = s; i < s + len; i++) cur[i] = 0;
      if (total > cap || steps > STEP_CAP) return;
    }
  }
  rec(0, 0);
  return { placements, total };
}

// Pick the branching line: the row/column with the fewest unknown cells.
// Its placements are enumerated (capped); the caller branches on placements
// when there are few, else on a single cell of that line.
const PLACE_CAP = 12;

function pickBranch(puz, grid) {
  const W = puz.width;
  const H = puz.height;
  let bestIsRow = true;
  let bestIdx = -1;
  let bestUnknowns = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
    if (n > 0 && n < bestUnknowns) {
      bestUnknowns = n;
      bestIsRow = true;
      bestIdx = y;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
    if (n > 0 && n < bestUnknowns) {
      bestUnknowns = n;
      bestIsRow = false;
      bestIdx = x;
    }
  }
  if (bestIdx < 0) return null;
  const len = bestIsRow ? W : H;
  const cells = new Int8Array(len);
  if (bestIsRow) {
    for (let x = 0; x < W; x++) cells[x] = grid[bestIdx * W + x];
  } else {
    for (let y = 0; y < H; y++) cells[y] = grid[y * W + bestIdx];
  }
  const clue = bestIsRow ? puz.rows[bestIdx] : puz.cols[bestIdx];
  const { placements, total } = enumeratePlacements(cells, clue, PLACE_CAP);
  return { isRow: bestIsRow, idx: bestIdx, placements, total, unknowns: bestUnknowns };
}

// ---------------------------------------------------------------------------
// Probing: try each unknown cell both ways (bounded work). A value that
// contradicts is ruled out; cells both trials agree on are fixed. Also
// returns 'solved' when a trial solves the puzzle.
// Runs at most `maxCells` cell trials per call.
// ---------------------------------------------------------------------------
function probeImpl(puz, grid, maxCells) {
  const W = puz.width;
  let tried = 0;
  for (let round = 0; round < 10; round++) {
    let moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (tried >= maxCells || outOfWork()) return 'budget';
      tried++;
      const grids = [];
      const statuses = [];
      for (const v of [FILLED, EMPTY]) {
        const g = grid.slice();
        g[cell] = v;
        const d = allDirty(puz);
        const st = propagate(puz, g, d.rows, d.cols);
        if (st === 'budget') return 'budget';
        grids.push(g);
        statuses.push(st);
      }
      if (statuses[0] === 'solved' || statuses[1] === 'solved') {
        grid.set(statuses[0] === 'solved' ? grids[0] : grids[1]);
        return 'solved';
      }
      if (statuses[0] === 'contradiction' && statuses[1] === 'contradiction') {
        return 'contradiction';
      }
      if (statuses[0] === 'contradiction' || statuses[1] === 'contradiction') {
        const survivor = statuses[0] === 'contradiction' ? grids[1] : grids[0];
        grid.set(survivor);
        moved = true;
        continue;
      }
      // Both trials consistent: fix every cell they agree on.
      let changed = false;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && grids[0][i] !== UNKNOWN && grids[0][i] === grids[1][i]) {
          grid[i] = grids[0][i];
          changed = true;
        }
      }
      if (changed) {
        const d = allDirty(puz);
        const st = propagate(puz, grid, d.rows, d.cols);
        if (st === 'budget') return 'budget';
        if (st === 'solved') return 'solved';
        if (st === 'contradiction') return 'contradiction';
        moved = true;
      }
    }
    if (!moved) break;
  }
  return 'stuck';
}

// ---------------------------------------------------------------------------
// Depth-first search.
// ---------------------------------------------------------------------------
function dfs(puz, grid, depth, rowDirty, colDirty) {
  if (outOfWork()) return 'budget';
  let st = propagate(puz, grid, rowDirty, colDirty);
  if (st === 'solved') return 'solved';
  if (st === 'contradiction' || st === 'budget') return st;
  if (countUnknown(grid) === 0) return verify(puz, grid) ? 'solved' : 'contradiction';
  // Probe only when few cells are left: each probe trial costs a full
  // propagation, and on wide-open random grids single-cell trials almost
  // never bite — probing there just burns the budget the search needs.
  if (depth === 0 && countUnknown(grid) <= 250) {
    st = probeImpl(puz, grid, 200);
    if (st === 'solved') return 'solved';
    if (st === 'contradiction' || st === 'budget') return st;
    const d2 = allDirty(puz);
    st = propagate(puz, grid, d2.rows, d2.cols);
    if (st === 'solved') return 'solved';
    if (st === 'contradiction' || st === 'budget') return st;
  }

  const branch = pickBranch(puz, grid);
  if (!branch) return 'contradiction';
  const W = puz.width;
  const H = puz.height;
  if (branch.total <= PLACE_CAP && branch.total > 0) {
    // Branch on whole-line placements. Only the cross lines of cells the
    // placement changes are dirty in the child.
    for (const p of branch.placements) {
      const g = grid.slice();
      const rd = new Uint8Array(H);
      const cd = new Uint8Array(W);
      if (branch.isRow) {
        for (let x = 0; x < W; x++) {
          const v = p[x] === 1 ? FILLED : EMPTY;
          if (g[branch.idx * W + x] !== v) {
            g[branch.idx * W + x] = v;
            cd[x] = 1;
          }
        }
      } else {
        for (let y = 0; y < H; y++) {
          const v = p[y] === 1 ? FILLED : EMPTY;
          if (g[y * W + branch.idx] !== v) {
            g[y * W + branch.idx] = v;
            rd[y] = 1;
          }
        }
      }
      const r = dfs(puz, g, depth + 1, rd, cd);
      if (r === 'solved') {
        grid.set(g);
        return 'solved';
      }
      if (r === 'budget') return 'budget';
    }
    return 'contradiction';
  }
  if (branch.total === 0) return 'contradiction';
  // Too many placements: branch on a single unknown cell of that line.
  let cell = -1;
  if (branch.isRow) {
    for (let x = 0; x < W; x++) {
      if (grid[branch.idx * W + x] === UNKNOWN) { cell = branch.idx * W + x; break; }
    }
  } else {
    for (let y = 0; y < H; y++) {
      if (grid[y * W + branch.idx] === UNKNOWN) { cell = y * W + branch.idx; break; }
    }
  }
  if (cell < 0) return 'contradiction';
  const cy = (cell / W) | 0;
  const cx = cell % W;
  for (const v of [FILLED, EMPTY]) {
    const g = grid.slice();
    g[cell] = v;
    const rd = new Uint8Array(H);
    const cd = new Uint8Array(W);
    rd[cy] = 1;
    cd[cx] = 1;
    const r = dfs(puz, g, depth + 1, rd, cd);
    if (r === 'solved') {
      grid.set(g);
      return 'solved';
    }
    if (r === 'budget') return 'budget';
  }
  return 'contradiction';
}

function solvePuzzle(puz, budget) {
  const startWork = work;
  workLimit = startWork + budget;
  const grid = new Int8Array(puz.width * puz.height);
  const d = allDirty(puz);
  const r = dfs(puz, grid, 0, d.rows, d.cols);
  return { grid, solved: r === 'solved', status: r, workUsed: work - startWork };
}

// ---------------------------------------------------------------------------
// Driver: one run over the whole set.
// ---------------------------------------------------------------------------
function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  // Per-puzzle work budgets (line solves). Small puzzles are cheap; the four
  // 60-70 puzzles get the most. The sum is sized so a local run stays well
  // inside the 60 s wall on 1 CPU; work-counting keeps it deterministic.
  const TOTAL_WORK = Number(process.env.NONO_TOTAL_WORK ?? 600000);
  let remaining = TOTAL_WORK;
  for (const id of ids) {
    const text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
    const puz = parsePuzzle(text);
    const cells = puz.width * puz.height;
    // Budget share by size, capped per puzzle so the last puzzles still get
    // a share; at least enough for the small ones.
    let budget = Math.min(remaining, Math.max(20000, Math.min(120000, Math.round((cells / 4900) * 220000))));
    if (ids.indexOf(id) === ids.length - 1) budget = remaining;
    const { grid, solved, status, workUsed } = solvePuzzle(puz, budget);
    remaining = Math.max(0, TOTAL_WORK - work);
    if (process.env.NONO_DEBUG) {
      console.error(
        id, puz.width + 'x' + puz.height, 'solved=' + solved, 'status=' + status,
        'work=' + workUsed, 'unknown=' + countUnknown(grid), 'totalWork=' + work,
      );
    }
    const lines = [];
    for (let y = 0; y < puz.height; y++) {
      let s = '';
      for (let x = 0; x < puz.width; x++) s += grid[y * puz.width + x] === FILLED ? '#' : '.';
      lines.push(s);
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
  }
}

main();
