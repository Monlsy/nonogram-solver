# Nonogram Solver

A fast, deterministic nonogram (paint-by-numbers) solver written from scratch
in dependency-free TypeScript, built for make.fun's
"Build the best nonogram solver, 2 December 2026" bounty.

## How it works

- **Exact line solving** by forward/backward placement DP: every placement of
  a line's blocks consistent with the known cells is considered; cells that
  agree in all placements are fixed.
- **Constraint propagation** to a fixed point over rows and columns, with
  incremental dirty-line tracking so a search node only re-solves the lines
  its branch touched.
- **Single-cell probing** when few cells are left: a value whose trial
  contradicts is ruled out; cells both trials agree on are fixed.
- **Depth-first search** branching on the placements of the most constrained
  line (falling back to a single cell when a line has too many placements).

Everything is budgeted by counted work, never by the wall clock, so two runs
on the same input produce byte-identical output. No dependencies, no network,
no clock reads, no randomness.

## Run

```sh
node main.ts
```

Reads `/input/<id>/puzzle.txt` (or `$MAKEFUN_INPUT_DIR`) and writes
`/output/<id>/solution.txt` (or `$MAKEFUN_OUTPUT_DIR`) for every instance:
one line per row of `#` (filled) and `.` (empty).

## Practice score

On the kit's practice set: **500,000 / 1,000,000** (5 of 10 puzzles solved),
against the house baseline line-guess 1.0.0's 200,000.

## License

MIT.
