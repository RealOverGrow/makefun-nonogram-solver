# makefun-nonogram-solver

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/RealOverGrow/makefun-nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/RealOverGrow/makefun-nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

An exact nonogram solver written from first principles for make.fun's
"Build the best nonogram solver, 2 December 2026" bounty.

## How it works

`main.ts` reads every `puzzle.txt` in the input directory and writes a
`solution.txt` grid for each one. The solver combines three ideas:

- **Exact line solving.** For one row or column, forward/backward dynamic
  programming over its block placements keeps only placements consistent
  with the cells already known; a cell is forced when every consistent
  placement agrees on it. Rows and columns propagate to a fixed point.
- **Probing.** For each unknown cell of the most constrained line, both
  values are tried with propagation; a value that contradicts cannot be
  part of any solution, so the cell is fixed to the other value.
- **Deterministic backtracking.** When propagation and probing stall, the
  solver branches on the line with the fewest consistent placements,
  trying each placement in turn, or on the single cell that splits the
  placements most evenly. The search budget is counted in search nodes,
  never in wall-clock time, so two executions write byte-identical
  outputs.

## Layout

- `main.ts` — the whole solver, plain JavaScript in a `.ts` file (Node 22
  type-stripping, no dependencies, no network).
- `LICENSE` — MIT.

## Run it

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## Limits

The program answers the whole set in one run, inside the 60-second wall
budget, on 1 CPU and 512 MB. If the node budget runs out on an instance,
it still writes a validly formatted grid (unknown cells as `.`), so the
instance stays answered even when it scores 0.
