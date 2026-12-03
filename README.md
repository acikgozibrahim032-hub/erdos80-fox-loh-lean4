# Erdős Problem #80 — Lean 4 Formalization (Fox–Loh 2012)

[![Lean 4 Verification CI](https://github.com/acikgozibrahim032-hub/erdos80-fox-loh-lean4/actions/workflows/ci.yml/badge.svg)](https://github.com/acikgozibrahim032-hub/erdos80-fox-loh-lean4/actions/workflows/ci.yml)

Standalone, kernel-checked Lean 4 / Mathlib formalization disproving the polynomial lower-bound conjecture of **Erdős Problem #80** (`Erdos80.erdos_80`, pinned to `google-deepmind/formal-conjectures@6a786f997e18e8f095762a2830d191b7e25e505e`).

## Highlights
- **Main Result:** Completely derandomized, measure-free tripartite lattice construction adapted from Fox–Loh (*Combinatorica* 2012, arXiv:1106.0290) and Alon's rounded-midpoint remark at edge density `c = 1/20`, proving `f_{1/20}(3 * r^(2r^4)) <= 1536^(2r^4) <= N^epsilon` for large `r`.
- **Verification:** 1,026 lines, compiles in ~5.1s with **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, and definitional (`rfl`) bridges to `Erdos80.f` and `Erdos80.Admissible`.
- **Kernel Axioms:** Strictly `[propext, Classical.choice, Quot.sound]`.

## Files
- `Erdos80.lean` — Complete standalone Lean 4 proof (`Contribution.Erdos80`).
- `SOLUTION_FOUND.md` — Technical summary and verification log.

## Reproducible Build

```bash
lake exe cache get && lake build
```
