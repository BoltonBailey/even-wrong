# Evan's Open Problems

> **Note: This directory is AI-generated.** The definitions, theorem statements, and docstrings in this folder were generated (and initially reviewed) by AI, not hand-written or fully audited by a human mathematician. Expect subtle formalisation errors and verify statements carefully before relying on them.

AI-formalised statements of entries from Evan Daniel's [open problems tier list](https://github.com/evand/open-math-problems) that do not have a Lean statement in Mathlib or DeepMind's [formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

These are open problems, so the flagship challenges are not expected to be discharged; the goal is to provide well-formed Lean statements to work against, accompanied by provable companion lemmas (known special cases, sharpness examples, implications, and sanity checks on the definitions).

Each module records its tier-list entry number in its module docstring.

## Organization

- **Analysis**
  - [`Analysis/MahlerVolume.lean`](Analysis/MahlerVolume.lean) — Entry #84: The Mahler volume conjecture
- **Combinatorics**
  - [`Combinatorics/CaccettaHaggkvist.lean`](Combinatorics/CaccettaHaggkvist.lean) — Entry #66: The Caccetta–Häggkvist conjecture
  - [`Combinatorics/CycleDoubleCover.lean`](Combinatorics/CycleDoubleCover.lean) — Entry #62: The cycle double cover conjecture
  - [`Combinatorics/Hadwiger.lean`](Combinatorics/Hadwiger.lean) — Entry #57: Hadwiger's conjecture
- **Complexity** (shared single-tape Turing machine model in [`Complexity/Basic.lean`](Complexity/Basic.lean))
  - [`Complexity/MatrixMultiplication.lean`](Complexity/MatrixMultiplication.lean) — Entry #74: The matrix multiplication exponent
  - [`Complexity/OneWayFunctions.lean`](Complexity/OneWayFunctions.lean) — Entry #14: Existence of one-way functions
  - [`Complexity/UniqueGames.lean`](Complexity/UniqueGames.lean) — Entry #73: The Unique Games Conjecture
- **Number Theory**
  - [`NumberTheory/LindelofHypothesis.lean`](NumberTheory/LindelofHypothesis.lean) — Entry #20: The Lindelöf hypothesis
  - [`NumberTheory/Sarnak.lean`](NumberTheory/Sarnak.lean) — Entry #22: Sarnak's conjecture
