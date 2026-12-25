# Evan's Open Problems

> 🤖 **Note: This directory is AI-generated.** The definitions, theorem statements, and docstrings in this folder were written (and initially reviewed) by AI, not hand-written or fully audited by a human mathematician. Expect subtle formalisation errors and verify statements carefully before relying on them.

AI-formalised statements of entries from Evan Daniel's [open problems tier list](https://github.com/evand/open-math-problems) that do not have a Lean statement in Mathlib or DeepMind's [formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

These are open problems, so the flagship challenges are not expected to be discharged; the goal is to provide well-formed Lean statements to work against, accompanied by provable companion lemmas (known special cases, sharpness examples, implications, and sanity checks on the definitions).

Each module records its tier-list entry number and an AI-generated disclaimer in its module docstring.

## Organization

- **Analysis**
  - [`Analysis/MahlerVolume.lean`](Analysis/MahlerVolume.lean) — Entry #84: The Mahler volume conjecture
  - [`Analysis/RestrictionConjecture.lean`](Analysis/RestrictionConjecture.lean) — Entry #44: Stein's Fourier restriction conjecture
- **Combinatorics**
  - [`Combinatorics/CaccettaHaggkvist.lean`](Combinatorics/CaccettaHaggkvist.lean) — Entry #66: The Caccetta–Häggkvist conjecture
  - [`Combinatorics/CodingAndCapacity.lean`](Combinatorics/CodingAndCapacity.lean) — Entry #111: Asymptotic rate–distance tradeoff for binary codes and Shannon capacity of `C₇`
  - [`Combinatorics/CycleDoubleCover.lean`](Combinatorics/CycleDoubleCover.lean) — Entry #62: The cycle double cover conjecture
  - [`Combinatorics/Hadwiger.lean`](Combinatorics/Hadwiger.lean) — Entry #57: Hadwiger's conjecture
  - [`Combinatorics/TutteFlows.lean`](Combinatorics/TutteFlows.lean) — Entry #62: Tutte's nowhere-zero flow conjectures
- **Complexity** (shared single-tape Turing machine model in [`Complexity/Basic.lean`](Complexity/Basic.lean))
  - [`Complexity/MatrixMultiplication.lean`](Complexity/MatrixMultiplication.lean) — Entry #74: The matrix multiplication exponent
  - [`Complexity/OneWayFunctions.lean`](Complexity/OneWayFunctions.lean) — Entry #14: Existence of one-way functions
  - [`Complexity/UniqueGames.lean`](Complexity/UniqueGames.lean) — Entry #73: The Unique Games Conjecture
  - [`Complexity/ValiantVPVNP.lean`](Complexity/ValiantVPVNP.lean) — Entry #78: Valiant's hypothesis (`VP ≠ VNP`)
- **Geometry**
  - [`Geometry/SpherePacking.lean`](Geometry/SpherePacking.lean) — Entry #65: Sphere packing density and kissing numbers
- **Group Theory**
  - [`GroupTheory/ThompsonF.lean`](GroupTheory/ThompsonF.lean) — Entry #56: Amenability of Thompson's group `F`
- **Number Theory**
  - [`NumberTheory/HilbertTenthQ.lean`](NumberTheory/HilbertTenthQ.lean) — Entry #25: Hilbert's tenth problem over `ℚ`
  - [`NumberTheory/LindelofHypothesis.lean`](NumberTheory/LindelofHypothesis.lean) — Entry #20: The Lindelöf hypothesis
  - [`NumberTheory/Sarnak.lean`](NumberTheory/Sarnak.lean) — Entry #22: Sarnak's conjecture
