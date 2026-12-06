/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib

/-! # Primality test performance

TODO: I have long been interested in performance of primality tests. With the development of GRH, it
seems like there is maybe the possibility that the Miller test could be a good approach for some
input sizes.

This file is intended to track formalizations of different performance criteria for primality tests,
with an emphasis on metric that track concrete performance in rich detail over various input sizes.
At the least I'd like a formulation of the question, for any n < 2028, of what is the smallest
circuit that deterministically checks primality of n-bit numbers (maybe stated to assume GRH, now
that this is proved).
-/
