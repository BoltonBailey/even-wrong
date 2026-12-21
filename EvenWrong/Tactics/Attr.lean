/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public meta import Lean.LabelAttribute

/-!
# Attributes for `fo_decide`

Attributes cannot be used in the file that declares them, so they live here.
-/

public meta section

/-- Registers a constant of type `FODecide.DecisionProcedure L M` with `fo_decide`, which then
tries it on goals stated in terms of `M`. -/
register_label_attr fo_decision_procedure

/-- Tells `fo_decide` how a symbol of a first-order language is written in ordinary Lean. A tagged
lemma must have one of the shapes
* `∀ x₁ … xₖ, Structure.funMap f ![x₁, …, xₖ] = t`, for a function symbol `f`, or
* `∀ x₁ … xₖ, Structure.RelMap R ![x₁, …, xₖ] ↔ p`, for a relation symbol `R`,

and `fo_decide` reads any occurrence of `t` (resp. `p`) in a goal as the symbol. -/
register_label_attr fo_interp
