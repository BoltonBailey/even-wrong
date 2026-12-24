# Tactics

The `Tactic/` folder is here 
to implement a general approach to writing and improving tactics that I have been thinking about.
Specifically, this framework will be tactics that are designed to be complete (or almost complete) decision procedures 
for classes of statemtents that can be thought of as instances of sentences in the first-order theory of some structure. 
The hope is that we can isolate the metaprogramming aspect so that as we better develop these decision procedures, our tactics will get better. 

Basically the approach is this:

1) We define some `FirstOrder.Language.Structure` for which we want to make a decision precision procedure.
2) We then create a decision procedure in the form of a pure lean function from the type of [`FirstOrder.Language.Sentence`s](https://leanprover-community.github.io/mathlib4_docs/Mathlib/ModelTheory/Syntax.html#FirstOrder.Language.Sentence) on the `Structure`s `Language` to `Bool` (Or maybe `Option Bool` for an incomplete decision procedure)
3) We prove as a pure Lean theorem that this function is in fact a correct decision procedure, i.e. it always returns an answer consistent with the truth value of the interpretation of the sentence within the structure.

We then have a general metaprogramming framework that

1) We register decision procedures to this framework
2) The framework then takes a lean goal state, and proves it equivalent to the interpretation of a FirstOrder.Language.Sentence over the associated Language.
3) The tactic then completes the proof by running the decision procedure.

## Some good examples of classes to tackle with this framework could be

* First order theory of the reals
* First order theory of the reals with exponentiation (now a complete decision procedure exists due to proof of Schanuel's conjecture)
* Order theory of rationals/other types
* Arithmetic on \N or \Z without multiplication

## Autoresearch/Performal improvement

One interesting concept here is that once we have the framework in place with a good specification of what type the decision procedure needs to be, we can have LLMs automatically try to improve the procedures by replacing them with procedures that are proven correct and which empirically run faster.
## Current implementation

The tactic is called `fo_decide`.

* [`DecisionProcedure.lean`](DecisionProcedure.lean): the specification. A `FODecide.DecisionProcedure L M` is a function `L.Sentence → Option Bool` together with a proof that every verdict it gives is correct in `M` (`none` means "gave up").
* [`Finite.lean`](Finite.lean): the first decision procedure, brute-force evaluation for finite structures.
* [`Attr.lean`](Attr.lean): the attributes `@[fo_decision_procedure]` (register a procedure) and `@[fo_interp]` (say how a symbol of the language is written in Lean, e.g. `funMap Func.add ![a, b] = a + b`).
* [`Tactic.lean`](Tactic.lean): the `fo_decide` tactic. It reifies the goal into a `Sentence`, proving equivalence connective by connective (no `simp`), then checks `dp.run φ = some true` with `decide +kernel`. `fo_decide using dp` picks a specific procedure.
* [`Examples/FinThree.lean`](Examples/FinThree.lean): a worked example, the language of ordered rings on `Fin 3`.

Not done yet: decision procedures for infinite structures (e.g. dense linear orders, Presburger arithmetic), reverting local variables automatically, and a `native_decide` option for running the procedure.
