# Verification guide

The paper is *On the critical exponent conjecture for the Riesz projection on polytori*
by Ren Hu and Hua Liu. All declaration names below are relative to the namespace
`Riesz`. The project uses Lean 4.28.0 and Mathlib v4.28.0.

## Start with the statement

For a reading independent of the internal organization, open [Release.lean](../lean/Release.lean).
`Release.finite` quantifies over the dimension, the real input parameter and **all**
complex functions on the probability torus with the required integrability.
Its conclusion includes the existence of the projected function and specifies
every Fourier coefficient of that function.

* [Statement.lean](../lean/Riesz/Statement.lean) defines the torus as
  `UnitAddTorus (Fin d)` with probability Haar measure. The test
  `∀ j, 0 ≤ k j` includes frequencies with zero coordinates.
* `Contract d u v` asks for an output in the input space $L^u$ and an estimate
  of its $v$-mean by the input $u$-mean. It makes sense for $0<v<1$.
  [Uniqueness.lean](../lean/Riesz/Uniqueness.lean) and
  [Operator.lean](../lean/Riesz/Operator.lean) identify a single operator
  up to almost everywhere equality. `projection_two` relates it to the
  orthogonal projection. The auxiliary default value in `projection` outside
  the domain where a representative exists plays no role in the result.
* [Basic.lean](../lean/Riesz/Basic.lean) defines `q₀`, `a` and `aInf`.
  `Release.infinite_input` still produces finite $u,v$. The specialization
  to bounded input functions is `strict_infinity`.
* [Endpoints.lean](../lean/Riesz/Endpoints.lean) defines the geometric mean
  separately. A zero set of positive measure or a nonintegrable negative
  logarithm gives zero. The positive part of the logarithm is integrable
  under a finite positive moment. The proof never evaluates `eLpNorm` at
  exponent zero to represent the geometric mean.
* [Range.lean](../lean/Riesz/Range.lean) defines `critical` and `criticalInf`
  using the supremum with the value $-1$ for an empty set. For $d\ge2$,
  `minimum_input_eq` identifies `qMin d` with the infimum of inputs $q\ge1$
  for which `critical d q` is nonnegative. The failure at $q=1$ is witnessed
  by continuous functions in [Counterexample.lean](../lean/Riesz/Counterexample.lean).

## From the paper to the library

| Paper | Declaration or file | Role |
|---|---|---|
| Theorem 1.1 | [strict_rectangles](../lean/Riesz/Main.lean), [strict_operator](../lean/Riesz/Operator.lean) | Simultaneous strict improvements in the input and output exponents |
| Corollary 1.2 | [critical_range, critical_infinity_range, minimum_input_range, three_ranges](../lean/Riesz/Range.lean) | Lower and upper bounds, including the three-dimensional specializations |
| Lemma 2.1 | [Envelope.H_eq_inf, Envelope.H_uniform](../lean/Riesz/Envelope.lean) | Scalar minimization and quantitative Laplacian bounds |
| Lemma 2.2 | [coord_strong](../lean/Riesz/Marginal.lean), [weak_four](../lean/Riesz/WeakFour.lean) | Strong tails below two and the weak estimate at four used in the appendix |
| Lemmas 3.1 and 3.2 | [Transfer](../lean/Riesz/Transfer.lean), [Cancellation](../lean/Riesz/Cancellation.lean), [Orbit](../lean/Riesz/Orbit.lean) | Truncation estimates and analytic cancellation on coordinate slices |
| Proposition 4.1 and Lemma 4.2 | [Quadratic](../lean/Riesz/Quadratic.lean), [Opposite](../lean/Riesz/Opposite.lean), [Chain](../lean/Riesz/Chain.lean) | Two bounds on the same excess with opposite signs on the sum of deficits |
| Theorem 4.3 | [local_coercivity](../lean/Riesz/Coercivity.lean) | Fixed exponent and positive loss coefficient throughout a neighborhood |
| Section 5 | [Duality](../lean/Riesz/Duality.lean), [positive_and_geometric_below](../lean/Riesz.lean) | Transfer above two and admissible inputs strictly below the proposed threshold |
| Corollary 5.1 | [equality_finite, equality_threshold, equality_infinity](../lean/Riesz/Equality.lean) | Extremizers in boundary form |
| Two-variable obstruction | [Witness](../lean/Riesz/Witness.lean), [Asymptotic](../lean/Riesz/Asymptotic.lean), [Infinity](../lean/Riesz/Infinity.lean) | Exact Fourier support and rigorous second-order limits, including bounded inputs |
| Appendix A | [Appendix.direct_three_four](../lean/Riesz/Appendix.lean) | Direct proof of an admissible output above $5/2$ at input four |

The formalization proves the results using the estimates required for each
argument. In particular, the appendix uses the upper-side weak tail estimate
only at four. The boundary criterion `BoundaryInnerMultiple` means positive
constant modulus almost everywhere and Fourier support in the closed positive
orthant. The identification with holomorphic inner functions by product
Poisson extension is explained in the paper and is outside this formalization.

## How the assumptions are discharged

[Main.lean](../lean/Riesz/Main.lean) supplies actual Fourier projections to the
intermediate estimates in [Uniform.lean](../lean/Riesz/Uniform.lean). A quantitative
subharmonic minorant gives control of large values. On the set of small
deviations a quadratic form is strictly negative below $4-q'$. The available
margin over the iterated exponent is positive for $d\ge3$ and $q\ne2$.
Averaging over all choices of the first coordinate gives the other estimate.
The uniform constants are fixed before the intermediate exponent is varied.

The library derives the low-side same-exponent bounds in
[Power.lean](../lean/Riesz/Power.lean) and [Products.lean](../lean/Riesz/Products.lean).
[Extension.lean](../lean/Riesz/Extension.lean) passes from finite Fourier sums
to general inputs by density, convergence along a subsequence and lower
semicontinuity. This step also covers target exponents below one. The proof
uses no analytic estimate supplied as an external axiom.

For $d=3$ and input four, `Release.three_four_general` and
`Release.three_four_direct` have the same conclusion. The former uses the
low-side theorem and duality. The latter combines the fourth moment bound
in [FourthLoss.lean](../lean/Riesz/FourthLoss.lean) with the weak tail estimate
at four and the scalar comparison in [AppendixScalar.lean](../lean/Riesz/AppendixScalar.lean).
They share Fourier analysis, the scalar minorant and polynomial approximation.
Both proofs are existential and give no numerical optimal exponent.

## Reproduction and trust

Run the commands in the [README](../README.md) from a checkout. The
default target builds [Riesz.lean](../lean/Riesz.lean) and its 44 modules.
[Release.lean](../lean/Release.lean) and [Check.lean](../lean/Check.lean)
are separate commands. The former makes the hypotheses explicit. The latter
prints the definitions and checks the transitive axiom dependencies with
`Lean.collectAxioms`. The allowed list consists of propositional extensionality,
classical choice and soundness of quotients. An axiom list alone cannot reveal
a mathematical hypothesis hidden in the statement.

A reference build on 22 December 2026 used the locked dependencies, cached
Mathlib artifacts and the official ProofWidgets release on Linux under WSL.
The project sources were compiled in a separate build directory with no
prebuilt Riesz modules. Each command below exited successfully.

| Command from `lean/` | Reference result |
|---|---|
| `lake build` | Library and all 44 component modules compiled |
| `lake env lean Release.lean` | Six explicit results checked, all with the three standard axioms |
| `lake env lean Check.lean` | 20 declarations passed the axiom check |
| `lake env leanchecker -v Riesz` | Replayed the 45 project modules from their imports |

Selected lines from the reference run follow.

~~~text
'Riesz.Release.finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.Release.infinite_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.Release.three_four_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'Riesz.Release.three_four_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
Checked 20 declarations.
~~~

For a more extensive replay, `lake env leanchecker --fresh Riesz` starts from
an empty environment and includes imported declarations. Both replay modes
use the Lean kernel. The build and the axiom checks establish the formal
statements. Matching these statements to the intended mathematical conventions
remains a separate reading task.
