# On the critical exponent conjecture for the Riesz projection on polytori

Lean 4 formalization accompanying the paper by **Ren Hu and Hua Liu**.

[Verification guide](docs/verification.md) · [Main statements](lean/Release.lean) · [Citation](CITATION.cff) · [MIT license](LICENSE)

## What is proved

Let $P$ be the Fourier projection on $\mathbb T^d$ with normalized Haar measure
that keeps precisely the frequencies in $\mathbb N_0^d$. Iterating the optimal
one-variable inequality gives the curve

$$
q_0(d)=\frac{2d}{d+1},\qquad
a_d(q)=2+\frac{2(q-2)}{2+d(q-2)},\qquad
a_d(\infty)=2+\frac{2}{d}.
$$

[Brevig, Llinares and Seip](https://doi.org/10.1007/s40315-024-00566-z)
conjectured that the curve gives the critical output exponent and that no
input below $q_0(d)$ allows even the geometric mean inequality.

**Theorem 1.1.** For every finite $d\ge 3$ and $q_0(d)\le q\le\infty$
with $q\ne2$, there are finite exponents $u,v$ such that

$$
1<u<q,\qquad a_d(q)<v<u,\qquad
\|Pf\|_v\le\|f\|_u\quad\text{for all }f\in L^u(\mathbb T^d).
$$

Thus both exponents can be improved simultaneously. At $q=q_0(d)$ the
conclusion gives a strictly positive output exponent at an input strictly
below the proposed threshold. These results disprove both predictions
in dimensions at least three.

The library proves the following bounds for the critical output exponent
$\mathfrak p_d(q)$ and minimal input $\mathfrak q(d)$ in dimension three.

$$
\frac52<\mathfrak p_3(4)\le\frac83,\qquad
\frac83<\mathfrak p_3(\infty)\le3,\qquad
\frac43\le\mathfrak q(3)<\frac32.
$$

The exact values within these ranges remain undetermined.

## Reproduce the verification

Install [elan](https://github.com/leanprover/elan) and Git. The project pins
[Lean 4.28.0](lean/lean-toolchain) and [Mathlib v4.28.0 with its dependencies](lean/lake-manifest.json).
The first build needs network access for the toolchain and dependencies.

~~~sh
git clone https://github.com/renhu9120/riesz-projection-critical-exponents.git
cd riesz-projection-critical-exponents/lean
lake exe cache get
lake build
lake env lean Release.lean
lake env lean Check.lean
~~~

The final two commands run separately from the default library build.
`Release.lean` displays the explicit statements and their axiom reports.
`Check.lean` prints the definitions and selected theorem types, then checks
20 declarations. It fails if any dependency uses an axiom outside
`propext`, `Classical.choice` and `Quot.sound`. The final line of a successful
run is `Checked 20 declarations.`

The verification uses Lean proofs throughout. It requires no numerical
certificate, external checker executable or Python package.
See the [verification guide](docs/verification.md) for the proof structure,
the scope of the results, the reference run and optional kernel replay.

## Where to start

| Question | Source |
|---|---|
| What is the exact Fourier multiplier? | [Statement.lean](lean/Riesz/Statement.lean) |
| What does the theorem quantify over? | [Release.lean](lean/Release.lean) |
| How do the one-coordinate estimates combine? | [Main.lean](lean/Riesz/Main.lean) and [Coercivity.lean](lean/Riesz/Coercivity.lean) |
| Where are the suprema and infima defined? | [Range.lean](lean/Riesz/Range.lean) and [Endpoints.lean](lean/Riesz/Endpoints.lean) |
| What is the second proof at input four? | [Appendix.lean](lean/Riesz/Appendix.lean) |
| Which axioms do the results use? | [Check.lean](lean/Check.lean) |

## Citation and license

Please cite Ren Hu and Hua Liu, *On the critical exponent conjecture for
the Riesz projection on polytori*. When citing the formalization, give
the version or commit used. [CITATION.cff](CITATION.cff) identifies the
software and its authors.

The verification materials are distributed under the [MIT License](LICENSE).
Mathlib is obtained separately under its own
[Apache-2.0 license](https://github.com/leanprover-community/mathlib4/blob/v4.28.0/LICENSE).
