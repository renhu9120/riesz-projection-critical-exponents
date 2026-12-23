import Riesz

/-!
# Main results with the parameters exposed

The finite theorem spells out the multiplier for every frequency. The infinite
endpoint still has a finite input exponent. The last two checks use different
proofs for the same inequality on three circles.
-/

set_option autoImplicit false
open MeasureTheory UnitAddTorus
open scoped ENNReal
namespace Riesz.Release

theorem finite (d : ℕ) (hd : 3 ≤ d) (q : ℝ)
    (hq : 2 * (d : ℝ) / ((d : ℝ) + 1) ≤ q) (hne : q ≠ 2) :
    ∃ u v : ℝ, 1 < u ∧ u < q ∧
      2 + 2 * (q - 2) / (2 + (d : ℝ) * (q - 2)) < v ∧ 0 < v ∧ v < u ∧
      ∀ f : UnitAddTorus (Fin d) → ℂ, MemLp f (ENNReal.ofReal u) (Haar d) →
        ∃ g : UnitAddTorus (Fin d) → ℂ, MemLp g (ENNReal.ofReal u) (Haar d) ∧
          (∀ k : Fin d → ℤ, mFourierCoeff g k =
            if ∀ j, 0 ≤ k j then mFourierCoeff f k else 0) ∧
          eLpNorm g (ENNReal.ofReal v) (Haar d) ≤ eLpNorm f (ENNReal.ofReal u) (Haar d) :=
  (strict_rectangles d hd).1 q hq hne

theorem infinite_input (d : ℕ) (hd : 3 ≤ d) :
    ∃ u v : ℝ, 1 < u ∧ 2 + 2 / (d : ℝ) < v ∧ 0 < v ∧ v < u ∧
      ∀ f : Torus d → ℂ, MemLp f (ENNReal.ofReal u) (Haar d) →
        eLpNorm (projection f) (ENNReal.ofReal v) (Haar d) ≤
          eLpNorm f (ENNReal.ofReal u) (Haar d) := by
  obtain ⟨u,v,hu,hv,h0,hvu,hc⟩ := (strict_rectangles d hd).2
  exact ⟨u,v,hu,hv,h0,hvu,fun _ hf => hc.apply hu hf⟩

theorem critical_exponents (d : ℕ) (hd : 3 ≤ d) :
    (∀ q : ℝ, q₀ d ≤ q → q ≠ 2 → a d q < critical d q ∧ critical d q ≤ 4 - dual q) ∧
    (aInf d < criticalInf d ∧ criticalInf d ≤ 3) ∧
    (4 / 3 ≤ qMin d ∧ qMin d < q₀ d) :=
  ⟨fun _ hq hne => critical_range hd hq hne,
    critical_infinity_range hd, minimum_input_range hd⟩

theorem below_threshold (d : ℕ) (hd : 3 ≤ d) :
    ∃ u v : ℝ, 1 < u ∧ u < 2 * (d : ℝ) / ((d : ℝ) + 1) ∧ 0 < v ∧ v < u ∧
      ∀ t ∈ Set.Icc u (q₀ d), Contract d t v ∧ GeometricContract d t :=
  positive_and_geometric_below hd

theorem three_four_general : ∃ p : ℝ, 5 / 2 < p ∧ p < 4 ∧ Contract 3 4 p :=
  Riesz.three_four

theorem three_four_direct : ∃ p : ℝ, 5 / 2 < p ∧ p < 4 ∧ Contract 3 4 p :=
  Riesz.Appendix.direct_three_four

#check finite
#check infinite_input
#check critical_exponents
#check below_threshold
#print three_four_general
#print three_four_direct
#check Riesz.three_ranges

#print axioms finite
#print axioms infinite_input
#print axioms critical_exponents
#print axioms below_threshold
#print axioms three_four_general
#print axioms three_four_direct

end Riesz.Release
