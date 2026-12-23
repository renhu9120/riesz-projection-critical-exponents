import Riesz.Range
import Riesz.Coercivity
import Riesz.Appendix

/-!
# Critical exponents of the Riesz projection on finite-dimensional tori

The public results have no assumptions on an abstract projection, on
regularity of an envelope, or on any conjectured analytic inequality.
The only parameters are the stated mathematical data.
-/

namespace Riesz

theorem positive_and_geometric_below {d : ℕ} (hd : 3 ≤ d) :
    ∃ u v : ℝ, 1 < u ∧ u < q₀ d ∧ 0 < v ∧ v < u ∧
      ∀ t ∈ Set.Icc u (q₀ d), Contract d t v ∧ GeometricContract d t :=
  strict_rectangles.interval_below hd (bounded_low d)


end Riesz
