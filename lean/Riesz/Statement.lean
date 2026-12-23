import Riesz.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
The actual torus, the full orthant multiplier and the rectangle in Theorem 1.1.
The Fourier characterization uses all coefficients and asks for existence as well.
No choice of an extension of the Riesz operator is a parameter.
-/
open MeasureTheory UnitAddTorus
open scoped ENNReal
noncomputable section
namespace Riesz

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)
abbrev Freq (d : ℕ) := Fin d → ℤ
abbrev Haar (d : ℕ) : Measure (Torus d) := volume

theorem haar_probability (d : ℕ) : IsProbabilityMeasure (Haar d) := by
  infer_instance

variable {d : ℕ}

def Projected (f g : Torus d → ℂ) : Prop :=
  ∀ k : Freq d, mFourierCoeff g k =
    if (∀ j, 0 ≤ k j) then mFourierCoeff f k else 0

/-- Both exponents are finite and positive in the rectangle conclusion.
The output has the same input integrability, as required for the bounded extension. -/
def Contract (d : ℕ) (q p : ℝ) : Prop :=
  ∀ f : Torus d → ℂ, MemLp f (ENNReal.ofReal q) (Haar d) →
    ∃ g : Torus d → ℂ, MemLp g (ENNReal.ofReal q) (Haar d) ∧ Projected f g ∧
      eLpNorm g (ENNReal.ofReal p) (Haar d) ≤ eLpNorm f (ENNReal.ofReal q) (Haar d)

def Rectangle (d : ℕ) (q : ℝ) : Prop :=
  ∃ u v : ℝ, 1 < u ∧ u < q ∧ a d q < v ∧ 0 < v ∧ v < u ∧ Contract d u v

def RectangleInf (d : ℕ) : Prop :=
  ∃ u v : ℝ, 1 < u ∧ aInf d < v ∧ 0 < v ∧ v < u ∧ Contract d u v

def ManuscriptTheorem : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    (∀ q : ℝ, q₀ d ≤ q → q ≠ 2 → Rectangle d q) ∧ RectangleInf d

def ThreeFour : Prop :=
  ∃ p : ℝ, 5 / 2 < p ∧ p < 4 ∧ Contract 3 4 p

end Riesz
