import Riesz.Polynomial

noncomputable section
namespace Riesz
open MeasureTheory UnitAddTorus
open scoped ENNReal
attribute [local instance] fourierCircleMeasure fourierCircleProb

variable {d : ℕ}

def keep (s : Finset (Fin d)) : Coeff d →ₗ[ℂ] Coeff d where
  toFun c := c.filter (fun k => ∀ j ∈ s, 0 ≤ k j)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

def dropAt (j : Fin d) : Coeff d →ₗ[ℂ] Coeff d where
  toFun := negCoord j
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem dropAt_eq (j : Fin d) (c : Coeff d) : dropAt j c = negCoord j c := rfl

theorem keep_apply (s : Finset (Fin d)) (c : Coeff d) (k : Freq d) :
    keep s c k = if ∀ j ∈ s, 0 ≤ k j then c k else 0 := Finsupp.filter_apply _ _ _

theorem keep_empty (c : Coeff d) : keep ∅ c = c := by
  ext k
  simp [keep_apply]

theorem keep_insert (s : Finset (Fin d)) (j : Fin d) (c : Coeff d) :
    keep (insert j s) c = coord j (keep s c) := by
  ext k
  by_cases h : 0 ≤ k j <;> simp [keep_apply, coord, h]

theorem keep_univ (c : Coeff d) : keep Finset.univ c = posPart c := by
  ext k
  simp [keep_apply, posPart, Finsupp.filter_apply]

end Riesz
