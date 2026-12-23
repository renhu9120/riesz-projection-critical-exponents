import Riesz.Statement
open MeasureTheory UnitAddTorus
open scoped ENNReal ComplexConjugate
noncomputable section
namespace Riesz
local instance fourierCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance fourierCircleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {d : ℕ}

abbrev Ltwo (d : ℕ) := Lp ℂ 2 (Haar d)
abbrev Seq2 (d : ℕ) := lp (fun _ : Freq d => ℂ) 2

/-- Multiplication by a frequency mask in the square-summable sequence space. -/
def cut (A : Freq d → Prop) (x : Seq2 d) : Seq2 d := by
  classical
  refine ⟨fun n => if A n then x n else 0, memℓp_gen ?_⟩
  exact ((lp.memℓp x).summable (by norm_num)).of_nonneg_of_le
    (fun n => by positivity) (fun n => by by_cases h : A n <;> simp [h])

theorem cut_norm_le (A : Freq d → Prop) (x : Seq2 d) : ‖cut A x‖ ≤ ‖x‖ := by
  classical
  apply lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _)
  intro s
  refine le_trans ?_ (lp.sum_rpow_le_norm_rpow (by norm_num) x s)
  apply Finset.sum_le_sum
  intro n _
  by_cases h : A n <;> simp [cut,h]

def mask (A : Freq d → Prop) (f : Ltwo d) : Ltwo d :=
  mFourierBasis.repr.symm (cut A (mFourierBasis.repr f))

theorem mask_coeff (A : Freq d → Prop) [DecidablePred A] (f : Ltwo d) (k : Freq d) :
    mFourierCoeff (mask A f) k = if A k then mFourierCoeff f k else 0 := by
  rw [← mFourierBasis_repr, ← mFourierBasis_repr]
  unfold mask
  rw [LinearIsometryEquiv.apply_symm_apply]
  by_cases h : A k <;> simp [cut,h]

theorem mask_norm_le (A : Freq d → Prop) (f : Ltwo d) : ‖mask A f‖ ≤ ‖f‖ := by
  unfold mask
  rw [LinearIsometryEquiv.norm_map]
  exact (cut_norm_le _ _).trans (le_of_eq (LinearIsometryEquiv.norm_map _ _))

def orthant (d : ℕ) (k : Freq d) := ∀ i, 0 ≤ k i

def P₂ (f : Ltwo d) := mask (orthant d) f

theorem P₂_spec (f : Ltwo d) : Projected f (P₂ f) := by
  intro k
  exact mask_coeff (fun n => ∀ i, 0 ≤ n i) f k

theorem P₂_selfAdjoint (f g : Ltwo d) :
    (∫ t, conj (P₂ f t) * g t ∂(Haar d)) = ∫ t, conj (f t) * P₂ g t ∂(Haar d) := by
  refine (hasSum_prod_mFourierCoeff (P₂ f) g).unique ?_
  refine (hasSum_prod_mFourierCoeff f (P₂ g)).congr_fun (fun n => ?_)
  rw [P₂_spec, P₂_spec]
  split <;> simp

theorem mask_unique {f g : Ltwo d} (h : ∀ k, mFourierCoeff f k = mFourierCoeff g k) :
    f = g := by
  apply mFourierBasis.repr.injective
  ext k
  simpa only [mFourierBasis_repr] using h k

theorem P₂_idempotent (f : Ltwo d) : P₂ (P₂ f) = P₂ f := by
  apply mask_unique
  intro k
  rw [P₂_spec, P₂_spec]
  split <;> simp

theorem coeff_congr {f g : Torus d → ℂ} (h : f =ᵐ[Haar d] g) (k : Freq d) :
    mFourierCoeff f k = mFourierCoeff g k := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp only [hx]

theorem contract_two (d : ℕ) : Contract d 2 2 := by
  intro f hf
  norm_num at hf ⊢
  let x := hf.toLp f
  refine ⟨P₂ x, Lp.memLp _, ?_, ?_⟩
  · intro k
    rw [P₂_spec, coeff_congr hf.coeFn_toLp]
  · apply (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) hf.2.ne).mp
    rw [← Lp.norm_def, ← Lp.norm_toLp f hf]
    exact mask_norm_le _ x
end Riesz
