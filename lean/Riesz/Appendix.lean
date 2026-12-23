import Riesz.AppendixScalar
import Riesz.AppendixCombine
import Riesz.WeakFour

/-! A second route to the strict three-dimensional inequality at q = 4.
All constants are chosen before the normalized polynomial. The proof uses
neither the strict rectangles nor reversal of a low-side contraction. -/
noncomputable section
namespace Riesz.Appendix
open MeasureTheory
open scoped ENNReal
attribute [local instance] fourierCircleMeasure fourierCircleProb

theorem tails : AppendixWeakTail := by
  intro τ hτ
  obtain ⟨C,hC,h⟩ := weak_four τ hτ
  refine ⟨C*(6/5),by positivity,?_⟩
  intro c hn j
  rw [mul_assoc]
  exact (h c hn j).trans (mul_le_mul_of_nonneg_left (deficits c j hn).2 hC.le)

theorem loss_le : ∃ A : ℝ, 0 < A ∧ ∀ c : Coeff 3,
    (∫ z, ‖trig c z‖^4 ∂Haar 3) = 1 → E c ≤ A * D c := by
  obtain ⟨C,hC,h⟩ := third tails (1/12) (by norm_num)
  refine ⟨(32+60*C)/5, by positivity,?_⟩
  intro c hn
  linarith only [moment_gap c hn,h c hn]

theorem four_bounded : SameBound 3 4 := by
  refine ⟨512,by norm_num,?_⟩
  intro c
  have h := app_keep_four Finset.univ c
  rw [keep_univ] at h
  simp_rw [← pow4, uniform_trig_norm _ (by norm_num : (0:ℝ)<4)] at h
  apply (ENNReal.toReal_le_toReal (trig_mem _ _).2.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (trig_mem _ _).2.ne)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)]
  apply (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg (by positivity)
    (by norm_num : (0:ℝ)<4)).mp
  rw [Real.mul_rpow (by norm_num) ENNReal.toReal_nonneg]
  exact h.trans (mul_le_mul_of_nonneg_right (by rw [pow4]; norm_num) (by positivity))

/-- Quantitative replacement for a sequence of violations. -/
theorem direct_three_four : ThreeFour := by
  obtain ⟨A,hA,hD⟩ := loss_le
  obtain ⟨K,hK,h4⟩ := fourth
  let θ := 1/(1+K*A)
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ < 1 := by
    unfold θ
    exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (by positivity))
  have he : θ*(1+K*A) = 1 := div_mul_cancel₀ _ (by positivity)
  let p := (5/2:ℝ)*(1-θ)+4*θ
  have hp : 5/2 < p := by unfold p; linarith
  refine ⟨p,hp,by unfold p; linarith,extend_contract (by norm_num) four_bounded ?_⟩
  simp only [PolyBound,ENNReal.ofReal_one,one_mul]
  apply contraction_of_normalized_trig (by norm_num) (by linarith)
  intro c hn
  simp_rw [pow4] at hn
  apply (interpolate_moments c ht ht').trans
  have hi := (h4 c hn).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (hD c hn) hK.le) 1)
  linarith only [mul_le_mul_of_nonneg_left hi ht.le,congrArg (fun x : ℝ => x * D c) he]

end Riesz.Appendix
