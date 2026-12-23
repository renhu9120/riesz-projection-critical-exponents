import Riesz.AppendixMoments
import Riesz.AppendixBounds

/-! # Combining the input and three marginal moment bounds -/

noncomputable section
namespace Riesz.Appendix

open MeasureTheory
attribute [local instance] fourierCircleMeasure fourierCircleProb

private lemma cInt {v : Torus 3 → ℝ} (hv : Continuous v) : Integrable v (Haar 3) :=
  hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The pointwise estimate is uniform in the polynomial and its frequency support. -/
private lemma point (n : ℕ) (c : Coeff 3) (z : Torus 3) :
    |‖trig (posPart c) z‖-1|^n ≤
      4^n * (|‖trig c z‖-1|^n + ∑ j, ‖trig (piece c j) z‖^n) := by
  let X := |‖trig c z‖ - 1|
  let Y := |‖trig (posPart c) z‖ - 1|
  let V (j : Fin 3) := ‖trig (piece c j) z‖
  have hv (j : Fin 3) : 0 ≤ V j := norm_nonneg _
  have hy : 0 ≤ Y := abs_nonneg _
  have hx : 0 ≤ X := abs_nonneg _
  have hY : Y ≤ X + ∑ j, V j := by
    have h := abs_sub_le (‖trig (posPart c) z‖) (‖trig c z‖) 1
    have h' := abs_norm_sub_norm_le (trig (posPart c) z) (trig c z)
    rw [norm_sub_rev, split_pieces] at h'
    exact h.trans ((add_le_add_left (h'.trans (norm_sum_le _ _)) _).trans_eq (add_comm _ _))
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ V Finset.univ_nonempty
  have hs : (∑ i, V i) ≤ 3 * V j := by
    simpa using (Finset.sum_le_sum hj)
  have hs' : 0 ≤ ∑ i, V i ^ n := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hv i) _
  change Y^n ≤ 4^n * (X^n + ∑ i, V i^n)
  rcases le_total (V j) X with hm | hm
  · refine (pow_le_pow_left₀ hy (show Y ≤ 4*X by linarith) n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs') (by positivity)
  · refine (pow_le_pow_left₀ hy (show Y ≤ 4*V j by linarith) n).trans ?_
    rw [mul_pow]
    have hj' : V j^n ≤ ∑ i, V i^n :=
      Finset.single_le_sum (f := fun i ↦ V i^n)
        (fun i _ ↦ pow_nonneg (hv i) _) (Finset.mem_univ j)
    exact mul_le_mul_of_nonneg_left (hj'.trans (le_add_of_nonneg_left (by positivity)))
      (by positivity)

private lemma combine (n : ℕ) (c : Coeff 3) {a b : ℝ}
    (hf : (∫ z, |‖trig c z‖ - 1|^n ∂Haar 3) ≤ a)
    (hk : ∀ j : Fin 3, (∫ z, ‖trig (piece c j) z‖^n ∂Haar 3) ≤ b) :
    (∫ z, |‖trig (posPart c) z‖-1|^n ∂Haar 3) ≤ 4^n * (a+3*b) := by
  have hi (j : Fin 3) : Integrable (fun z ↦ ‖trig (piece c j) z‖^n) (Haar 3) :=
    cInt ((trig_cont _).norm.pow n)
  have hs : Integrable (fun z ↦ ∑ j, ‖trig (piece c j) z‖^n) (Haar 3) :=
    integrable_finset_sum _ (fun j _ ↦ hi j)
  have hx (v : Coeff 3) : Integrable (fun z ↦ |‖trig v z‖ - 1|^n) (Haar 3) :=
    cInt (((trig_cont _).norm.sub continuous_const).abs.pow n)
  have hi' : Integrable
      (fun z ↦ |‖trig c z‖-1|^n + ∑ j, ‖trig (piece c j) z‖^n) (Haar 3) :=
    (hx c).add hs
  apply (integral_mono (hx _) (hi'.const_mul (4^n)) (point n c)).trans
  rw [integral_const_mul, integral_add (hx c) hs, integral_finset_sum _ (fun j _ ↦ hi j)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add hf
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hk j)

private lemma fourth_scalar (x : ℝ) :
    x^4 ≤ 2 * x^2 - 1 + 8 * |x-1|^2 + 2 * |x-1|^4 := by
  rw [show |x-1|^4 = (|x-1|^2)^2 by ring, sq_abs]
  nlinarith only [sq_nonneg ((x-1)*(x-3))]

theorem fourth : ∃ K : ℝ, 0 < K ∧ ∀ c : Coeff 3,
    (∫ z, ‖trig c z‖^4 ∂Haar 3) = 1 →
    (∫ z, ‖trig (posPart c) z‖^4 ∂Haar 3) ≤ 1 + K * E c := by
  refine ⟨8 * 4^2 * (2+3) + 2 * 4^4 * (2+3*6144), by norm_num, ?_⟩
  intro c hn
  have hE := appendix_E_nonneg c hn
  have h2 := combine 2 c (appendix_input_second c hn) (fun j ↦ appendix_piece_second c j hn)
  have h4 := combine 4 c (appendix_input_fourth c hn) (fun j ↦ appendix_piece_fourth c j hn)
  let X := fun z ↦ ‖trig (posPart c) z‖
  have hc : Continuous X := (trig_cont _).norm
  have hi (n : ℕ) : Integrable (fun z ↦ X z^n) (Haar 3) := cInt (hc.pow n)
  have hv (n : ℕ) : Integrable (fun z ↦ |X z - 1|^n) (Haar 3) :=
    cInt ((hc.sub continuous_const).abs.pow n)
  have hU : Integrable (fun z ↦ 2 * X z^2 - 1) (Haar 3) :=
    ((hi 2).const_mul _).sub (integrable_const _)
  have hV : Integrable (fun z ↦ 2 * X z^2 - 1 + 8 * |X z-1|^2) (Haar 3) :=
    hU.add ((hv 2).const_mul _)
  have htot : Integrable (fun z ↦ 2 * X z^2 - 1 + 8 * |X z-1|^2 + 2 * |X z-1|^4)
      (Haar 3) := hV.add ((hv 4).const_mul _)
  have h := integral_mono (hi 4) htot (fun z ↦ fourth_scalar (X z))
  rw [integral_add hV ((hv 4).const_mul _), integral_add hU ((hv 2).const_mul _),
    integral_sub ((hi 2).const_mul _) (integrable_const _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const] at h
  simp only [probReal_univ,one_smul,X] at h
  unfold E
  linarith only [h2,h4,h,hE]

/-- Each of the four contributions is allowed a fraction ε/256.
The combined coefficient of E is then precisely ε. -/
theorem third (ht : AppendixWeakTail) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : Coeff 3, (∫ z, ‖trig c z‖^4 ∂Haar 3) = 1 →
      (∫ z, |‖trig (posPart c) z‖-1|^3 ∂Haar 3) ≤ ε * E c + C * D c := by
  obtain ⟨a,ha,hf⟩ := appendix_input_third ht (ε/256) (by positivity)
  obtain ⟨b,hb,hk⟩ := appendix_piece_third ht (ε/256) (by positivity)
  refine ⟨4^3 * (a+3*b), by positivity, ?_⟩
  intro c hn
  refine (combine 3 c (hf c hn) (hk c hn)).trans_eq ?_
  unfold E D
  ring

end Riesz.Appendix
