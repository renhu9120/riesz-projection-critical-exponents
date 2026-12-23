import Riesz.Chain
import Riesz.Submean

/-! # One-coordinate power bounds from analytic orbits -/

noncomputable section
open MeasureTheory Set
namespace Riesz

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [T2Space Ω]
    [IsProbabilityMeasure μ] {f u v : Ω → ℂ}

private theorem power_int {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {W : Ω → E} (h : Continuous W) : Integrable W μ := by
  simpa using (h.continuousOn.integrableOn_compact (μ := μ)
    (isCompact_univ : IsCompact (Set.univ : Set Ω)))

theorem power_cross_zero (hu : Continuous u) (hv : Continuous v)
    (ha : HasAnalyticOrbits μ (fun z => star (v z) * u z)) :
    (∫ z, star (v z) * u z ∂μ) = 0 := by
  have hc : Continuous (fun z => star (v z) * u z) := hv.star.mul hu
  have hi := power_int (μ := μ) hc
  have h (L : ℂ →L[ℝ] ℝ) : 0 ≤ L (∫ z, star (v z)*u z ∂μ) := by
    rw [← L.integral_comp_comm hi, ← map_zero L]
    apply ha.submean hc L.contDiff
    intro z
    have he : fderiv ℝ L = Function.const ℂ L := funext fun _ => L.fderiv
    simp [planeLap, he, fderiv_const]
  have hz (L : ℂ →L[ℝ] ℝ) : L (∫ z, star (v z)*u z ∂μ) = 0 :=
    le_antisymm (neg_nonneg.mp (h (-L))) (h L)
  exact Complex.ext (hz Complex.reCLM) (hz Complex.imCLM)

private theorem power_norm_square (u v : ℂ) :
    ‖u+v‖^2 = ‖u‖^2 + ‖v‖^2 + 2 * (star v * u).re := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_add,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm u]

/-- Orthogonality for any pair of continuous functions with analytic cross-product. -/
theorem power_two_identity (hu : Continuous u) (hv : Continuous v)
    (ha : HasAnalyticOrbits μ (fun z => star (v z) * u z)) :
    (∫ z, ‖u z‖^2 ∂μ) + (∫ z, ‖v z‖^2 ∂μ) = ∫ z, ‖u z + v z‖^2 ∂μ := by
  have hx := power_cross_zero hu hv ha
  have hi := power_int (μ := μ) (hv.star.mul hu)
  have hr : Integrable (fun z => (star (v z) * u z).re) μ := hi.re
  have hre : (∫ z, (star (v z) * u z).re ∂μ) = (∫ z, star (v z) * u z ∂μ).re :=
    integral_re hi
  have hiu := power_int (μ := μ) (hu.norm.pow 2)
  have hiv := power_int (μ := μ) (hv.norm.pow 2)
  have his : Integrable (fun z => ‖u z‖^2 + ‖v z‖^2) μ := hiu.add hiv
  simp_rw [power_norm_square]
  rw [integral_add his (hr.const_mul 2),integral_add hiu hiv,integral_const_mul,
    hre,hx]
  simp

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [T2Space Ω]
  [IsProbabilityMeasure μ] in
theorem HasAnalyticOrbits.neg_sq (ha : HasAnalyticOrbits μ (fun z => star (v z) * u z)) :
    HasAnalyticOrbits μ (fun z => star (-(v z)^2) * (u z)^2) := by
  obtain ⟨R,F,hr,hA,h0,hF,hm⟩ := ha
  refine ⟨R,fun x z => -(F x z)^2,hr,fun x => ((hA x).pow 2).neg,?_,?_,hm⟩
  · intro x
    simp [h0]
  · intro x θ
    simp only [hF, star_neg, star_pow, mul_pow, neg_mul]

/-- Brevig's square identity with both terms retained. -/
theorem power_four_identity (hu : Continuous u) (hv : Continuous v)
    (ha : HasAnalyticOrbits μ (fun z => star (v z) * u z)) :
    (∫ z, ‖u z‖^4 ∂μ) + (∫ z, ‖v z‖^4 ∂μ) =
      ∫ z, ‖u z + v z‖^2 * ‖u z - v z‖^2 ∂μ := by
  have h := power_two_identity (hu.pow 2) (hv.pow 2).neg ha.neg_sq
  simp only [norm_neg,norm_pow,← pow_mul,← sub_eq_add_neg,
    sq_sub_sq,norm_mul,mul_pow,show 2*2=4 by norm_num] at h
  exact h

private theorem power_four_point (u v : ℂ) :
    ‖u+v‖^2 * ‖u-v‖^2 ≤ 4 * ‖u+v‖^4 + (‖u‖^4 + ‖v‖^4) / 2 := by
  have h0 : ‖u-v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
  have h2 : ‖u-v‖^2 ≤ 2 * (‖u‖^2 + ‖v‖^2) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h0 2,sq_nonneg (‖u‖ - ‖v‖)]
  have h4 : ‖u-v‖^4 ≤ 8 * (‖u‖^4 + ‖v‖^4) := by
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) h2 2,sq_nonneg (‖u‖^2-‖v‖^2)]
  linarith only [h4,sq_nonneg (8 * ‖u+v‖^2 - ‖u-v‖^2)]

/-- The two L⁴ bounds for the complementary coordinate projections. -/
theorem power_four_bound (hu : Continuous u) (hv : Continuous v)
    (ha : HasAnalyticOrbits μ (fun z => star (v z) * u z)) :
    (∫ z, ‖u z‖^4 ∂μ) + (∫ z, ‖v z‖^4 ∂μ) ≤ 8 * (∫ z, ‖u z + v z‖^4 ∂μ) := by
  have h := power_four_identity hu hv ha
  have hiu := power_int (μ := μ) (hu.norm.pow 4)
  have hiv := power_int (μ := μ) (hv.norm.pow 4)
  have hif : Integrable (fun z => ‖u z + v z‖^4) μ := power_int (μ := μ) ((hu.add hv).norm.pow 4)
  have hi1 : Integrable (fun z => ‖u z + v z‖^2 * ‖u z - v z‖^2) μ :=
    power_int (((hu.add hv).norm.pow 2).mul ((hu.sub hv).norm.pow 2))
  have hi2 : Integrable (fun z => (‖u z‖^4 + ‖v z‖^4) / 2) μ :=
    (hiu.add hiv).div_const 2
  have hi3 : Integrable (fun z => 4 * ‖u z + v z‖^4 + (‖u z‖^4 + ‖v z‖^4) / 2) μ :=
    (hif.const_mul 4).add hi2
  have hle := integral_mono hi1 hi3 (fun z => power_four_point (u z) (v z))
  rw [← h,integral_add (hif.const_mul 4) hi2,integral_div,integral_add hiu hiv,
    integral_const_mul] at hle
  linarith


variable {q C : ℝ}

private theorem power_pair_point (hq : 0 < q) (hu : q ≤ 2) (u v : ℂ) :
    ‖u‖^q ≤ 4 * (‖u+v‖^q + ‖v‖^q) := by
  have h : ‖u‖ ≤ ‖u+v‖ + ‖v‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (u+v) v
  have aux (x : ℝ) (hx : 0 ≤ x) (he : ‖u‖ ≤ 2*x) : ‖u‖^q ≤ 4 * x^q := by
    apply (Real.rpow_le_rpow (norm_nonneg _) he hq.le).trans
    rw [Real.mul_rpow (by norm_num) hx]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hu
    rw [Real.rpow_two] at this
    linarith
  rcases le_total ‖u+v‖ ‖v‖ with ha | ha
  · linarith only [aux _ (norm_nonneg v) (by linarith), Real.rpow_nonneg (norm_nonneg (u+v)) q]
  · linarith only [aux _ (norm_nonneg (u+v)) (by linarith), Real.rpow_nonneg (norm_nonneg v) q]

/-- The normalized strong tail at threshold one yields bounds for both
complementary projections. -/
theorem power_q_normalized (hu : Continuous u) (hv : Continuous v)
    (hq : 0 < q) (hq' : q ≤ 2)
    (hn : (∫ z, ‖u z + v z‖^q ∂μ) = 1)
    (htail : (∫ z in {z | 1 < |‖u z + v z‖ - 1| + ‖v z‖},
      1 + ‖u z + v z‖^q + ‖v z‖^q ∂μ) ≤ C) :
    (∫ z, ‖u z‖^q ∂μ) + (∫ z, ‖v z‖^q ∂μ) ≤ 9 + 5*C := by
  let A := {z | 1 < |‖u z + v z‖ - 1| + ‖v z‖}
  have hm : MeasurableSet A := by
    apply measurableSet_lt measurable_const
    exact (((hu.add hv).norm.sub continuous_const).abs.add hv.norm).measurable
  have hvq : Integrable (fun z => ‖v z‖^q) μ :=
    power_int (hv.norm.rpow_const (fun _ => Or.inr hq.le))
  have huq : Integrable (fun z => ‖u z‖^q) μ :=
    power_int (hu.norm.rpow_const (fun _ => Or.inr hq.le))
  have hfq : Integrable (fun z => ‖u z + v z‖^q) μ :=
    power_int ((hu.add hv).norm.rpow_const (fun _ => Or.inr hq.le))
  have he : Integrable (fun z => 1 + ‖u z + v z‖^q + ‖v z‖^q) μ :=
    ((integrable_const 1).add hfq).add hvq
  have h1 : (∫ z in A, ‖v z‖^q ∂μ) ≤ C := by
    exact (setIntegral_mono_on hvq.integrableOn he.integrableOn hm
      (fun z _ => le_add_of_nonneg_left (by positivity))).trans htail
  have h2 : (∫ z in Aᶜ, ‖v z‖^q ∂μ) ≤ 1 := by
    have h3 := setIntegral_le_integral (integrable_const (μ := μ) (1 : ℝ)) (s := Aᶜ)
      (ae_of_all _ (fun _ => zero_le_one))
    apply le_trans _ (show (∫ _ in Aᶜ, (1:ℝ) ∂μ) ≤ 1 by simpa using h3)
    apply setIntegral_mono_on hvq.integrableOn (integrable_const _).integrableOn hm.compl
    intro z hz
    have he' : |‖u z + v z‖ - 1| + ‖v z‖ ≤ 1 := le_of_not_gt hz
    exact Real.rpow_le_one (norm_nonneg _) (by linarith [abs_nonneg (‖u z + v z‖ - 1)]) hq.le
  have h3 := add_le_add h1 h2
  rw [integral_add_compl hm hvq] at h3
  have hi : Integrable (fun z => ‖u z + v z‖^q + ‖v z‖^q) μ := hfq.add hvq
  have h4 := integral_mono huq (hi.const_mul 4) (fun z => power_pair_point hq hq' (u z) (v z))
  rw [integral_const_mul,integral_add hfq hvq,hn] at h4
  linarith only [h3,h4]

omit [CompactSpace Ω] [T2Space Ω] [BorelSpace Ω] [TopologicalSpace Ω] [IsProbabilityMeasure μ] in
theorem power_scale (v : Ω → ℂ) (μ : Measure Ω) (q a : ℝ) (ha : 0 < a) :
    (∫ z, ‖a • v z‖^q ∂μ) = a^q * ∫ z, ‖v z‖^q ∂μ := by
  simp_rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,Real.mul_rpow ha.le (norm_nonneg _)]
  rw [integral_const_mul]

/-- Work at arbitrary scale.  When the input is zero the L² orthogonality
rules out cancellation of two nonzero summands. -/
theorem power_q_bound (hu : Continuous u) (hv : Continuous v)
    (ha : HasAnalyticOrbits μ (fun z => star (v z) * u z))
    (hq : 0 < q) (hq' : q ≤ 2)
    (htail : ∀ a : ℝ, 0 < a → (∫ z, ‖a • (u z + v z)‖^q ∂μ) = 1 →
      (∫ z in {z | 1 < |‖a • (u z + v z)‖ - 1| + ‖a • v z‖},
        1 + ‖a • (u z + v z)‖^q + ‖a • v z‖^q ∂μ) ≤ C) :
    (∫ z, ‖u z‖^q ∂μ) + (∫ z, ‖v z‖^q ∂μ) ≤
      (9 + 5*C) * (∫ z, ‖u z + v z‖^q ∂μ) := by
  let M := ∫ z, ‖u z + v z‖^q ∂μ
  have hM : 0 ≤ M := integral_nonneg fun _ => by positivity
  rcases hM.eq_or_lt with hz | hpos
  · have hfi : Integrable (fun z => ‖u z + v z‖^q) μ :=
      power_int ((hu.add hv).norm.rpow_const (fun _ => Or.inr hq.le))
    have hz' := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hfi).mp hz.symm
    have h20 : (∫ z, ‖u z + v z‖^2 ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz'] with z he
      change ‖u z + v z‖^q = 0 at he
      have hzero : ‖u z + v z‖ = 0 := by
        by_contra h
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)) q).ne' he
      simp [hzero]
    rw [← power_two_identity hu hv ha] at h20
    have aux {w : Ω → ℂ} (hw : Continuous w) (hw0 : (∫ z, ‖w z‖^2 ∂μ) = 0) :
        (∫ z, ‖w z‖^q ∂μ) = 0 := by
      have hw' := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity)
        (power_int (μ := μ) (hw.norm.pow 2))).mp hw0
      apply integral_eq_zero_of_ae
      filter_upwards [hw'] with z he
      change ‖w z‖^2 = 0 at he
      simp [sq_eq_zero_iff.mp he, Real.zero_rpow hq.ne']
    have hu0 : 0 ≤ ∫ z, ‖u z‖^2 ∂μ := integral_nonneg fun _ => by positivity
    have hv0 : 0 ≤ ∫ z, ‖v z‖^2 ∂μ := integral_nonneg fun _ => by positivity
    unfold M at hz
    rw [aux hu (by linarith),aux hv (by linarith),← hz]
    simp
  let a := M⁻¹ ^ q⁻¹
  have ha' : 0 < a := by unfold a; positivity
  have hn : (∫ z, ‖a • (u z + v z)‖^q ∂μ) = 1 := by
    rw [power_scale (fun z => u z + v z) μ q a ha']
    change a^q * M = 1
    rw [show a^q = M⁻¹ from Real.rpow_inv_rpow (inv_nonneg.mpr hM) hq.ne',
      inv_mul_cancel₀ hpos.ne']
  have h := power_q_normalized (μ := μ) (u := fun z => a • u z) (v := fun z => a • v z)
    (continuous_const.smul hu) (continuous_const.smul hv) hq hq'
    (by simpa only [smul_add] using hn)
    (by simpa only [smul_add] using htail a ha' hn)
  rw [power_scale u μ q a ha', power_scale v μ q a ha'] at h
  rw [power_scale (fun z => u z + v z) μ q a ha'] at hn
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos ha' q)
  rw [mul_add,mul_left_comm,hn,mul_one]
  exact h

end Riesz
