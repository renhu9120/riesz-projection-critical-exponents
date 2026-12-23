import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Star.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Truncated analytic cancellation

An alternative proof of Lemma 3.2. Jensen's inequality for the analytic
function 1 - s W replaces the outer cutoff. The continuous majorant used
below also treats boundary zeros without passing an integral of a possibly
singular logarithm through Fubini.
-/

noncomputable section
namespace Riesz

open MeasureTheory Metric
open scoped ComplexConjugate

/-- A unit-circle version of Jensen's inequality, including boundary zeros. -/
theorem jensen_unit_nonneg {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (closedBall 0 |(1 : ℝ)|)) (h0 : F 0 = 1) :
    0 ≤ Real.circleAverage (fun z ↦ Real.log ‖F z‖) 0 1 := by
  have hc : (0 : ℂ) ∈ closedBall 0 |(1 : ℝ)| := by simp
  have ht := (hF 0 hc).meromorphicTrailingCoeffAt_of_ne_zero (by simp [h0])
  rw [MeromorphicOn.circleAverage_log_norm one_ne_zero hF.meromorphicOn, ht, h0]
  simp only [norm_one, Real.log_one, mul_zero, add_zero]
  apply finsum_nonneg
  intro u
  by_cases hu : u ∈ closedBall (0 : ℂ) |(1 : ℝ)|
  · have hD : 0 ≤ MeromorphicOn.divisor F (closedBall 0 |(1 : ℝ)|) u :=
      MeromorphicOn.AnalyticOnNhd.divisor_nonneg hF u
    apply mul_nonneg (Int.cast_nonneg hD)
    by_cases h : u = 0
    · simp [h]
    rw [one_mul, Real.log_inv]
    apply neg_nonneg.mpr
    exact Real.log_nonpos (norm_nonneg _) (by simpa [mem_closedBall, dist_eq_norm] using hu)
  · rw [MeromorphicOn.divisor_def, if_neg (fun a ↦ hu a.2)]
    simp

/-- A quadratic majorant close to zero and a logarithmic one at infinity. -/
def cancellationMajorant (z : ℂ) : ℝ :=
  min (‖z‖ ^ 2 - z.re) (Real.log (1 + ‖z‖))

theorem continuous_cancellationMajorant : Continuous cancellationMajorant := by
  unfold cancellationMajorant
  exact (continuous_norm.pow 2 |>.sub Complex.continuous_re).min
    (((continuous_const (y := (1 : ℝ))).add (continuous_norm (E := ℂ))).log
      (fun z ↦ ne_of_gt (add_pos_of_pos_of_nonneg one_pos (norm_nonneg z))))

theorem log_one_sub_le_cancellationMajorant (z : ℂ) :
    Real.log ‖1 - z‖ ≤ cancellationMajorant z := by
  by_cases hz : 1 - z = 0
  · have : z = 1 := (sub_eq_zero.mp hz).symm
    subst z
    simpa [cancellationMajorant] using (Real.log_nonneg (show (1:ℝ) ≤ 1 + 1 by norm_num))
  have hpos := norm_pos_iff.mpr hz
  apply le_min
  · have h := Real.log_le_sub_one_of_pos (pow_pos hpos 2)
    rw [Real.log_pow] at h
    have he : ‖(1 : ℂ) - z‖ ^ 2 = 1 + ‖z‖ ^ 2 - 2 * z.re := by
      simp [Complex.sq_norm, Complex.normSq_sub]
    rw [he] at h
    norm_num at h
    linarith [sq_nonneg ‖z‖]
  · apply Real.log_le_log hpos
    simpa using norm_sub_le (1 : ℂ) z

theorem cancellation_circle_mean {W : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ W (closedBall 0 |(1 : ℝ)|)) (hz : W 0 = 0) (s : ℂ) :
    0 ≤ Real.circleAverage (fun z ↦ cancellationMajorant (s * W z)) 0 1 := by
  have hF : AnalyticOnNhd ℂ (fun z ↦ 1 - s * W z) (closedBall 0 |(1 : ℝ)|) :=
    analyticOnNhd_const.sub (analyticOnNhd_const.mul ha)
  have hc : ContinuousOn (fun z ↦ cancellationMajorant (s * W z))
      (sphere 0 |(1 : ℝ)|) :=
    continuous_cancellationMajorant.comp_continuousOn
      (continuousOn_const.mul (ha.continuousOn.mono sphere_subset_closedBall))
  refine (jensen_unit_nonneg hF (by simp [hz])).trans ?_
  apply Real.circleAverage_mono
    (circleIntegrable_log_norm_meromorphicOn (hF.mono sphere_subset_closedBall).meromorphicOn)
    hc.circleIntegrable'
  exact fun z _ ↦ log_one_sub_le_cancellationMajorant (s * W z)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Analytic orbits of a measure-preserving circle action. The rotation is
only needed on the circle, and no group law is required. -/
def HasAnalyticOrbits (μ : Measure Ω) (W : Ω → ℂ) : Prop :=
  ∃ (R : ℝ → Ω → Ω) (F : Ω → ℂ → ℂ),
    (∀ θ, MeasurePreserving (R θ) μ μ) ∧
    (∀ x, AnalyticOnNhd ℂ (F x) (closedBall 0 |(1 : ℝ)|)) ∧
    (∀ x, F x 0 = 0) ∧
    (∀ x θ, F x (circleMap 0 1 θ) = W (R θ x)) ∧
    Measurable (Function.uncurry R)


/-- Verification for Fourier slices. In the selected variable k is a sum
of negative powers, and g is a sum of nonnegative powers. There is no
uniform support-size assumption. -/
theorem hasAnalyticOrbits_of_fourier {k g : Ω → ℂ}
    (R : ℝ → Ω → Ω) (hr : ∀ θ, MeasurePreserving (R θ) μ μ)
    (hm : Measurable (Function.uncurry R))
    (hk : ∀ x, ∃ (A : Finset ℕ) (a : ℕ → ℂ), ∀ θ,
      k (R θ x) = ∑ n ∈ A, a n * star (circleMap 0 1 θ) ^ (n+1))
    (hg : ∀ x, ∃ (B : Finset ℕ) (b : ℕ → ℂ), ∀ θ,
      g (R θ x) = ∑ n ∈ B, b n * circleMap 0 1 θ ^ n) :
    HasAnalyticOrbits μ (fun x ↦ star (k x) * g x) := by
  let A x := (hk x).choose
  let a x := (hk x).choose_spec.choose
  have ha (x : Ω) (θ : ℝ) :
      k (R θ x) = ∑ n ∈ A x, a x n * star (circleMap 0 1 θ) ^ (n+1) :=
    (hk x).choose_spec.choose_spec θ
  let B x := (hg x).choose
  let b x := (hg x).choose_spec.choose
  have hb (x : Ω) (θ : ℝ) : g (R θ x) = ∑ n ∈ B x, b x n * circleMap 0 1 θ ^ n :=
    (hg x).choose_spec.choose_spec θ
  refine ⟨R, fun x z ↦ (∑ n ∈ A x, star (a x n) * z ^ (n+1)) *
    (∑ n ∈ B x, b x n * z ^ n), hr, ?_, ?_, ?_, hm⟩
  · intro x
    apply AnalyticOnNhd.mul
    · apply Finset.analyticOnNhd_fun_sum
      exact fun n _ ↦ analyticOnNhd_const.mul (analyticOnNhd_id.pow _)
    · apply Finset.analyticOnNhd_fun_sum
      exact fun n _ ↦ analyticOnNhd_const.mul (analyticOnNhd_id.pow _)
  · intro x
    simp
  · intro x θ
    simp only [ha, hb, star_sum, star_mul, star_pow, star_star, mul_comm]

section Compact
variable [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [T2Space Ω]
variable [IsProbabilityMeasure μ]

/-- A continuous image of a compact probability space is integrable. -/
private lemma cIntegrable {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {f : Ω → E} (hf : Continuous f) : Integrable f μ := by
  simpa using (hf.continuousOn.integrableOn_compact (μ := μ)
    (isCompact_univ : IsCompact (Set.univ : Set Ω)))

omit [T2Space Ω] in
/-- Fubini transfers the Jensen bound from single orbits to the full space. -/
theorem HasAnalyticOrbits.mean_nonneg {W : Ω → ℂ}
    (hW : HasAnalyticOrbits μ W) (hc : Continuous W) (s : ℂ) :
    0 ≤ ∫ x, cancellationMajorant (s * W x) ∂μ := by
  obtain ⟨R, F, hr, ha, hz, he, hm⟩ := hW
  let U (x : Ω) := cancellationMajorant (s * W x)
  have hU : Continuous U :=
    continuous_cancellationMajorant.comp (continuous_const.mul hc)
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hU.continuousOn
  let I := Set.uIoc (0 : ℝ) (2 * Real.pi)
  have hi : Integrable (Function.uncurry fun θ x ↦ U (R θ x))
      ((volume.restrict I).prod μ) := by
    haveI : IsFiniteMeasure (volume.restrict I) := by
      constructor
      rw [Measure.restrict_apply_univ]
      unfold I
      rw [Real.volume_uIoc]
      exact ENNReal.ofReal_lt_top
    exact (integrable_const K).mono' (hU.measurable.comp hm).aestronglyMeasurable
      (ae_of_all _ fun p ↦ hK (R p.1 p.2) (Set.mem_univ _))
  have heq : (∫ x, Real.circleAverage (fun z ↦ cancellationMajorant (s * F x z)) 0 1 ∂μ)
      = ∫ x, U x ∂μ := by
    simp_rw [Real.circleAverage_def, he, smul_eq_mul]
    change (∫ x, (2 * Real.pi)⁻¹ * (∫ θ in (0:ℝ)..2 * Real.pi, U (R θ x)) ∂μ) = _
    rw [integral_const_mul, ← intervalIntegral_integral_swap hi]
    have horb (θ : ℝ) : (∫ x, U (R θ x) ∂μ) = ∫ x, U x ∂μ := by
      rw [← integral_map (hr θ).measurable.aemeasurable hU.measurable.aestronglyMeasurable,
        (hr θ).map_eq]
    simp_rw [horb]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact inv_mul_cancel_left₀ (by positivity) _
  change 0 ≤ ∫ x, U x ∂μ
  rw [← heq]
  exact integral_nonneg fun x ↦ cancellation_circle_mean (ha x) (hz x) s

end Compact


/-- Optimization in a complex phase and a real scale simultaneously. -/
theorem cancellation_optimize {z : ℂ} {E M : ℝ}
    (hE : 0 ≤ E) (hM : 0 ≤ M)
    (h : ∀ s : ℂ, ‖s‖ ≤ 1 → (s*z).re ≤ ‖s‖^2 * E + M) :
    ‖z‖ ≤ 2 * Real.sqrt (E*M) + 4*M := by
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    positivity
  have hx := norm_pos_iff.mpr hz
  let a := 2 * (E + ‖z‖)
  have ha : 0 < a := by unfold a; positivity
  let s := conj z / (a : ℂ)
  have hs : ‖s‖ = ‖z‖ / a := by
    simp [s, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hb : ‖s‖ ≤ 1 := by
    rw [hs, div_le_iff₀ ha]
    unfold a
    linarith
  have hc : (s * z).re = ‖z‖^2 / a := by
    unfold s
    rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, Complex.div_ofReal_re,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hd := h s hb
  rw [hs, hc] at hd
  field_simp at hd
  have he : ‖z‖^2 ≤ 4 * (E + ‖z‖) * M := by
    apply le_of_mul_le_mul_left _ (show 0 < E + ‖z‖ by positivity)
    unfold a at hd
    nlinarith [mul_nonneg (norm_nonneg z) (sq_nonneg ‖z‖)]
  by_contra! hn
  have hh := mul_pos (sub_pos.mpr hn)
    (show 0 < ‖z‖ + 2 * Real.sqrt (E*M) by positivity)
  nlinarith [Real.sq_sqrt (mul_nonneg hE hM),
    mul_nonneg hM (Real.sqrt_nonneg (E*M))]

/-- Estimate on the exceptional set. No L² norm of k or g is used there. -/
theorem cancellationMajorant_le_bad {q : ℝ} (hq : 1 ≤ q)
    (k g s : ℂ) (hs : ‖s‖ ≤ 1) :
    cancellationMajorant (s * (star k * g)) ≤ 2 + ‖k‖^q + ‖g‖^q := by
  have hr (x : ℝ) (hx : 0 ≤ x) : x ≤ 1 + x^q := by
    rcases le_total x 1 with h | h
    · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg hx q))
    · linarith [Real.self_le_rpow_of_one_le h hq]
  have hprod : 1 + ‖s * (star k * g)‖ ≤ (1 + ‖k‖) * (1 + ‖g‖) := by
    simp only [norm_mul, norm_star]
    nlinarith [mul_le_mul_of_nonneg_right hs (mul_nonneg (norm_nonneg k) (norm_nonneg g)),
      norm_nonneg k, norm_nonneg g]
  apply (min_le_right _ _).trans
  apply (Real.log_le_log (by positivity) hprod).trans
  rw [Real.log_mul (by positivity) (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + ‖k‖ by positivity),
    Real.log_le_sub_one_of_pos (show 0 < 1 + ‖g‖ by positivity),
    hr ‖k‖ (norm_nonneg _), hr ‖g‖ (norm_nonneg _)]

/-- The abstract integral estimate, for a single analytic product W.
Only the truncated L² estimate and a tail majorization are inputs. -/
theorem cancellation_of_mean
    {B : Set Ω} (hB : MeasurableSet B) {W : Ω → ℂ} {U : Ω → ℝ}
    {E M : ℝ} (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hW : IntegrableOn W B μ)
    (hW₂ : IntegrableOn (fun x ↦ ‖W x‖^2) B μ)
    (hU : IntegrableOn U Bᶜ μ)
    (hgood : (∫ x in B, ‖W x‖^2 ∂μ) ≤ E)
    (hbad : (∫ x in Bᶜ, U x ∂μ) ≤ M)
    (hdom : ∀ s : ℂ, ‖s‖ ≤ 1 → ∀ x ∈ Bᶜ, cancellationMajorant (s * W x) ≤ U x)
    (hInt : ∀ s : ℂ, Integrable (fun x ↦ cancellationMajorant (s * W x)) μ)
    (hMean : ∀ s : ℂ, 0 ≤ ∫ x, cancellationMajorant (s * W x) ∂μ) :
    ‖∫ x in B, W x ∂μ‖ ≤ 2 * Real.sqrt (E*M) + 4*M := by
  apply cancellation_optimize hE hM
  intro s hs
  have hSW : Integrable (fun x ↦ s * W x) (μ.restrict B) :=
    Integrable.const_mul hW s
  have hre : (∫ x in B, (s * W x).re ∂μ) = (s * ∫ x in B, W x ∂μ).re := by
    have hr : (∫ x in B, (s * W x).re ∂μ) = (∫ x in B, s * W x ∂μ).re :=
      integral_re hSW
    rw [hr, integral_const_mul]
  have hi : Integrable (fun x ↦ ‖s‖^2 * ‖W x‖^2) (μ.restrict B) :=
    Integrable.const_mul hW₂ _
  have hj : Integrable (fun x ↦ (s * W x).re) (μ.restrict B) := hSW.re
  have h₁ : (∫ x in B, cancellationMajorant (s * W x) ∂μ)
      ≤ ∫ x in B, ‖s‖^2 * ‖W x‖^2 - (s * W x).re ∂μ := by
    apply integral_mono (hInt s).integrableOn (hi.sub hj)
    intro x
    simp only [cancellationMajorant, norm_mul, mul_pow]
    exact min_le_left _ _
  rw [integral_sub hi hj, integral_const_mul, hre] at h₁
  have h₂ := setIntegral_mono_on (hInt s).integrableOn hU hB.compl (hdom s hs)
  have h₃ := hMean s
  rw [← integral_add_compl hB (hInt s)] at h₃
  linarith [mul_le_mul_of_nonneg_left hgood (sq_nonneg ‖s‖)]

section CompactProducts
variable [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [T2Space Ω]
variable [IsProbabilityMeasure μ]

/-- A one-coordinate cancellation estimate with explicit uniform constants. -/
theorem cancellation_product {B : Set Ω} (hB : MeasurableSet B)
    {q : ℝ} (hq : 1 ≤ q) {E M : ℝ} (hE : 0 ≤ E) (hM : 0 ≤ M)
    {k g : Ω → ℂ} (hk : Continuous k) (hg : Continuous g)
    (ha : HasAnalyticOrbits μ (fun x ↦ star (k x) * g x))
    (hgood : (∫ x in B, ‖star (k x) * g x‖^2 ∂μ) ≤ E)
    (hbad : (∫ x in Bᶜ, 2 + ‖k x‖^q + ‖g x‖^q ∂μ) ≤ M) :
    ‖∫ x in B, star (k x) * g x ∂μ‖ ≤ 2 * Real.sqrt (E*M) + 4*M := by
  have hW : Continuous (fun x ↦ star (k x) * g x) := hk.star.mul hg
  have hc : Continuous (fun x ↦ 2 + ‖k x‖^q + ‖g x‖^q) := by
    have hq' : 0 ≤ q := by linarith
    exact (continuous_const.add (hk.norm.rpow_const (fun _ ↦ Or.inr hq'))).add
      (hg.norm.rpow_const (fun _ ↦ Or.inr hq'))
  refine cancellation_of_mean hB hE hM (cIntegrable hW).integrableOn
    (cIntegrable (hW.norm.pow 2)).integrableOn (cIntegrable hc).integrableOn hgood hbad
    (fun s hs x _ ↦ cancellationMajorant_le_bad hq (k x) (g x) s hs) ?_ (ha.mean_nonneg hW)
  exact fun _ ↦ cIntegrable (continuous_cancellationMajorant.comp (continuous_const.mul hW))

/-- Summing the coordinate estimates for h = f - g = ∑ k_j. -/
theorem truncated_cancellation {B : Set Ω} (hB : MeasurableSet B)
    {q : ℝ} (hq : 1 ≤ q) {E M : ℝ} (hE : 0 ≤ E) (hM : 0 ≤ M)
    {d : ℕ} {k : Fin d → Ω → ℂ} {f g : Ω → ℂ}
    (hk : ∀ j, Continuous (k j)) (hg : Continuous g)
    (hsum : ∀ z, f z - g z = ∑ j, k j z)
    (ha : ∀ j, HasAnalyticOrbits μ (fun z ↦ star (k j z) * g z))
    (hgood : ∀ j, (∫ z in B, ‖star (k j z) * g z‖^2 ∂μ) ≤ E)
    (hbad : ∀ j, (∫ z in Bᶜ, 2 + ‖k j z‖^q + ‖g z‖^q ∂μ) ≤ M) :
    ‖∫ z in B, star (f z - g z) * g z ∂μ‖ ≤
      (d : ℝ) * (2 * Real.sqrt (E*M) + 4*M) := by
  have hint (j : Fin d) : Integrable (fun z ↦ star (k j z) * g z) (μ.restrict B) :=
    (cIntegrable (μ := μ) ((hk j).star.mul hg)).integrableOn
  simp_rw [hsum, star_sum, Finset.sum_mul]
  rw [integral_finset_sum _ (fun j _ ↦ hint j)]
  refine (norm_sum_le _ _).trans ?_
  simpa [mul_add] using Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
    cancellation_product hB hq hE hM (hk j) hg (ha j) (hgood j) (hbad j)

end CompactProducts
end Riesz
