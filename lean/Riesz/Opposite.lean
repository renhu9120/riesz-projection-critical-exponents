import Riesz.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Changing the intermediate exponent

The parameter estimate uses tangent inequalities for the exponential at both
ends of the exponent interval. This avoids differentiating under an integral.
-/

noncomputable section
open MeasureTheory
namespace Riesz

/-- Tangent inequality for the exponential in power coordinates. -/
private theorem opp_tangent (a b : ℝ) {y : ℝ} (hy : 0 < y) :
    y ^ a * (b - a) * Real.log y ≤ y ^ b - y ^ a := by
  have h := Real.add_one_le_exp ((b - a) * Real.log y)
  have k := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hy.le a)
  rw [Real.rpow_def_of_pos hy, ← Real.exp_add,
    show Real.log y * a + (b - a) * Real.log y = Real.log y * b by ring,
    ← Real.rpow_def_of_pos hy, ← Real.rpow_def_of_pos hy] at k
  linarith only [k]

/-- Monotonicity includes the value at y=0. -/
theorem opp_J_mono {s t y : ℝ} (hs : 0 < s) (hst : s ≤ t) (hy : 0 ≤ y) :
    J s y ≤ J t y := by
  have ht := hs.trans_le hst
  unfold J
  rw [div_le_div_iff₀ hs ht]
  rcases hy.eq_or_lt with hz | hy
  · rw [← hz, Real.zero_rpow hs.ne', Real.zero_rpow ht.ne']
    linarith
  have h1 := opp_tangent s 0 hy
  rw [Real.rpow_zero] at h1
  have h2 := opp_tangent s t hy
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hst),
    mul_le_mul_of_nonneg_left h2 hs.le]

private theorem opp_secant {s t y : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (hy : 0 < y) :
    J t y - J s y ≤ (t - s) * ((y ^ t - 1) * Real.log y) := by
  have hs0 : 0 < s := by linarith
  have ht : 1 ≤ t := hs.trans hst
  have h1 := opp_tangent 0 s hy
  rw [Real.rpow_zero] at h1
  have h2 := opp_tangent t s hy
  have hn : 0 ≤ J t y - J s y := sub_nonneg.mpr (opp_J_mono hs0 hst hy.le)
  refine (le_mul_of_one_le_left hn ht).trans ?_
  apply le_of_mul_le_mul_left _ hs0
  unfold J
  have ht0 : t ≠ 0 := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hst),
    mul_le_mul_of_nonneg_left h2 hs0.le]

private theorem opp_near {t y : ℝ} (ht : 1 ≤ t) (htu : t ≤ 2)
    (hy : 1/2 ≤ y) (hy2 : y ≤ 2) :
    (y ^ t - 1) * Real.log y ≤ 6 * |y-1|^2 := by
  have hy0 : 0 < y := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hu := Real.log_le_sub_one_of_pos hy0
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hy0)
  rw [Real.log_inv] at hl
  have hl' := mul_le_mul_of_nonneg_right hl hy0.le
  rw [sub_mul, inv_mul_cancel₀ hy0.ne', one_mul] at hl'
  rw [sq_abs]
  rcases le_total y 1 with h | h
  · have hpow := Real.rpow_le_rpow_of_exponent_ge hy0 h htu
    rw [Real.rpow_two] at hpow
    have hlog := Real.log_nonpos hy0.le h
    have hlog' : -Real.log y ≤ 2 * (1-y) := by nlinarith
    have hpow' : 1 - y ^ t ≤ 3 * (1 - y) := by nlinarith
    linarith only [mul_le_mul hpow' hlog' (neg_nonneg.mpr hlog)
      (show 0 ≤ 3 * (1-y) by linarith)]
  · have hpow := Real.rpow_le_rpow_of_exponent_le h htu
    rw [Real.rpow_two] at hpow
    have hpow' : y ^ t - 1 ≤ 3 * (y - 1) := by nlinarith
    have hlog' : Real.log y ≤ 2 * (y - 1) := by linarith
    linarith only [mul_le_mul hpow' hlog' (Real.log_nonneg h)
      (show 0 ≤ 3 * (y-1) by linarith)]

private theorem opp_small {s t y : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (hy : 0 ≤ y)
    (hy2 : y ≤ 1/2) : J t y - J s y ≤ (t-s) * (6 * |y-1|^2) := by
  have hs0 : 0 < s := by linarith
  have ht := hs0.trans_le hst
  have hpow : y ^ t ≤ y ^ s := by
    rcases hy.eq_or_lt with hz | hpos
    · rw [← hz, Real.zero_rpow hs0.ne', Real.zero_rpow ht.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hpos (by linarith) hst
  have haux : J t y - J s y ≤ t-s := by
    unfold J
    field_simp
    have hmul : 1 ≤ t * s := one_le_mul_of_one_le_of_one_le (hs.trans hst) hs
    linarith only [mul_le_mul_of_nonneg_right hpow hs0.le,
      mul_nonneg (sub_nonneg.mpr hst) (Real.rpow_nonneg hy s),
      mul_le_mul_of_nonneg_left hmul (sub_nonneg.mpr hst)]
  refine haux.trans (le_mul_of_one_le_right (sub_nonneg.mpr hst) ?_)
  rw [sq_abs]
  nlinarith

private theorem opp_large {q t δ y : ℝ} (hδ : 0 < δ) (ht : t ≤ q-δ)
    (hq : q ≤ 2) (hq0 : 0 ≤ q) (hy : 2 ≤ y) :
    (y ^ t - 1) * Real.log y ≤ (4/δ) * |y-1|^q := by
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 δ)
  rw [Real.log_rpow hy0] at hlog
  have hpow : y ^ t * y ^ δ ≤ y ^ q := by
    rw [← Real.rpow_add hy0]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  have hbound : y ^ q ≤ 4 * |y-1|^q := by
    have h1 := Real.rpow_le_rpow hy0.le
      (show y ≤ 2 * |y-1| by rw [abs_of_nonneg (sub_nonneg.mpr hy1)]; linarith) hq0
    rw [Real.mul_rpow (by norm_num) (abs_nonneg _)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hq
    rw [Real.rpow_two] at h2
    norm_num at h2
    exact h2
  apply le_of_mul_le_mul_left _ hδ
  rw [← mul_assoc δ (4 / δ), mul_div_cancel₀ _ hδ.ne']
  linarith only [mul_le_mul_of_nonneg_left (show δ * Real.log y ≤ y ^ δ by linarith)
      (Real.rpow_nonneg hy0.le t), hpow, hbound, mul_nonneg hδ.le (Real.log_nonneg hy1)]

def oppConstant (δ : ℝ) := 6 + 4 / δ

theorem oppConstant_pos {δ : ℝ} (hδ : 0 < δ) : 0 < oppConstant δ := by
  unfold oppConstant
  positivity

/-- Parameter variation on the full nonnegative real axis with explicit constant. -/
theorem opp_J_bound {q s t δ y : ℝ} (hq : q ≤ 2) (hδ : 0 < δ)
    (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ q - δ) (hy : 0 ≤ y) :
    |J t y - J s y| ≤ oppConstant δ * (t-s) * rho q |y-1| := by
  have hq0 : 0 < q := by linarith
  have hst0 := sub_nonneg.mpr hst
  rw [abs_of_nonneg (sub_nonneg.mpr (opp_J_mono (by linarith : 0 < s) hst hy)),
    mul_comm (oppConstant δ), mul_assoc]
  rcases le_total y 2 with h | h
  · have hy1 : |y-1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hpow : |y-1|^2 ≤ |y-1|^q := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg _) hy1 hq
        (by intro _ he; norm_num at he)
    rw [rho, min_eq_left hpow]
    have h6 : 6 ≤ oppConstant δ := le_add_of_nonneg_right (by positivity)
    have ha : J t y - J s y ≤ (t-s) * (6 * |y-1|^2) := by
      rcases le_total y (1/2) with hsm | hsm
      · exact opp_small hs hst hy hsm
      · exact (opp_secant hs hst (by linarith : 0 < y)).trans
          (mul_le_mul_of_nonneg_left (opp_near (hs.trans hst) (by linarith) hsm h) hst0)
    exact ha.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h6 (sq_nonneg _)) hst0)
  · have hy1 : 1 ≤ |y-1| := (by linarith : 1 ≤ y-1).trans (le_abs_self _)
    have hpow : |y-1|^q ≤ |y-1|^2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hy1 hq
    rw [rho,min_eq_right hpow]
    have h4 : 4/δ ≤ oppConstant δ := le_add_of_nonneg_left (by norm_num)
    exact (opp_secant hs hst (by linarith : 0 < y)).trans (mul_le_mul_of_nonneg_left
      ((opp_large hδ ht hq hq0.le h).trans
        (mul_le_mul_of_nonneg_right h4 (by positivity))) hst0)

section ELpBridge
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {v u : Ω → ℂ} {p t : ℝ}

theorem opp_memLp_of_moment (hp : 0 < p) (hv : Measurable v)
    (hv' : Integrable (fun z => ‖v z‖ ^ p) μ) :
    MemLp v (ENNReal.ofReal p) μ := by
  have h0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  apply (integrable_norm_rpow_iff hv.aestronglyMeasurable h0 ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hp.le]
  exact hv'

theorem opp_moment_of_memLp (hp : 0 < p) (hv : MemLp v (ENNReal.ofReal p) μ) :
    Integrable (fun z => ‖v z‖ ^ p) μ := by
  have h := hv.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h
  exact h

theorem opp_moment_eq (hp : 0 < p) (hv : MemLp v (ENNReal.ofReal p) μ) :
    (∫ z, ‖v z‖ ^ p ∂μ) = (eLpNorm v (ENNReal.ofReal p) μ).toReal ^ p := by
  have hn : 0 ≤ ∫ z, ‖v z‖ ^ p ∂μ := integral_nonneg fun _ => by positivity
  rw [hv.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal
    (Real.rpow_nonneg hn _), Real.rpow_inv_rpow hn hp.ne']

/-- Convert a genuine eLpNorm comparison into the raw moment bound used below. -/
theorem opp_moment_le (hp : 0 < p) (ht : 0 < t)
    (hv : MemLp v (ENNReal.ofReal p) μ) (hu : MemLp u (ENNReal.ofReal t) μ)
    (h : eLpNorm v (ENNReal.ofReal p) μ ≤ eLpNorm u (ENNReal.ofReal t) μ) :
    (∫ z, ‖v z‖ ^ p ∂μ) ≤ (∫ z, ‖u z‖ ^ t ∂μ) ^ (p/t) := by
  rw [opp_moment_eq hp hv, opp_moment_eq ht hu, ← Real.rpow_mul ENNReal.toReal_nonneg,
    mul_div_cancel₀ _ ht.ne']
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hu.2.ne h) hp.le

end ELpBridge

section Integral
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {u g : Ω → ℂ} {q s t δ p E K : ℝ}

private theorem opp_int_J {s : ℝ} (h : Integrable (fun z => ‖u z‖ ^ s) μ) :
    (∫ z, J s ‖u z‖ ∂μ) = ((∫ z, ‖u z‖ ^ s ∂μ) - 1) / s := by
  unfold J
  rw [integral_div, integral_sub h (integrable_const (1:ℝ))]
  simp

/-- Convert the contraction on all remaining coordinates to a comparison of
normalized moments. No lower bound on p, other than positivity, is needed. -/
theorem opp_change_output (hp : 0 < p) (hpt : p ≤ t)
    (hg : Integrable (fun z => ‖g z‖ ^ p) μ)
    (hu : Integrable (fun z => ‖u z‖ ^ t) μ)
    (hcont : (∫ z, ‖g z‖ ^ p ∂μ) ≤ (∫ z, ‖u z‖ ^ t ∂μ) ^ (p/t)) :
    (∫ z, J p ‖g z‖ ∂μ) ≤ (∫ z, J t ‖u z‖ ∂μ) := by
  let M := ∫ z, ‖u z‖ ^ t ∂μ
  have hm : 0 ≤ M := integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg _) _)
  have ht := hp.trans_le hpt
  have h1 := opp_J_mono hp hpt (Real.rpow_nonneg hm (1/t))
  unfold J at h1
  rw [← Real.rpow_mul hm, ← Real.rpow_mul hm, one_div_mul_eq_div,
    one_div_mul_cancel ht.ne', Real.rpow_one] at h1
  rw [opp_int_J hg, opp_int_J hu]
  exact (div_le_div_of_nonneg_right (sub_le_sub hcont le_rfl) hp.le).trans h1

theorem opp_change_parameter (hq : q ≤ 2) (hδ : 0 < δ)
    (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ q - δ)
    (hu : Integrable (fun z => ‖u z‖ ^ t) μ)
    (hus : Integrable (fun z => ‖u z‖ ^ s) μ)
    (hc : Integrable (fun z => rho q |‖u z‖ - 1|) μ) :
    (∫ z, J t ‖u z‖ ∂μ) - (∫ z, J s ‖u z‖ ∂μ) ≤
      oppConstant δ * (t-s) * (∫ z, rho q |‖u z‖ - 1| ∂μ) := by
  have ht' : Integrable (fun z => J t ‖u z‖) μ :=
    (hu.sub (integrable_const (1:ℝ))).div_const t
  have hs' : Integrable (fun z => J s ‖u z‖) μ :=
    (hus.sub (integrable_const (1:ℝ))).div_const s
  rw [← integral_sub ht' hs', ← integral_const_mul]
  have hdiff : Integrable (fun z => J t ‖u z‖ - J s ‖u z‖) μ := ht'.sub hs'
  exact integral_mono hdiff (hc.const_mul _) (fun z =>
    (le_abs_self _).trans (opp_J_bound hq hδ hs hst ht (norm_nonneg (u z))))

/-- The one-coordinate comparison, before averaging. -/
theorem opposite_one (hq : q ≤ 2) (hδ : 0 < δ) (hs : 1 ≤ s)
    (hst : s ≤ t) (ht : t ≤ q - δ) (hp : 0 < p) (hpt : p ≤ t)
    (hg : Integrable (fun z => ‖g z‖ ^ p) μ)
    (hu : Integrable (fun z => ‖u z‖ ^ t) μ)
    (hus : Integrable (fun z => ‖u z‖ ^ s) μ)
    (hc : Integrable (fun z => rho q |‖u z‖ - 1|) μ)
    (hcost : (∫ z, rho q |‖u z‖ - 1| ∂μ) ≤ K * E)
    (hcont : (∫ z, ‖g z‖ ^ p ∂μ) ≤ (∫ z, ‖u z‖ ^ t ∂μ) ^ (p/t)) :
    (∫ z, J p ‖g z‖ ∂μ) ≤
      -(1 - (∫ z, ‖u z‖ ^ s ∂μ)) / s + oppConstant δ * K * (t-s) * E := by
  have h := opp_change_parameter hq hδ hs hst ht hu hus hc
  rw [opp_int_J hus] at h
  have h' := mul_le_mul_of_nonneg_left hcost
    (mul_nonneg (oppConstant_pos hδ).le (sub_nonneg.mpr hst))
  rw [neg_sub]
  linarith only [h,h',opp_change_output hp hpt hg hu hcont]

/-- Uniform opposite estimate with the full sum of one-coordinate deficits. -/
theorem opposite_estimate {d : ℕ} (hd : 0 < d) (u : Fin d → Ω → ℂ)
    (hq : q ≤ 2) (hδ : 0 < δ) (hs : 1 ≤ b q) (hst : b q ≤ t) (ht : t ≤ q - δ)
    (hp : 0 < p) (hpt : p ≤ t)
    (hg : Integrable (fun z => ‖g z‖ ^ p) μ)
    (hu : ∀ j, Integrable (fun z => ‖u j z‖ ^ t) μ)
    (hus : ∀ j, Integrable (fun z => ‖u j z‖ ^ (b q)) μ)
    (hc : ∀ j, Integrable (fun z => rho q |‖u j z‖ - 1|) μ)
    (hcost : ∀ j, (∫ z, rho q |‖u j z‖ - 1| ∂μ) ≤ K * E)
    (hcont : ∀ j, (∫ z, ‖g z‖ ^ p ∂μ) ≤ (∫ z, ‖u j z‖ ^ t ∂μ) ^ (p/t)) :
    (∫ z, J p ‖g z‖ ∂μ) ≤
      -(∑ j, (1 - (∫ z, ‖u j z‖ ^ (b q) ∂μ))) / (d * b q) +
        oppConstant δ * K * (t - b q) * E := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    opposite_one hq hδ hs hst ht hp hpt hg (hu j) (hus j) (hc j) (hcost j) (hcont j)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_neg_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hd'
  rw [mul_add, show ∀ x : ℝ, (d : ℝ) * (x / (d * b q)) = x / b q by
    intro x
    have hb : 0 < b q := by linarith
    field_simp]
  exact h

end Integral
end Riesz
