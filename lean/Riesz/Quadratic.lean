import Riesz.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic estimate (Proposition 4.1)

Use the exact displacement y = ‖f‖ - ‖g‖.  It satisfies |y| ≤ ‖f-g‖ and
x + y = ‖f‖ - 1, so no linearization of the complex modulus is needed.
-/

noncomputable section
open MeasureTheory Set
namespace Riesz

/-- The constant depends only on the gap, uniformly for 4/3 ≤ q ≤ 2. -/
def quadRate (γ : ℝ) : ℝ := min (γ / 9) (1 / 6)

theorem quadRate_pos {γ : ℝ} (hγ : 0 < γ) : 0 < quadRate γ := by
  unfold quadRate
  exact lt_min (by positivity) (by norm_num)

theorem quad_identity (p q x y H : ℝ) (hq : 1 < q) :
    (p - 2) * x ^ 2 + (2 - q) * (x + y) ^ 2 - H ^ 2 =
      (p + q / (q - 1) - 4) * x ^ 2 -
        (q - 1) * (y - (2 - q) / (q - 1) * x) ^ 2 - (H ^ 2 - y ^ 2) := by
  have hd : q - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem quad_coercivity {p q γ : ℝ} (hγ : 0 < γ) (hq : 4 / 3 ≤ q) (hu : q ≤ 2)
    (hp : p + q / (q - 1) ≤ 4 - γ) (x y H : ℝ) (hy : |y| ≤ H) :
    (p - 2) * x ^ 2 + (2 - q) * (x + y) ^ 2 - H ^ 2 ≤
      -quadRate γ * (x ^ 2 + H ^ 2) := by
  have hq1 : 1 < q := by linarith
  rw [quad_identity p q x y H hq1]
  let r := (2 - q) / (q - 1)
  have hr : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hr2 : r ≤ 2 := (div_le_iff₀ (by linarith : 0 < q - 1)).2 (by linarith)
  have hrr : r ^ 2 ≤ 4 := by nlinarith
  have hH : 0 ≤ H ^ 2 - y ^ 2 := by
    have h := abs_le.mp hy
    nlinarith [h.1, h.2]
  have hxy : x ^ 2 + H ^ 2 ≤
      9 * x ^ 2 + 2 * (y - r * x) ^ 2 + (H ^ 2 - y ^ 2) := by
    nlinarith only [mul_le_mul_of_nonneg_right hrr (sq_nonneg x),
      sq_nonneg (y - 2 * r * x)]
  have hc : 0 < quadRate γ := quadRate_pos hγ
  have hc1 : 9 * quadRate γ ≤ γ := by
    linarith only [show quadRate γ ≤ γ / 9 from min_le_left _ _]
  have hc2 : quadRate γ ≤ 1 / 6 := min_le_right _ _
  have h1 := mul_le_mul_of_nonneg_right (show p + q / (q-1) - 4 ≤
    -(9 * quadRate γ) by linarith) (sq_nonneg x)
  have h2 := mul_le_mul_of_nonneg_right (show 2 * quadRate γ ≤ q - 1 by linarith)
    (sq_nonneg (y - r * x))
  have h3 := mul_le_mul_of_nonneg_right (show quadRate γ ≤ 1 by linarith) hH
  have h4 := mul_le_mul_of_nonneg_left hxy hc.le
  dsimp [r] at h2 h4
  linarith only [h1,h2,h3,h4]

private theorem quad_mvt {f f' : ℝ → ℝ} {r C x : ℝ} (hr : 0 ≤ r) (hx : |x - 1| ≤ r)
    (hd : ∀ z, |z - 1| ≤ r → HasDerivAt f (f' z) z)
    (hb : ∀ z, |z - 1| ≤ r → |f' z| ≤ C) : |f x - f 1| ≤ C * |x - 1| := by
  let s := Icc (1 - r) (1 + r)
  have mem (z : ℝ) : z ∈ s ↔ |z - 1| ≤ r := by
    rw [abs_le]
    change 1 - r ≤ z ∧ z ≤ 1 + r ↔ _
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have h1 : (1 : ℝ) ∈ s := (mem 1).2 (by simpa using hr)
  have hs : Convex ℝ s := convex_Icc _ _
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := C)
    (fun z hz => (hd z ((mem z).1 hz)).hasDerivWithinAt)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hb z ((mem z).1 hz))
    h1 ((mem x).2 hx)
  simpa only [Real.norm_eq_abs] using h

/-- Uniform elementary estimate for s ∈ (0,2]. -/
private theorem quad_real_pow {s x τ : ℝ} (hs : 0 < s) (hs2 : s ≤ 2)
    (hτ : τ ≤ 1 / 4) (hx : |x - 1| ≤ τ) :
    |x ^ (s - 2) - 1| ≤ 12 * τ := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hx0 : 0 < x := by linarith
  have ht : 0 ≤ τ := le_trans (abs_nonneg _) hx
  have hxx : 1 / 4 ≤ x ^ 2 := by nlinarith
  have hh : |x ^ 2 - 1| ≤ 3 * τ := by
    rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, abs_mul, mul_comm (3 : ℝ)]
    exact mul_le_mul hx (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) ht
  have hx2 : |x ^ (-(2:ℝ)) - 1| ≤ 12 * τ := by
    rw [Real.rpow_neg hx0.le, Real.rpow_two, inv_eq_one_div,
      div_sub_one (by positivity : x ^ 2 ≠ 0), abs_div, abs_sub_comm 1, abs_of_pos (by positivity : 0 < x^2)]
    exact (div_le_iff₀ (by positivity : 0 < x^2)).2 (by nlinarith)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx2
  rw [abs_le]
  rcases le_total 1 x with h | h
  · have ha := Real.rpow_le_rpow_of_exponent_le h (show -(2:ℝ) ≤ s-2 by linarith)
    have hb := Real.rpow_le_rpow_of_exponent_le h (show s-2 ≤ 0 by linarith)
    rw [Real.rpow_zero] at hb
    constructor <;> linarith
  · have ha := Real.rpow_le_rpow_of_exponent_ge hx0 h (show -(2:ℝ) ≤ s-2 by linarith)
    have hb := Real.rpow_le_rpow_of_exponent_ge hx0 h (show s-2 ≤ 0 by linarith)
    rw [Real.rpow_zero] at hb
    constructor <;> linarith

private theorem quad_J_deriv (s x : ℝ) (hs : 0 < s) (hx : 0 < x) :
    HasDerivAt (J s) (x ^ (s - 1)) x := by
  have h := ((Real.hasDerivAt_rpow_const (x := x) (p := s) (Or.inl hx.ne')).sub_const 1).div_const s
  rw [mul_div_cancel_left₀ _ hs.ne'] at h
  exact h

private theorem quad_deriv_error {s x τ : ℝ} (hs : 0 < s) (hs2 : s ≤ 2)
    (hτ : τ ≤ 1 / 4) (hx : |x - 1| ≤ τ) :
    |x ^ (s - 1) - 1 - (s - 1) * (x - 1)| ≤ 12 * τ * |x - 1| := by
  let f := fun y : ℝ => y ^ (s - 1) - 1 - (s - 1) * (y - 1)
  let f' := fun y : ℝ => (s - 1) * (y ^ (s - 2) - 1)
  have hd (y : ℝ) (hy : |y - 1| ≤ τ) : HasDerivAt f (f' y) y := by
    have hy0 : 0 < y := by linarith [(abs_le.mp hy).1]
    have h := ((Real.hasDerivAt_rpow_const (x := y) (p := s - 1)
      (Or.inl hy0.ne')).sub_const 1).sub (((hasDerivAt_id' y).sub_const 1).const_mul (s - 1))
    convert h using 1
    simp only [show s - 1 - 1 = s - 2 by ring]
    ring
  have hb (y : ℝ) (hy : |y - 1| ≤ τ) : |f' y| ≤ 12 * τ := by
    unfold f'
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul
      (show |s - 1| ≤ 1 from abs_le.mpr ⟨by linarith, by linarith⟩)
      (quad_real_pow hs hs2 hτ hy) (abs_nonneg _) zero_le_one
  have h := quad_mvt (le_trans (abs_nonneg _) hx) hx hd hb
  simpa [f] using h

/-- Uniform Taylor bound right down to p approaching zero. -/
theorem quad_taylor {s x τ : ℝ} (hs : 0 < s) (hs2 : s ≤ 2)
    (hτ : τ ≤ 1 / 4) (hx : |x - 1| ≤ τ) :
    |2 * J s x - (x^2 - 1 + (s - 2) * (x - 1)^2)| ≤ 24 * τ * (x - 1)^2 := by
  let f := fun y : ℝ => 2 * J s y - (y^2 - 1 + (s - 2) * (y - 1)^2)
  let f' := fun y : ℝ => 2 * (y ^ (s - 1) - 1 - (s - 1) * (y - 1))
  have hd (y : ℝ) (hy : |y - 1| ≤ |x - 1|) : HasDerivAt f (f' y) y := by
    have hy0 : 0 < y := by linarith [(abs_le.mp hy).1]
    have h := ((quad_J_deriv s y hs hy0).const_mul 2).sub
      (((hasDerivAt_pow 2 y).sub_const 1).add
        ((((hasDerivAt_id' y).sub_const 1).pow 2).const_mul (s - 2)))
    convert h using 1
    dsimp [f']
    norm_num
    ring
  have hb (y : ℝ) (hy : |y - 1| ≤ |x - 1|) : |f' y| ≤ 2 * (12 * τ * |x - 1|) := by
    unfold f'
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((quad_deriv_error hs hs2 hτ (hy.trans hx)).trans
      (mul_le_mul_of_nonneg_left hy (mul_nonneg (by norm_num) ((abs_nonneg _).trans hx))))
      (by norm_num)
  have h := quad_mvt (abs_nonneg (x-1)) le_rfl hd hb
  have h0 : f 1 = 0 := by simp [f,J]
  rw [h0, sub_zero, show 2 * (12 * τ * |x - 1|) * |x - 1| =
    24 * τ * (x - 1)^2 by rw [← sq_abs (x - 1)]; ring] at h
  exact h

private theorem quad_J_le {p q t : ℝ} (hp : 0 < p) (hpq : p ≤ q) (ht : 1 ≤ t) :
    J p t ≤ J q t := by
  have hq := hp.trans_le hpq
  let F := fun x : ℝ => J q x - J p x
  have hd (x : ℝ) (hx : x ∈ Ici (1:ℝ)) :
      HasDerivAt F (x ^ (q - 1) - x ^ (p - 1)) x := by
    have h : 0 < x := lt_of_lt_of_le zero_lt_one hx
    exact (quad_J_deriv q x hq h).sub (quad_J_deriv p x hp h)
  have hm : MonotoneOn F (Ici (1:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx1 : x ∈ Ici (1:ℝ) := interior_subset hx
      rw [(hd x hx1).deriv]
      exact sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have h := hm self_mem_Ici (show t ∈ Ici (1:ℝ) from ht) ht
  have h0 : F 1 = 0 := by simp [F,J]
  rw [h0] at h
  exact sub_nonneg.mp h

/-- Bad-set estimate, independent of the distance of p from zero. -/
theorem quad_bad {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : 1 ≤ q) (f g : ℂ) :
    J p ‖g‖ - J q ‖f‖ ≤ 1 + ‖g‖ ^ q := by
  have hq0 : 0 < q := by linarith
  have hf : -1 ≤ J q ‖f‖ := by
    unfold J
    exact (le_div_iff₀ hq0).2 (by linarith [Real.rpow_nonneg (norm_nonneg f) q])
  have hg : J p ‖g‖ ≤ ‖g‖ ^ q := by
    rcases le_total ‖g‖ 1 with h | h
    · have hpow := Real.rpow_le_one (norm_nonneg g) h hp.le
      exact le_trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpow) hp.le)
        (Real.rpow_nonneg (norm_nonneg g) q)
    · refine (quad_J_le hp hpq h).trans ?_
      unfold J
      exact (div_le_iff₀ hq0).2 (by
        nlinarith [Real.rpow_nonneg (norm_nonneg g) q])
  linarith

private theorem quad_norm (f g : ℂ) :
    ‖f‖^2 = ‖g‖^2 + 2 * (star (f - g) * g).re + ‖f - g‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

private theorem quad_p_le {p q γ : ℝ} (hγ : 0 < γ) (hq : 4 / 3 ≤ q)
    (hp : p + q / (q - 1) ≤ 4 - γ) : p ≤ q := by
  have h : 4 - q ≤ q / (q - 1) :=
    (le_div_iff₀ (by linarith : 0 < q - 1)).2 (by nlinarith [sq_nonneg (q - 2)])
  linarith

/-- Local loss on the good set; the only unsigned error left is the cross integral. -/
theorem quad_good {p q γ τ : ℝ} (hγ : 0 < γ) (hq : 4 / 3 ≤ q) (hu : q ≤ 2)
    (hp : 0 < p) (hgap : p + q / (q - 1) ≤ 4 - γ)
    (hτ : τ ≤ 1 / 4) (hsmall : 144 * τ ≤ quadRate γ)
    (f g : ℂ) (hf : |‖f‖ - 1| ≤ τ) (hg : |‖g‖ - 1| ≤ τ) :
    J p ‖g‖ - J q ‖f‖ ≤
      -(quadRate γ / 4) * ((‖g‖ - 1)^2 + ‖f - g‖^2) - (star (f-g) * g).re := by
  have h1 := (abs_le.mp (quad_taylor hp ((quad_p_le hγ hq hgap).trans hu) hτ hg)).2
  have h2 := (abs_le.mp (quad_taylor (by linarith : 0 < q) hu hτ hf)).1
  have h3 := quad_coercivity hγ hq hu hgap (‖g‖ - 1) (‖f‖ - ‖g‖)
    ‖f - g‖ (abs_norm_sub_norm_le f g)
  have he : (‖f‖ - 1)^2 ≤ 2 * ((‖g‖ - 1)^2 + ‖f - g‖^2) := by
    have hy := abs_le.mp (abs_norm_sub_norm_le f g)
    have hy2 : (‖f‖ - ‖g‖)^2 ≤ ‖f - g‖^2 := by nlinarith [hy.1,hy.2]
    nlinarith only [hy2, sq_nonneg ((‖g‖ - 1) - (‖f‖ - ‖g‖))]
  have ht : 0 ≤ τ := (abs_nonneg _).trans hf
  have he1 := mul_le_mul_of_nonneg_left he ht
  have he2 := mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ (‖g‖ - 1)^2 + ‖f - g‖^2 by positivity)
  have he3 := mul_nonneg ht (sq_nonneg ‖f - g‖)
  linarith only [h1,h2,h3,he1,he2,he3,quad_norm f g]

section Integral
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : Set Ω}
    {f g : Ω → ℂ} {p q γ τ : ℝ}

/-- Integrated quadratic estimate before the tail estimates. -/
theorem quad_integrated (hγ : 0 < γ) (hq : 4 / 3 ≤ q) (hu : q ≤ 2)
    (hp : 0 < p) (hgap : p + q / (q - 1) ≤ 4 - γ)
    (hτ : τ ≤ 1 / 4) (hsmall : 144 * τ ≤ quadRate γ)
    (hB : MeasurableSet B)
    (hf : ∀ z ∈ B, |‖f z‖ - 1| ≤ τ) (hg : ∀ z ∈ B, |‖g z‖ - 1| ≤ τ)
    (hfi : Integrable (fun z => J q ‖f z‖) μ)
    (hgi : Integrable (fun z => J p ‖g z‖) μ)
    (hE : IntegrableOn (fun z => (‖g z‖ - 1)^2 + ‖f z - g z‖^2) B μ)
    (hX : IntegrableOn (fun z => star (f z - g z) * g z) B μ)
    (hT : IntegrableOn (fun z => 1 + ‖g z‖ ^ q) Bᶜ μ) :
    (∫ z, J p ‖g z‖ ∂μ) - (∫ z, J q ‖f z‖ ∂μ) ≤
      -(quadRate γ / 4) * (∫ z in B, (‖g z‖ - 1)^2 + ‖f z - g z‖^2 ∂μ) +
      ‖∫ z in B, star (f z - g z) * g z ∂μ‖ + (∫ z in Bᶜ, 1 + ‖g z‖ ^ q ∂μ) := by
  let W : Ω → ℂ := fun z => star (f z - g z) * g z
  let A : Ω → ℝ := fun z => (‖g z‖ - 1)^2 + ‖f z - g z‖^2
  have hAi : Integrable A (μ.restrict B) := hE
  have hWi : Integrable W (μ.restrict B) := hX
  have hr : Integrable (fun z => (W z).re) (μ.restrict B) := hWi.re
  have hi : Integrable (fun z => J p ‖g z‖ - J q ‖f z‖) μ := hgi.sub hfi
  have hb := setIntegral_mono_on hi.integrableOn
    ((hAi.const_mul (-(quadRate γ / 4))).sub hr) hB
    (fun z hz => quad_good hγ hq hu hp hgap hτ hsmall (f z) (g z) (hf z hz) (hg z hz))
  have hd := setIntegral_mono_on hi.integrableOn hT hB.compl
    (fun z _ => quad_bad hp (quad_p_le hγ hq hgap) (by linarith) (f z) (g z))
  simp only [Pi.sub_apply] at hb
  rw [integral_sub (hAi.const_mul _) hr, integral_const_mul] at hb
  have hre : (∫ z in B, (W z).re ∂μ) = (∫ z in B, W z ∂μ).re := integral_re hWi
  rw [hre] at hb
  have hx := (abs_le.mp (Complex.abs_re_le_norm (∫ z in B, W z ∂μ))).1
  rw [← integral_sub hgi hfi, ← integral_add_compl hB hi]
  apply add_le_add _ hd
  exact hb.trans (by rw [sub_eq_add_neg]; exact add_le_add le_rfl (neg_le.mp hx))

/-- Probability normalization changes the left side to a single integral. -/
theorem quad_J_normalized [IsProbabilityMeasure μ]
    (h : Integrable (fun z => ‖f z‖ ^ q) μ)
    (hn : (∫ z, ‖f z‖ ^ q ∂μ) = 1) :
    (∫ z, J q ‖f z‖ ∂μ) = 0 := by
  unfold J
  rw [integral_div, integral_sub h (integrable_const (1:ℝ)), hn]
  simp

end Integral

/-- Dissipation constant after converting the good energy back to modular form. -/
def quadC (γ : ℝ) := quadRate γ / 12

/-- Coefficient of the exceptional mass after Young's inequality. -/
def quadLoss (γ K : ℝ) := 1 + quadC γ + K + K^2 / quadC γ

def quadSigma (γ K : ℝ) := quadC γ / (4 * quadLoss γ K)

theorem quadC_pos {γ : ℝ} (hγ : 0 < γ) : 0 < quadC γ := by
  unfold quadC
  have := quadRate_pos hγ
  positivity

theorem quadLoss_pos {γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) : 0 < quadLoss γ K := by
  unfold quadLoss
  have := quadC_pos hγ
  positivity

theorem quadSigma_pos {γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) : 0 < quadSigma γ K := by
  unfold quadSigma
  exact div_pos (quadC_pos hγ) (mul_pos (by norm_num) (quadLoss_pos hγ hK))

theorem quad_absorb {γ K E M X G D C I : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K)
    (hE : 0 ≤ E) (hM : 0 ≤ M) (hG : E ≤ 3 * G + M)
    (hX : X ≤ K * (Real.sqrt (E * M) + M))
    (hsmall : M ≤ quadSigma γ K * E + C * D)
    (hI : I ≤ -(quadRate γ / 4) * G + X + M) :
    I ≤ -(quadC γ / 2) * E + (quadLoss γ K * C) * D := by
  have hc := quadC_pos hγ
  have hL := quadLoss_pos hγ hK
  have hY : K * Real.sqrt (E * M) ≤ quadC γ / 4 * E + K^2 / quadC γ * M := by
    rw [Real.sqrt_mul hE]
    have h := sq_nonneg (quadC γ * Real.sqrt E - 2 * K * Real.sqrt M)
    rw [sub_sq, mul_pow, Real.sq_sqrt hE, mul_pow _ (Real.sqrt M), Real.sq_sqrt hM] at h
    apply le_of_mul_le_mul_left _ hc
    rw [mul_add, ← mul_assoc (quadC γ) (K^2 / quadC γ), mul_div_cancel₀ _ hc.ne']
    linarith only [h]
  have h1 : I ≤ -(3 * quadC γ) * G + X + M := by
    unfold quadC
    linarith only [hI]
  have h2 : I ≤ -(3 * quadC γ / 4) * E + quadLoss γ K * M := by
    unfold quadLoss
    linarith only [h1, hX, hY, mul_le_mul_of_nonneg_left hG hc.le]
  have h3 := mul_le_mul_of_nonneg_left hsmall hL.le
  have h4 : quadLoss γ K * quadSigma γ K = quadC γ / 4 := by
    unfold quadSigma
    field_simp
  rw [mul_add, ← mul_assoc, h4] at h3
  linarith only [h2, h3]

/-- The modular density in Proposition 4.1 with h = f - g. -/
def quadDensity (q : ℝ) (f g : ℂ) : ℝ :=
  rho q |‖f‖ - 1| + rho q ‖f - g‖

theorem quadDensity_nonneg (q : ℝ) (f g : ℂ) : 0 ≤ quadDensity q f g := by
  unfold quadDensity rho
  exact add_nonneg (le_min (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
    (le_min (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))

theorem quadDensity_bound (q : ℝ) (f g : ℂ) :
    quadDensity q f g ≤ 3 * ((‖g‖ - 1)^2 + ‖f - g‖^2) := by
  have hy := abs_le.mp (abs_norm_sub_norm_le f g)
  have hy2 : (‖f‖ - ‖g‖)^2 ≤ ‖f - g‖^2 := by nlinarith [hy.1,hy.2]
  unfold quadDensity rho
  refine (add_le_add (min_le_left _ _) (min_le_left _ _)).trans ?_
  rw [sq_abs]
  nlinarith only [hy2, sq_nonneg ((‖g‖ - 1) - (‖f‖ - ‖g‖)),sq_nonneg (‖g‖ - 1)]

section Global
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Set Ω} {f g : Ω → ℂ} {p q γ τ K C D M : ℝ}

/-- Proposition 4.1, using the preceding exceptional-set and cancellation bounds.
The exceptional mass M only needs to majorize two explicit scalar costs. -/
theorem quadratic_estimate (hγ : 0 < γ) (hq : 4 / 3 ≤ q) (hu : q ≤ 2)
    (hp : 0 < p) (hgap : p + q / (q - 1) ≤ 4 - γ)
    (hτ : τ ≤ 1 / 4) (hsmall : 144 * τ ≤ quadRate γ)
    (hB : MeasurableSet B)
    (hf : ∀ z ∈ B, |‖f z‖ - 1| ≤ τ) (hg : ∀ z ∈ B, |‖g z‖ - 1| ≤ τ)
    (hfi : Integrable (fun z => ‖f z‖ ^ q) μ)
    (hn : (∫ z, ‖f z‖ ^ q ∂μ) = 1)
    (hgi : Integrable (fun z => J p ‖g z‖) μ)
    (hG : IntegrableOn (fun z => (‖g z‖ - 1)^2 + ‖f z - g z‖^2) B μ)
    (hX : IntegrableOn (fun z => star (f z - g z) * g z) B μ)
    (hT : IntegrableOn (fun z => 1 + ‖g z‖ ^ q) Bᶜ μ)
    (hE : Integrable (fun z => quadDensity q (f z) (g z)) μ)
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hcost : (∫ z in Bᶜ, 1 + ‖g z‖ ^ q ∂μ) ≤ M)
    (htail : (∫ z in Bᶜ, quadDensity q (f z) (g z) ∂μ) ≤ M)
    (hcross : ‖∫ z in B, star (f z - g z) * g z ∂μ‖ ≤
      K * (Real.sqrt ((∫ z, quadDensity q (f z) (g z) ∂μ) * M) + M))
    (hbad : M ≤ quadSigma γ K * (∫ z, quadDensity q (f z) (g z) ∂μ) + C * D) :
    (∫ z, J p ‖g z‖ ∂μ) ≤
      -(quadC γ / 2) * (∫ z, quadDensity q (f z) (g z) ∂μ) + (quadLoss γ K * C) * D := by
  have hj : Integrable (fun z => J q ‖f z‖) μ :=
    (hfi.sub (integrable_const (1 : ℝ))).div_const q
  have hi := quad_integrated hγ hq hu hp hgap hτ hsmall hB hf hg hj hgi hG hX hT
  rw [quad_J_normalized hfi hn, sub_zero] at hi
  refine quad_absorb hγ hK (integral_nonneg (fun z => quadDensity_nonneg q (f z) (g z)))
    hM ?_ hcross hbad (hi.trans (add_le_add le_rfl hcost))
  have hgood := setIntegral_mono_on hE.integrableOn (hG.const_mul 3) hB
    (fun z _ => quadDensity_bound q (f z) (g z))
  rw [integral_const_mul] at hgood
  rw [← integral_add_compl hB hE]
  exact add_le_add hgood htail

end Global
end Riesz
