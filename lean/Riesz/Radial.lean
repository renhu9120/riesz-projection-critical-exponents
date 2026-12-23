import Riesz.Submean
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp

/-!
# An explicit radial comparison function

Write T = ‖z‖², a = β/2 - 2 and u = T/(1+T).
The radial function B = T²(1+T)^a has trace of the Hessian
4 T (1+T)^a (4 + 5 a u + a(a-1)u²).
-/

noncomputable section

namespace Riesz
namespace Radial

private def profile (a t : ℝ) : ℝ := t^2 * (1+t)^a

def B (β : ℝ) (z : ℂ) : ℝ := profile (β/2 - 2) (‖z‖^2)

theorem B_eq (β : ℝ) (z : ℂ) :
    B β z = ‖z‖^4 * (1 + ‖z‖^2)^((β-4)/2) := by
  unfold B profile
  rw [← pow_mul, show β/2-2 = (β-4)/2 by ring]

@[simp] theorem B_zero (β : ℝ) : B β 0 = 0 := by simp [B, profile]

theorem B_nonneg (β : ℝ) (z : ℂ) : 0 ≤ B β z := by
  unfold B profile
  positivity

theorem B_contDiff (β : ℝ) : ContDiff ℝ 2 (B β) := by
  have ht : ContDiff ℝ 2 (fun z : ℂ ↦ ‖z‖^2) := contDiff_norm_sq ℝ
  exact (ht.pow 2).mul ((contDiff_const.add ht).rpow_const_of_ne fun z ↦
    ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖z‖)))

private lemma B_fact (β : ℝ) (z : ℂ) :
    B β z = (‖z‖^2/(1+‖z‖^2))^2 * (1 + ‖z‖^2)^(β/2) := by
  unfold B profile
  rw [Real.rpow_sub (by positivity) _ 2, Real.rpow_two, div_pow]
  ring

variable {β : ℝ}

/-- Uniform away from the origin, independent of β ≥ 0. -/
theorem B_threshold (hβ : 0 ≤ β) {δ : ℝ} (hδ : 0 ≤ δ) {z : ℂ} (hz : δ ≤ ‖z‖) :
    (δ^2/(1+δ^2))^2 ≤ B β z := by
  rw [B_fact]
  have hm : δ^2/(1+δ^2) ≤ ‖z‖^2/(1+‖z‖^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ hδ hz 2]
  apply (pow_le_pow_left₀ (by positivity) hm 2).trans
  exact le_mul_of_one_le_right (sq_nonneg _)
    (Real.one_le_rpow (by nlinarith [sq_nonneg ‖z‖]) (by positivity))

/-- Power growth with a fixed constant beyond the unit circle. -/
theorem B_growth (hβ : 0 ≤ β) {z : ℂ} (hz : 1 ≤ ‖z‖) : ‖z‖^β ≤ 4 * B β z := by
  rw [B_fact, ← mul_assoc]
  have h1 : 1 ≤ 4 * (‖z‖^2 / (1 + ‖z‖^2))^2 := by
    have hh : 1/2 ≤ ‖z‖^2 / (1 + ‖z‖^2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have h2 : ‖z‖^β ≤ (1+‖z‖^2)^(β/2) := by
    have he : ‖z‖^β = (‖z‖^2)^(β/2) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg z)]
      push_cast
      ring_nf
    rw [he]
    exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
  exact h2.trans (le_mul_of_one_le_left (by positivity) h1)

private def first (a t : ℝ) : ℝ :=
  2*t*(1+t)^a + t^2*a*(1+t)^(a-1)

private def second (a t : ℝ) : ℝ :=
  2*(1+t)^a + 4*t*a*(1+t)^(a-1) + t^2*a*(a-1)*(1+t)^(a-1-1)

private lemma change_deriv {f : ℝ → ℝ} {d e t : ℝ}
    (hd : HasDerivAt f d t) (h : d = e) : HasDerivAt f e t := h ▸ hd

private lemma profile_deriv (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (profile a) (first a t) t := by
  have h := hasDerivAt_id' t
  have hp := (h.const_add 1).rpow_const (p := a) (Or.inl (by dsimp; positivity))
  apply change_deriv ((h.pow 2).mul hp)
  simp only [Pi.pow_apply]
  unfold first
  ring

private lemma first_deriv (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (first a) (second a t) t := by
  have h := hasDerivAt_id' t
  have hp := (h.const_add 1).rpow_const (p := a) (Or.inl (by dsimp; positivity))
  have hq := (h.const_add 1).rpow_const (p := a-1) (Or.inl (by dsimp; positivity))
  apply change_deriv (((h.const_mul 2).mul hp).add (((h.pow 2).mul_const a).mul hq))
  simp only [Pi.pow_apply]
  unfold second
  ring

/-- Restrict the Fréchet Hessian to a line, keeping the real coordinates explicit. -/
private lemma along_line (β : ℝ) (z v : ℂ) (hv : ‖v‖ = 1) :
    let a := β/2 - 2
    let r := ‖z‖^2
    let b := 2*(z.re*v.re + z.im*v.im)
    fderiv ℝ (fderiv ℝ (B β)) z v v = second a r * b^2 + first a r * 2 := by
  intro a r b
  let X (s : ℝ) := z + s • v
  let t (s : ℝ) := ‖X s‖^2
  have hx0 : X 0 = z := by simp [X]
  have hx (s : ℝ) : HasDerivAt X v s := by
    simpa only [X, one_smul] using ((hasDerivAt_id' s).smul_const v).const_add z
  have ht (s : ℝ) : HasDerivAt t (b + 2*s) s := by
    have he : t = fun u ↦ r + (b*u + u^2) := by
      funext u
      have hh : v.re * v.re + v.im * v.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hv, one_pow]
      simp only [t, X, r, b, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      linear_combination u^2 * hh
    rw [he]
    have h := hasDerivAt_id' s
    simpa using ((h.const_mul b).add (h.pow 2)).const_add r
  have hr : t 0 = r := by simp [t, hx0, r]
  have ht0 (s : ℝ) : 0 ≤ t s := sq_nonneg _
  have hu := B_contDiff β
  have hu' : ContDiff ℝ 1 (fderiv ℝ (B β)) := hu.fderiv_right (by norm_num)
  have h1 : (fun s ↦ fderiv ℝ (B β) (X s) v) =
      fun s ↦ first a (t s) * (b + 2*s) := by
    funext s
    have hh : HasDerivAt (B β ∘ X) (fderiv ℝ (B β) (X s) v) s :=
      ((hu.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt s (hx s)
    exact hh.unique ((profile_deriv a (ht0 s)).comp s (ht s))
  have h2 : HasDerivAt (fun s ↦ fderiv ℝ (B β) (X s) v)
      (fderiv ℝ (fderiv ℝ (B β)) z v v) 0 := by
    have hh := ((hu'.differentiable (by norm_num)) (X 0)).hasFDerivAt.comp_hasDerivAt 0 (hx 0)
    simpa only [Function.comp_apply, map_zero, add_zero, hx0] using
      hh.clm_apply (hasDerivAt_const (0:ℝ) v)
  rw [h1] at h2
  have h3 := ((first_deriv a (ht0 0)).comp 0 (ht 0)).mul
    (((hasDerivAt_id' (0:ℝ)).const_mul 2).const_add b)
  rw [h2.unique h3, Function.comp_apply, hr]
  ring

private lemma first_second (a t : ℝ) (ht : 0 ≤ t) :
    first a t + t * second a t =
      t*(1+t)^a * (4 + 5*a*(t/(1+t)) + a*(a-1)*(t/(1+t))^2) := by
  have hn : 1+t ≠ 0 := by positivity
  unfold first second
  rw [Real.rpow_sub_one hn (a-1), Real.rpow_sub_one hn a]
  field_simp
  ring

theorem B_lap (β : ℝ) (z : ℂ) :
    let a := β/2 - 2
    let t := ‖z‖^2
    planeLap (B β) z = 4 * t * (1+t)^a *
      (4 + 5*a*(t/(1+t)) + a*(a-1)*(t/(1+t))^2) := by
  intro a t
  unfold planeLap
  rw [along_line β z 1 norm_one, along_line β z Complex.I Complex.norm_I]
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    add_zero, zero_add]
  have he : z.re^2 + z.im^2 = t := by
    unfold t
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  calc
    _ = 4 * (first a t + t * second a t) := by
      change second a t * (2 * z.re)^2 + first a t * 2 +
        (second a t * (2 * z.im)^2 + first a t * 2) = _
      linear_combination 4 * second a t * he
    _ = _ := by rw [first_second a t (sq_nonneg _)]; ring

theorem B_lap_le (hβ : 0 ≤ β) (hβ' : β ≤ 1) (z : ℂ) :
    planeLap (B β) z ≤ 16 * ‖z‖^2 * (1+‖z‖^2)^((β-4)/2) := by
  rw [B_lap, show (β-4)/2 = β/2-2 by ring]
  let t := ‖z‖^2
  let a := β/2 - 2
  let r := t/(1+t)
  have ht : 0 ≤ t := sq_nonneg _
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_one (by positivity : 0 < 1+t)).mpr (by linarith)
  have ha : a ≤ 0 := by unfold a; linarith
  have ha' : -2 ≤ a := by unfold a; linarith
  have hm : 0 ≤ 5 + (a-1)*r := by nlinarith
  have hle : 4 + 5*a*r + a*(a-1)*r^2 ≤ 4 := by
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha hr) hm]
  exact (mul_le_mul_of_nonneg_left hle (show 0 ≤ 4*t*(1+t)^a by positivity)).trans_eq
    (by ring)


theorem planeLap_sub_mul {u v : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (c : ℝ) (z : ℂ) :
    planeLap (fun x ↦ u x - c * v x) z = planeLap u z - c * planeLap v z := by
  have du := hu.differentiable (by norm_num)
  have dv := hv.differentiable (by norm_num)
  have du₂ : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have dv₂ : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have heq : fderiv ℝ (fun x ↦ u x - c * v x) =
      fderiv ℝ u - c • fderiv ℝ v := by
    funext w
    change fderiv ℝ (u - c • v) w = fderiv ℝ u w - c • fderiv ℝ v w
    rw [fderiv_sub (du w) ((dv w).const_smul c), fderiv_const_smul (dv w)]
  have h₂u := du₂.differentiable (by norm_num) z
  have h₂v := dv₂.differentiable (by norm_num) z
  unfold planeLap
  rw [heq, fderiv_sub h₂u (h₂v.const_smul c), fderiv_const_smul h₂v]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

open MeasureTheory

/-- Any smooth function H with the indicated Laplacian lower bound controls
the radial budget on every analytic orbit. -/
theorem B_submean {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [CompactSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → ℂ} (ha : HasAnalyticOrbits μ W) (hw : Continuous W)
    {H : ℂ → ℝ} (hH : ContDiff ℝ 2 H) (h0 : H 0 = 0)
    {c : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hlap : ∀ z : ℂ, c * ‖z‖^2 * (1+‖z‖^2)^((β-4)/2) ≤ planeLap H z) :
    (c / 16) * (∫ x, B β (W x) ∂μ) ≤ ∫ x, H (W x) ∂μ := by
  have hv : ContDiff ℝ 2 (fun z ↦ H z - c/16 * B β z) :=
    hH.sub (contDiff_const.mul (B_contDiff β))
  have hl (z : ℂ) : 0 ≤ planeLap (fun z ↦ H z - c/16 * B β z) z := by
    rw [planeLap_sub_mul hH (B_contDiff β), sub_nonneg]
    linarith only [hlap z, mul_le_mul_of_nonneg_left (B_lap_le hβ hβ' z) hc]
  have h := ha.submean hw hv hl
  have hu : Integrable (fun x ↦ H (W x)) μ :=
    (hH.continuous.comp hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : Integrable (fun x ↦ B β (W x)) μ :=
    ((B_contDiff β).continuous.comp hw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [h0, B_zero, mul_zero, sub_zero, integral_sub hu (hb.const_mul _),
    integral_const_mul, sub_nonneg] at h
  exact h

end Radial
end Riesz
