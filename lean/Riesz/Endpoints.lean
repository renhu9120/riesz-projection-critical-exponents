import Riesz.Statement
import Riesz.Parameters
import Riesz.Opposite
import Riesz.Uniqueness

/-!
# The geometric-mean endpoint and the minimal input exponent

The geometric mean is the exponential of the mean logarithm. A zero set
of positive measure and a nonintegrable negative logarithm both give zero.
The positive logarithm is integrable under every finite positive moment.
-/

noncomputable section
namespace Riesz

open MeasureTheory Real Set Filter
open scoped ENNReal

section GeometricMean

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ} {p : ℝ}

/-- On functions with some positive moment this implements exp(−∞) = 0.
The explicit nonvanishing condition avoids using Lean's real log 0 = 0 as a value. -/
def geometricMean (μ : Measure Ω) (f : Ω → ℂ) : ℝ := by
  classical
  exact if (∀ᵐ x ∂μ, f x ≠ 0) ∧ Integrable (fun x => log ‖f x‖) μ then
    exp (∫ x, log ‖f x‖ ∂μ) else 0

theorem geometricMean_nonneg (μ : Measure Ω) (f : Ω → ℂ) :
    0 ≤ geometricMean μ f := by
  unfold geometricMean
  split
  · exact (exp_pos _).le
  · exact le_rfl

theorem geometricMean_zero_of_zeros (h : ¬ (∀ᵐ x ∂μ, f x ≠ 0)) :
    geometricMean μ f = 0 := by
  unfold geometricMean
  exact if_neg (fun h' => h h'.1)

theorem geometricMean_zero_of_negative_part
    (h : ¬ Integrable (fun x => max (-log ‖f x‖) 0) μ) :
    geometricMean μ f = 0 := by
  unfold geometricMean
  apply if_neg
  exact fun h' => h (h'.2.neg.pos_part)

/-- A positive moment automatically controls the positive part of log. -/
theorem log_pos_integrable_of_memLp (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun x => max (log ‖f x‖) 0) μ := by
  have hi := (opp_moment_of_memLp hp hf).div_const p
  have hm : AEStronglyMeasurable (fun x => max (log ‖f x‖) 0) μ :=
    (hf.1.aemeasurable.norm.log.max aemeasurable_const).aestronglyMeasurable
  refine hi.mono' hm (Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  apply max_le _ (by positivity)
  by_cases hx : f x = 0
  · rw [hx,norm_zero,log_zero]
    positivity
  have hpos := norm_pos_iff.mpr hx
  have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos p)
  rw [Real.log_rpow hpos] at hle
  rw [le_div_iff₀ hp]
  linarith only [hle]

theorem geometricMean_eq_of_negative_part (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hne : ∀ᵐ x ∂μ, f x ≠ 0)
    (hi : Integrable (fun x => max (-log ‖f x‖) 0) μ) :
    geometricMean μ f = exp (∫ x, log ‖f x‖ ∂μ) := by
  have hl : Integrable (fun x => log ‖f x‖) μ := by
    convert (log_pos_integrable_of_memLp hp hf).sub hi using 1
    funext x
    simp only [Pi.sub_apply]
    rcases le_total 0 (log ‖f x‖) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
      ring
  exact if_pos ⟨hne,hl⟩

variable [IsProbabilityMeasure μ]

/-- Jensen's bound by a tangent to exp. Includes exponents below one and
never divides by the norm of f, even for the zero function. -/
theorem geometricMean_le_eLpNorm (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    geometricMean μ f ≤ (eLpNorm f (ENNReal.ofReal p) μ).toReal := by
  unfold geometricMean
  split
  · rename_i h
    obtain ⟨hn,hi⟩ := h
    let m := ∫ x, log ‖f x‖ ∂μ
    let a := p*m
    have ht : ∀ᵐ x ∂μ, (p * log ‖f x‖ - a + 1) * exp a ≤ ‖f x‖ ^ p := by
      filter_upwards [hn] with x hx
      have h1 := mul_le_mul_of_nonneg_right
        (Real.add_one_le_exp (p * log ‖f x‖ - a)) (exp_pos a).le
      rw [← exp_add,sub_add_cancel,mul_comm p (log _),
        ← Real.rpow_def_of_pos (norm_pos_iff.mpr hx)] at h1
      simpa only [mul_comm p (log ‖f x‖)] using h1
    have hm := hi.const_mul p
    have hm' : Integrable (fun x => p * log ‖f x‖ - a) μ := hm.sub (integrable_const a)
    have hle : (∫ x, (p * log ‖f x‖ - a + 1) * exp a ∂μ) ≤ ∫ x, ‖f x‖ ^ p ∂μ :=
      integral_mono_ae ((hm'.add (integrable_const 1)).mul_const (exp a))
        (opp_moment_of_memLp hp hf) ht
    rw [integral_mul_const,
      integral_add hm' (integrable_const 1),
      integral_sub hm (integrable_const a),integral_const_mul,
      integral_const,integral_const,opp_moment_eq hp hf] at hle
    have hpow : (exp m)^p ≤ (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
      rw [Real.rpow_def_of_pos (exp_pos _),log_exp,mul_comm m p]
      simpa [a,m] using hle
    have hmain := Real.rpow_le_rpow (Real.rpow_nonneg (exp_pos _).le _) hpow (inv_pos.mpr hp).le
    rwa [Real.rpow_rpow_inv (exp_pos _).le hp.ne',
      Real.rpow_rpow_inv ENNReal.toReal_nonneg hp.ne'] at hmain
  · exact ENNReal.toReal_nonneg

end GeometricMean

section TorusEndpoint

variable {d : ℕ} {q p t : ℝ}

/-- The actual geometric mean comparison for full torus data. -/
def GeometricContract (d : ℕ) (q : ℝ) : Prop :=
  ∀ f : Torus d → ℂ, MemLp f (ENNReal.ofReal q) (Haar d) →
    ∃ g : Torus d → ℂ, MemLp g (ENNReal.ofReal q) (Haar d) ∧ Projected f g ∧
      geometricMean (Haar d) g ≤ (eLpNorm f (ENNReal.ofReal q) (Haar d)).toReal

theorem Contract.geometric (h : Contract d q p) (hp : 0 < p) (hpq : p ≤ q) :
    GeometricContract d q := by
  letI := haar_probability d
  intro f hf
  obtain ⟨g,hg,hfg,hb⟩ := h f hf
  exact ⟨g,hg,hfg,(geometricMean_le_eLpNorm hp
    (hg.mono_exponent (ENNReal.ofReal_le_ofReal hpq))).trans
    (ENNReal.toReal_mono hf.2.ne hb)⟩

/-- A witness strictly below the proposed threshold, for positive and zero
output exponents simultaneously. -/
theorem Rectangle.below_threshold (h : Rectangle d (q₀ d)) :
    ∃ u v : ℝ, 1 < u ∧ u < q₀ d ∧ 0 < v ∧ v < u ∧
      Contract d u v ∧ GeometricContract d u := by
  obtain ⟨u,v,hu,hq,_,hv,hvu,hc⟩ := h
  exact ⟨u,v,hu,hq,hv,hvu,hc,hc.geometric hv hvu.le⟩

/-- Above input one, no endpoint convention for the product projection on L¹
is needed. The argument works for any choice of admissibility at q = 1. -/
def admissibleInputs (d : ℕ) (atOne : Prop) : Set ℝ :=
  {q | (1 < q ∧ GeometricContract d q) ∨ (q = 1 ∧ atOne)}

def qMin (d : ℕ) : ℝ := sInf (admissibleInputs d False)

/-- Positive-power admissibility cannot enlarge the set of inputs that
admit the geometric-mean inequality, even when the power exceeds q. -/
theorem admissibleInputs_eq (d : ℕ) (atOne : Prop) :
    admissibleInputs d atOne =
      {q | (1 < q ∧ (GeometricContract d q ∨ ∃ p : ℝ, 0 < p ∧ Contract d q p)) ∨
        (q = 1 ∧ atOne)} := by
  ext q
  constructor
  · rintro (⟨hq,hg⟩ | h1)
    · exact Or.inl ⟨hq,Or.inl hg⟩
    · exact Or.inr h1
  · rintro (⟨hq,hg | ⟨p,hp,hc⟩⟩ | h1)
    · exact Or.inl ⟨hq,hg⟩
    · have hk : Contract d q (min p q) := by
        letI := haar_probability d
        intro f hf
        obtain ⟨g,hg,hfg,hb⟩ := hc f hf
        exact ⟨g,hg,hfg,(eLpNorm_le_eLpNorm_of_exponent_le
          (ENNReal.ofReal_le_ofReal (min_le_left p q)) hg.1).trans hb⟩
      exact Or.inl ⟨hq,hk.geometric (lt_min hp (zero_lt_one.trans hq)) (min_le_right p q)⟩
    · exact Or.inr h1

theorem Rectangle.qMin_bound (h : Rectangle d (q₀ d)) (atOne : Prop) :
    1 ≤ sInf (admissibleInputs d atOne) ∧ sInf (admissibleInputs d atOne) < q₀ d := by
  obtain ⟨u,v,hu,hq,_,_,_,hc⟩ := h.below_threshold
  have hm : u ∈ admissibleInputs d atOne := Or.inl ⟨hu,hc⟩
  have hlo : ∀ t ∈ admissibleInputs d atOne, 1 ≤ t := by
    intro t ht
    rcases ht with ht|ht
    · exact ht.1.le
    · exact ht.1.symm.le
  exact ⟨le_csInf ⟨u,hm⟩ hlo,(csInf_le ⟨1,hlo⟩ hm).trans_lt hq⟩

theorem ManuscriptTheorem.geometric_below (h : ManuscriptTheorem)
    (hd : 3 ≤ d) :
    ∃ u v : ℝ, 1 < u ∧ u < q₀ d ∧ 0 < v ∧ v < u ∧
      Contract d u v ∧ GeometricContract d u := by
  exact ((h d hd).1 _ le_rfl (q₀_bounds hd).2.ne).below_threshold

theorem ManuscriptTheorem.qMin_lt (h : ManuscriptTheorem) (hd : 3 ≤ d) :
    qMin d < q₀ d :=
  (((h d hd).1 _ le_rfl (q₀_bounds hd).2.ne).qMin_bound False).2

theorem ManuscriptTheorem.qMin_three (h : ManuscriptTheorem) : qMin 3 < 3/2 := by
  simpa only [q₀_three] using h.qMin_lt (show 3 ≤ 3 by decide)

/-- Raising the input exponent requires showing that the original witness
actually belongs to the smaller input space. Fourier uniqueness performs
this identification with the bounded realization at the new exponent. -/
theorem Contract.raise_input (h : Contract d q p) (hq : 1 < q) (hqt : q ≤ t)
    (hs : SameBound d t) : Contract d t p := by
  letI := haar_probability d
  intro f hf
  have hqt' := ENNReal.ofReal_le_ofReal hqt
  obtain ⟨g,hg,hfg,hb⟩ := h f (hf.mono_exponent hqt')
  obtain ⟨K,hK,hpol⟩ := hs
  obtain ⟨w,hw,hfw,-⟩ := extend_bound (hq.le.trans hqt) ⟨K,hK,hpol⟩ hpol f hf
  have he := hfg.unique hfw hq hg (hw.mono_exponent hqt')
  refine ⟨w,hw,hfw,?_⟩
  rw [← eLpNorm_congr_ae he]
  exact hb.trans (eLpNorm_le_eLpNorm_of_exponent_le hqt' hf.1)

theorem ManuscriptTheorem.interval_below (h : ManuscriptTheorem) (hd : 3 ≤ d)
    (hs : LowerBounded d) :
    ∃ u v : ℝ, 1 < u ∧ u < q₀ d ∧ 0 < v ∧ v < u ∧
      ∀ t ∈ Icc u (q₀ d), Contract d t v ∧ GeometricContract d t := by
  obtain ⟨u,v,hu,hq,hv,hvu,hc,-⟩ := h.geometric_below hd
  refine ⟨u,v,hu,hq,hv,hvu,?_⟩
  intro t ht
  have hct := hc.raise_input hu ht.1 (hs t (hu.trans_le ht.1)
    (ht.2.trans_lt (q₀_bounds hd).2))
  exact ⟨hct,hct.geometric hv (hvu.le.trans ht.1)⟩

end TorusEndpoint
end Riesz

