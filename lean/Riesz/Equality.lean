import Riesz.Operator
import Riesz.Endpoints
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Equality in the contractive inequalities

The proof uses strictness of the power means on the two sides of the
improved rectangle. Inner functions are characterized on the boundary by
constant modulus and Fourier support in the closed positive orthant.
-/

noncomputable section
namespace Riesz
open MeasureTheory UnitAddTorus Real Filter
open scoped ENNReal ComplexConjugate InnerProductSpace
attribute [local instance] fourierCircleMeasure fourierCircleProb

section Means

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℂ} {p q c : ℝ}

def endpointMean (p : ℝ) (μ : Measure Ω) (f : Ω → ℂ) : ℝ :=
  if p = 0 then geometricMean μ f else (eLpNorm f (ENNReal.ofReal p) μ).toReal

omit [IsProbabilityMeasure μ] in
private theorem mean_finite (hp : 0 < p) :
    endpointMean p μ f = (eLpNorm f (ENNReal.ofReal p) μ).toReal := if_neg hp.ne'

private theorem mean_mono (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) μ) : endpointMean p μ f ≤ endpointMean q μ f := by
  rw [mean_finite hq]
  rcases hp.eq_or_lt with rfl|h
  · simpa [endpointMean] using geometricMean_le_eLpNorm hq hf
  · rw [mean_finite h]
    exact ENNReal.toReal_mono hf.2.ne
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq) hf.1)

omit [IsProbabilityMeasure μ] in
private theorem rescaled_moment (hp : 0 < p) (hc : 0 < c)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hm : endpointMean p μ f = c) :
    Integrable (fun x => (‖f x‖/c)^p) μ ∧ (∫ x, (‖f x‖/c)^p ∂μ) = 1 := by
  rw [mean_finite hp] at hm
  simp_rw [Real.div_rpow (norm_nonneg _) hc.le]
  refine ⟨(opp_moment_of_memLp hp hf).div_const _,?_⟩
  rw [integral_div,opp_moment_eq hp hf,hm,div_self (by positivity)]

private theorem finite_mean_rigid (hp : 0 < p) (hpq : p < q) (hc : 0 < c)
    (hf : MemLp f (ENNReal.ofReal q) μ) (h1 : endpointMean p μ f = c)
    (h2 : endpointMean q μ f = c) : ∀ᵐ x ∂μ, ‖f x‖ = c := by
  let X := fun x => (‖f x‖/c)^p
  let r := q/p
  have hr : 1 < r := (one_lt_div hp).mpr hpq
  obtain ⟨hX,hIX⟩ := rescaled_moment hp hc
    (hf.mono_exponent (ENNReal.ofReal_le_ofReal hpq.le)) h1
  obtain ⟨hY,hIY⟩ := rescaled_moment (hp.trans hpq) hc hf h2
  have hXY (x : Ω) : (X x)^r = (‖f x‖/c)^q := by
    unfold X r
    rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hp.ne']
  have hstrict (x : Ω) (hx : X x ≠ 1) :
      1 + r*(X x-1) < (‖f x‖/c)^q := by
    have hx0 : 0 ≤ X x := by unfold X; positivity
    have h := one_add_mul_self_lt_rpow_one_add
      (show -1 ≤ X x-1 by linarith) (sub_ne_zero.mpr hx) hr
    rwa [show 1+(X x-1) = X x by ring,hXY] at h
  have hle : (fun x => 1+r*(X x-1)) ≤ᵐ[μ] (fun x => (‖f x‖/c)^q) := by
    apply Eventually.of_forall
    intro x
    change 1 + r*(X x-1) ≤ (‖f x‖/c)^q
    by_cases hx : X x = 1
    · rw [← hXY,hx]
      simp
    exact (hstrict x hx).le
  have hi : Integrable (fun x => X x - 1) μ := hX.sub (integrable_const _)
  have hi' : Integrable (fun x => 1 + r*(X x-1)) μ :=
    (integrable_const _).add (hi.const_mul _)
  have heq := (integral_eq_iff_of_ae_le hi' hY hle).mp (by
    rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul,
      integral_sub hX (integrable_const _),hIX,hIY]
    simp)
  filter_upwards [heq] with x hx
  have hX1 : X x = 1 := by
    by_contra hn
    exact (hstrict x hn).ne hx
  apply (div_eq_one_iff_eq hc.ne').mp
  apply (Real.rpow_left_inj (by positivity) zero_le_one hp.ne').mp
  rwa [Real.one_rpow]

theorem endpointMean_rigid (hp : 0 ≤ p) (hpq : p < q) (hc : 0 < c)
    (hf : MemLp f (ENNReal.ofReal q) μ) (h1 : endpointMean p μ f = c)
    (h2 : endpointMean q μ f = c) : ∀ᵐ x ∂μ, ‖f x‖ = c := by
  obtain ⟨r,hpr,hrq⟩ := exists_between hpq
  have hr := hp.trans_lt hpr
  have hl := mean_mono hp hr hpr.le (hf.mono_exponent (ENNReal.ofReal_le_ofReal hrq.le))
  have hu := mean_mono hr.le (hr.trans hrq) hrq.le hf
  exact finite_mean_rigid hr hrq hc hf (le_antisymm (hu.trans_eq h2) (h1.symm.trans_le hl)) h2

private theorem eLpNorm_of_modulus {s : ℝ≥0∞} (hs : s ≠ 0) (hc : 0 < c)
    (hm : ∀ᵐ x ∂μ, ‖f x‖ = c) : (eLpNorm f s μ).toReal = c := by
  have hh : (fun x => ‖f x‖) =ᵐ[μ] fun _ => c := hm
  rw [← eLpNorm_norm f, eLpNorm_congr_ae hh, eLpNorm_const _ hs (by exact NeZero.ne μ)]
  simp [Real.norm_eq_abs,abs_of_pos hc]

private theorem mean_of_modulus (hp : 0 ≤ p) (hc : 0 < c)
    (hm : ∀ᵐ x ∂μ, ‖f x‖ = c) : endpointMean p μ f = c := by
  rcases hp.eq_or_lt with rfl|h
  · have hn : ∀ᵐ x ∂μ, f x ≠ 0 := hm.mono fun x hx => norm_pos_iff.mp (hx.symm ▸ hc)
    have hh : (fun x => log ‖f x‖) =ᵐ[μ] fun _ => log c :=
      hm.mono fun x hx => congrArg log hx
    have hi := (integrable_const (log c)).congr hh.symm
    simp only [endpointMean,geometricMean,if_pos (And.intro hn hi),
      integral_congr_ae hh]
    simpa using exp_log hc
  · rw [mean_finite h]
    exact eLpNorm_of_modulus (ENNReal.ofReal_pos.mpr h).ne' hc hm

end Means

variable {d : ℕ} {f : Torus d → ℂ} {q p c u v : ℝ}

/-- A nonzero scalar multiple of an inner function, in boundary form. -/
def BoundaryInnerMultiple (f : Torus d → ℂ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ᵐ z ∂Haar d, ‖f z‖ = c) ∧
    ∀ k : Freq d, ¬ (∀ j, 0 ≤ k j) → mFourierCoeff f k = 0

private theorem P₂_rigid (g : Ltwo d) (he : ‖P₂ g‖ = ‖g‖) : P₂ g = g := by
  have hip : inner ℂ (P₂ g) g = inner ℂ (P₂ g) (P₂ g) := by
    have hp := P₂_selfAdjoint (P₂ g) g
    rw [P₂_idempotent] at hp
    simp only [MeasureTheory.L2.inner_def, RCLike.inner_apply']
    exact hp
  have hz : ‖P₂ g - g‖^2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),hip,← norm_sq_eq_re_inner,he]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

private theorem projection_rigid (hf : AEStronglyMeasurable f (Haar d))
    (hc : 0 < c) (h1 : ∀ᵐ z ∂Haar d, ‖f z‖ = c)
    (h2 : ∀ᵐ z ∂Haar d, ‖projection f z‖ = c) :
    BoundaryInnerMultiple f := by
  have hf2 : MemLp f 2 (Haar d) := MemLp.of_bound hf c (h1.mono fun _ h => h.le)
  have he : ‖P₂ (hf2.toLp f)‖ = ‖hf2.toLp f‖ := by
    rw [Lp.norm_def,← eLpNorm_congr_ae (projection_two hf2),Lp.norm_toLp f hf2,
      eLpNorm_of_modulus (by norm_num : (2:ℝ≥0∞) ≠ 0) hc h1,
      eLpNorm_of_modulus (by norm_num : (2:ℝ≥0∞) ≠ 0) hc h2]
  have hh := P₂_spec (hf2.toLp f)
  rw [P₂_rigid _ he] at hh
  refine ⟨⟨c,hc,h1⟩,?_⟩
  intro k hk
  have h := hh k
  rwa [if_neg hk,coeff_congr hf2.coeFn_toLp] at h

theorem equality_in_rectangle {Q : ℝ≥0∞} (hQ : Q ≠ 0)
    (hu : 1 < u) (huq : u < q) (hqQ : ENNReal.ofReal q ≤ Q)
    (hp : 0 ≤ p) (hpv : p < v) (hvu : v < u) (hC : Contract d u v)
    (hf : MemLp f Q (Haar d)) (hne : ¬ f =ᵐ[Haar d] 0) :
    endpointMean p (Haar d) (projection f) = (eLpNorm f Q (Haar d)).toReal ↔
      BoundaryInnerMultiple f := by
  have hu0 := zero_lt_one.trans hu
  have hq := hu0.trans huq
  have hv := hp.trans_lt hpv
  have hfq := hf.mono_exponent hqQ
  have huq' := ENNReal.ofReal_le_ofReal huq.le
  have hfu := hfq.mono_exponent huq'
  constructor
  · intro he
    let c := (eLpNorm f Q (Haar d)).toReal
    have hc : 0 < c :=
      ENNReal.toReal_pos (fun hz => hne ((eLpNorm_eq_zero_iff hf.1 hQ).mp hz)) hf.2.ne
    have hg := (projection_spec hu hfu).1
    have hgv := hg.mono_exponent (ENNReal.ofReal_le_ofReal hvu.le)
    have hgpv := mean_mono hp hv hpv.le hgv
    have hgvfu : endpointMean v (Haar d) (projection f) ≤ endpointMean u (Haar d) f := by
      rw [mean_finite hv,mean_finite hu0]
      exact ENNReal.toReal_mono hfu.2.ne (hC.apply hu hfu)
    have hfuq := mean_mono hu0.le hq huq.le hfq
    have hfqc : endpointMean q (Haar d) f ≤ c := by
      rw [mean_finite hq]
      exact ENNReal.toReal_mono hf.2.ne (eLpNorm_le_eLpNorm_of_exponent_le hqQ hf.1)
    have hcgv : c ≤ endpointMean v (Haar d) (projection f) := he.symm.trans_le hgpv
    have hu' := le_antisymm (hfuq.trans hfqc) (hcgv.trans hgvfu)
    have hq' := le_antisymm hfqc (hu'.symm.trans_le hfuq)
    have hv' := le_antisymm (hgvfu.trans_eq hu') hcgv
    exact projection_rigid hf.1 hc
      (finite_mean_rigid hu0 huq hc hfq hu' hq')
      (endpointMean_rigid hp hpv hc hgv he hv')
  · rintro ⟨⟨c,hc,hm⟩,hs⟩
    have hpj : Projected f f := by
      intro k
      split
      · rfl
      · exact hs k (by assumption)
    have hg := projection_eq_of_projected hpj hu hfu
    rw [eLpNorm_of_modulus hQ hc hm]
    apply mean_of_modulus hp hc
    filter_upwards [hg,hm] with z he hz
    rwa [he]

theorem equality_finite (hd : 3 ≤ d) (hq : q₀ d ≤ q) (hneq : q ≠ 2)
    (hf : MemLp f (ENNReal.ofReal q) (Haar d)) (hne : ¬ f =ᵐ[Haar d] 0) :
    endpointMean (a d q) (Haar d) (projection f) =
      (eLpNorm f (ENNReal.ofReal q) (Haar d)).toReal ↔ BoundaryInnerMultiple f := by
  obtain ⟨u,v,hu,huq,hv,_,hvu,hC⟩ := (strict_rectangles d hd).1 q hq hneq
  have ha : 0 ≤ a d q := a_nonneg hq
  exact equality_in_rectangle (ENNReal.ofReal_pos.mpr (zero_lt_one.trans (hu.trans huq))).ne'
    hu huq le_rfl ha hv hvu hC hf hne

theorem equality_threshold (hd : 3 ≤ d)
    (hf : MemLp f (ENNReal.ofReal (q₀ d)) (Haar d)) (hne : ¬ f =ᵐ[Haar d] 0) :
    geometricMean (Haar d) (projection f) =
      (eLpNorm f (ENNReal.ofReal (q₀ d)) (Haar d)).toReal ↔ BoundaryInnerMultiple f := by
  simpa [a_eq_zero,endpointMean] using equality_finite hd le_rfl (q₀_bounds hd).2.ne hf hne

theorem equality_infinity (hd : 3 ≤ d) (hf : MemLp f ∞ (Haar d)) (hne : ¬ f =ᵐ[Haar d] 0) :
    endpointMean (aInf d) (Haar d) (projection f) =
      (eLpNorm f ∞ (Haar d)).toReal ↔ BoundaryInnerMultiple f := by
  obtain ⟨u,v,hu,hv,_,hvu,hC⟩ := (strict_rectangles d hd).2
  have ha : 0 ≤ aInf d := by unfold aInf; positivity
  exact equality_in_rectangle (by simp) hu (show u < u+1 by linarith) le_top
    ha hv hvu hC hf hne

end Riesz

