import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.Conformal
import Riesz.Cancellation

/-!
# Sub-mean inequality from the real Hessian

We average rotations and differentiate along real lines. The two derivatives
in perpendicular directions add to the average Laplacian. At an interior
maximum, adding a small strictly convex quadratic yields a contradiction.
-/

noncomputable section
namespace Riesz
open MeasureTheory Set Metric Filter
open scoped Topology Interval

/-- The ordinary real Hessian trace in the coordinates (1,i). -/
def planeLap (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fderiv ℝ u) z 1 1 +
    fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I

namespace Submean

private lemma rot_trace (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (w : ℂ) :
    B w w + B (w * Complex.I) (w * Complex.I) =
    ‖w‖^2 * (B 1 1 + B Complex.I Complex.I) := by
  have h₁ : w = w.re • (1:ℂ) + w.im • Complex.I := by
    simp [Complex.real_smul, Complex.re_add_im]
  have h₂ : w * Complex.I = (-w.im) • (1:ℂ) + w.re • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [h₂]
  conv_lhs => lhs; rw [h₁]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma second_nonpos {f f' : ℝ → ℝ} {v : ℝ}
    (hm : IsLocalMax f 0) (h₁ : ∀ t, HasDerivAt f (f' t) t)
    (h₂ : HasDerivAt f' v 0) : v ≤ 0 := by
  by_contra! hv
  have he : deriv f = f' := funext fun x ↦ (h₁ x).deriv
  have hd : deriv (deriv f) 0 = v := by rw [he, h₂.deriv]
  have hmin := isLocalMin_of_deriv_deriv_pos (hd.symm ▸ hv) hm.deriv_eq_zero
    (h₁ 0).continuousAt
  have hc : f =ᶠ[𝓝 0] fun _ ↦ f 0 := by
    filter_upwards [hm, hmin] with x h h'
    exact le_antisymm h h'
  have hzero : deriv (deriv f) 0 = 0 := by
    rw [hc.deriv.deriv_eq]
    simp
  linarith

/-- Compact-interval differentiation for a jointly continuous derivative. -/
private lemma interval_deriv {F G : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (hd : ∀ t θ, HasDerivAt (fun x ↦ F x θ) (G t θ) t) (x : ℝ) :
    HasDerivAt (fun t ↦ ∫ θ in (0:ℝ)..2 * Real.pi, F t θ)
      (∫ θ in (0:ℝ)..2 * Real.pi, G x θ) x := by
  have hcomp : IsCompact (closedBall x 1 ×ˢ uIcc 0 (2 * Real.pi)) :=
    (isCompact_closedBall _ _).prod isCompact_uIcc
  obtain ⟨C,hC⟩ := hcomp.exists_bound_of_continuousOn hG.continuousOn
  have hf (t : ℝ) : Continuous (F t) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hg (t : ℝ) : Continuous (G t) :=
    hG.comp (continuous_const.prodMk continuous_id)
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ ↦ C)
    (closedBall_mem_nhds x (show (0:ℝ) < 1 by norm_num))
    (Eventually.of_forall fun t ↦ (hf t).aestronglyMeasurable)
    ((hf x).intervalIntegrable _ _)
    (hg x).aestronglyMeasurable
    (ae_of_all _ fun θ hθ t ht ↦ hC (t,θ) ⟨ht, uIoc_subset_uIcc hθ⟩)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ t _ ↦ hd t θ)).2

private def rot (θ : ℝ) : ℂ := circleMap 0 1 θ

private lemma rot_cont : Continuous rot := continuous_circleMap 0 1

private lemma rot_norm (θ : ℝ) : ‖rot θ‖ = 1 := by
  simp [rot]

private def av (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ θ in (0:ℝ)..2 * Real.pi, u (rot θ * z)

private lemma av_cont {u : ℂ → ℝ} (hu : Continuous u) : Continuous (av u) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z θ ↦ u (rot θ * z)) (hu.comp ((rot_cont.comp continuous_snd).mul
      continuous_fst)) _ _

private lemma av_eq (u : ℂ → ℝ) (z : ℂ) :
    av u z = (2 * Real.pi) * Real.circleAverage u 0 ‖z‖ := by
  rw [Real.circleAverage_eq_integral_add (Complex.arg z), smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity)]
  unfold av
  apply intervalIntegral.integral_congr
  intro θ _
  have hw : circleMap 0 ‖z‖ (Complex.arg z) = z := by
    rw [circleMap_zero, Complex.norm_mul_exp_arg_mul_I]
  have he := circleMap_zero_mul 1 ‖z‖ θ (Complex.arg z)
  rw [hw, one_mul] at he
  exact congrArg u he


private def dU (u : ℂ → ℝ) (z a : ℂ) : ℝ :=
  ∫ θ in (0:ℝ)..2 * Real.pi, fderiv ℝ u (rot θ * z) (rot θ * a)

private def ddU (u : ℂ → ℝ) (z a : ℂ) (θ : ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ u) (rot θ * z) (rot θ * a) (rot θ * a)

private lemma ddU_cont {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (z a : ℂ) :
    Continuous (ddU u z a) := by
  have h2 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  exact (((h2.continuous_fderiv one_ne_zero).comp (rot_cont.mul continuous_const)).clm_apply
    (rot_cont.mul continuous_const)).clm_apply (rot_cont.mul continuous_const)

private lemma av_line {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (z a : ℂ) :
    (∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ av u (z + r • a)) (dU u (z + t • a) a) t) ∧
    HasDerivAt (fun t : ℝ ↦ dU u (z + t • a) a)
      (∫ θ in (0:ℝ)..2 * Real.pi, ddU u z a θ) 0 := by
  let X (t θ : ℝ) := rot θ * (z + t • a)
  let V (θ : ℝ) := rot θ * a
  let F (t θ : ℝ) := u (X t θ)
  let G (t θ : ℝ) := fderiv ℝ u (X t θ) (V θ)
  let H (t θ : ℝ) := fderiv ℝ (fderiv ℝ u) (X t θ) (V θ) (V θ)
  have h2 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hX : Continuous (Function.uncurry X) :=
    (rot_cont.comp continuous_snd).mul
      (continuous_const.add (continuous_fst.smul continuous_const))
  have hV : Continuous (fun p : ℝ × ℝ ↦ V p.2) :=
    (rot_cont.comp continuous_snd).mul continuous_const
  have hF : Continuous (Function.uncurry F) := hu.continuous.comp hX
  have hG : Continuous (Function.uncurry G) := (h2.continuous.comp hX).clm_apply hV
  have hH : Continuous (Function.uncurry H) :=
    (((h2.continuous_fderiv one_ne_zero).comp hX).clm_apply hV).clm_apply hV
  have dx (t θ : ℝ) : HasDerivAt (fun r ↦ X r θ) (V θ) t := by
    have h := ((hasDerivAt_id' t).smul_const (V θ)).const_add (rot θ * z)
    simpa only [X, V, mul_add, mul_smul_comm, one_smul] using h
  have df (t θ : ℝ) : HasDerivAt (fun r ↦ F r θ) (G t θ) t :=
    ((hu.differentiable (by norm_num)) (X t θ)).hasFDerivAt.comp_hasDerivAt t (dx t θ)
  have dg (t θ : ℝ) : HasDerivAt (fun r ↦ G r θ) (H t θ) t := by
    have h := ((h2.differentiable (by norm_num)) (X t θ)).hasFDerivAt.comp_hasDerivAt t (dx t θ)
    simpa only [Function.comp_apply, map_zero, add_zero] using
      h.clm_apply (hasDerivAt_const t (V θ))
  refine ⟨interval_deriv hF hG df, ?_⟩
  have hh : H 0 = ddU u z a := by
    funext θ
    simp [H, X, V, ddU]
  have h := interval_deriv hG hH dg 0
  rw [hh] at h
  exact h

private lemma av_trace_nonneg {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hlap : ∀ z, ‖z‖ < 1 → 0 ≤ planeLap u z) (z : ℂ) (hz : ‖z‖ < 1) :
    0 ≤ (∫ θ in (0:ℝ)..2 * Real.pi, ddU u z 1 θ) +
      (∫ θ in (0:ℝ)..2 * Real.pi, ddU u z Complex.I θ) := by
  rw [← intervalIntegral.integral_add ((ddU_cont hu z 1).intervalIntegrable _ _)
    ((ddU_cont hu z Complex.I).intervalIntegrable _ _)]
  apply intervalIntegral.integral_nonneg (by positivity)
  intro θ _
  simp only [ddU, mul_one, rot_trace, rot_norm, one_pow, one_mul]
  exact hlap (rot θ * z) (by simpa [norm_mul, rot_norm] using hz)

private lemma penalized_nonpos {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (z a : ℂ) (ha : ‖a‖ = 1) (ε : ℝ)
    (hm : IsLocalMax (fun w ↦ av u w + ε * ‖w‖^2) z) :
    (∫ θ in (0:ℝ)..2 * Real.pi, ddU u z a θ) + ε * 2 ≤ 0 := by
  let b := 2 * (z.re * a.re + z.im * a.im)
  have hp (t : ℝ) : ‖z + t • a‖^2 = ‖z‖^2 + (b*t + t^2) := by
    have hh : a.re * a.re + a.im * a.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ha, one_pow]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    unfold b
    linear_combination t^2 * hh
  have hx : IsLocalMax
      (fun t : ℝ ↦ av u (z + t • a) + ε * (‖z‖^2 + (b*t+t^2))) 0 := by
    have ht : Tendsto (fun t : ℝ ↦ z + t • a) (𝓝 0) (𝓝 z) := by
      simpa using (continuous_const.add (continuous_id.smul continuous_const) :
        Continuous (fun t : ℝ ↦ z + t • a)).tendsto 0
    have hf : ∀ᶠ w in 𝓝 z, av u w + ε * ‖w‖^2 ≤ av u z + ε * ‖z‖^2 := hm
    filter_upwards [ht.eventually hf] with t h
    simpa only [hp, zero_smul, add_zero, mul_zero, zero_pow (by decide : 2 ≠ 0)] using h
  obtain ⟨h1,h2⟩ := av_line hu z a
  apply second_nonpos (f' := fun t : ℝ ↦ dU u (z + t • a) a + ε * (b + 2*t)) hx
  · intro t
    have ht := hasDerivAt_id' t
    simpa using (h1 t).add ((((ht.const_mul b).add (ht.pow 2)).const_add (‖z‖^2)).const_mul ε)
  · simpa using h2.add ((((hasDerivAt_id' (0:ℝ)).const_mul 2).const_add b).const_mul ε)

end Submean

open Submean in
/-- Real C² functions on the plane with nonnegative Laplacian satisfy the
unit-circle sub-mean inequality. -/
theorem plane_submean_of_unit {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hlap : ∀ z, ‖z‖ < 1 → 0 ≤ planeLap u z) :
    u 0 ≤ Real.circleAverage u 0 1 := by
  by_contra! h
  let ε := Real.pi * (u 0 - Real.circleAverage u 0 1)
  have hε : 0 < ε := mul_pos Real.pi_pos (sub_pos.mpr h)
  let G (z : ℂ) := av u z + ε * ‖z‖^2
  have hG : Continuous G := (av_cont hu.continuous).add
    (continuous_const.mul (continuous_norm.pow 2))
  have h0 : (0:ℂ) ∈ closedBall (0:ℂ) 1 := by simp
  obtain ⟨z, hz, hm⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    ⟨0,h0⟩ hG.continuousOn
  have hlt : ‖z‖ < 1 := by
    have hle : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hz
    apply lt_of_le_of_ne hle
    intro he
    have hb : G 0 ≤ G z := hm h0
    simp only [G, av_eq, norm_zero, Real.circleAverage_zero, he, one_pow] at hb
    norm_num at hb
    unfold ε at *
    linarith
  have hm' : IsLocalMax G z :=
    hm.isLocalMax (mem_of_superset (ball_mem_nhds z
      (show 0 < 1 - ‖z‖ by linarith)) (by
        intro w hw
        rw [mem_closedBall, dist_zero_right]
        rw [mem_ball, dist_eq_norm] at hw
        linarith [norm_sub_norm_le w z]))
  have h1 := penalized_nonpos hu z 1 norm_one ε hm'
  have h2 := penalized_nonpos hu z Complex.I Complex.norm_I ε hm'
  linarith [av_trace_nonneg hu hlap z hlt]

theorem plane_submean {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hlap : ∀ z, 0 ≤ planeLap u z) :
    u 0 ≤ Real.circleAverage u 0 1 :=
  plane_submean_of_unit hu (fun z _ ↦ hlap z)


open InnerProductSpace in
private lemma analytic_hessian_trace {F : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ F z) :
    fderiv ℝ (fderiv ℝ F) z 1 1 +
      fderiv ℝ (fderiv ℝ F) z Complex.I Complex.I = 0 := by
  have he := h.harmonicAt.2.eq_of_nhds
  simpa only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] using he

open Submean in
/-- The Hessian trace transforms by the squared conformal factor, even at
a critical point. There is no inverse map in this computation. -/
theorem planeLap_comp_analyticAt {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    {F : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ F z) :
    planeLap (u ∘ F) z = ‖fderiv ℝ F z 1‖^2 * planeLap u (F z) := by
  have hf : ContDiffAt ℝ 2 F z := h.harmonicAt.1
  have hu' : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hf' : ContDiffAt ℝ 1 (fderiv ℝ F) z := hf.fderiv_right (by norm_num)
  have hdf := hf.differentiableAt (by norm_num)
  have hDu := hu'.differentiable (by norm_num) (F z)
  have hDf := hf'.differentiableAt (by norm_num)
  have e : fderiv ℝ (u ∘ F) =ᶠ[𝓝 z]
      fun w ↦ (fderiv ℝ u (F w)).comp (fderiv ℝ F w) := by
    filter_upwards [h.eventually_analyticAt] with w hw
    exact fderiv_comp w (hu.differentiable (by norm_num) (F w))
      (hw.differentiableAt.restrictScalars ℝ)
  have hsnd (a : ℂ) :
      fderiv ℝ (fderiv ℝ (u ∘ F)) z a a =
        fderiv ℝ u (F z) (fderiv ℝ (fderiv ℝ F) z a a) +
          fderiv ℝ (fderiv ℝ u) (F z) (fderiv ℝ F z a) (fderiv ℝ F z a) := by
    rw [e.fderiv_eq]
    change fderiv ℝ (fun w ↦ ((fderiv ℝ u ∘ F) w).comp (fderiv ℝ F w)) z a a = _
    rw [fderiv_clm_comp (hDu.comp z hdf) hDf, fderiv_comp z hDu hdf]
    rfl
  have hi : fderiv ℝ F z Complex.I = fderiv ℝ F z 1 * Complex.I := by
    rw [(differentiableAt_complex_iff_differentiableAt_real.mp h.differentiableAt).2,
      smul_eq_mul, mul_comm]
  unfold planeLap
  rw [hsnd, hsnd, add_add_add_comm, ← map_add, analytic_hessian_trace h, map_zero,
    zero_add, hi, rot_trace]

private lemma analytic_disk_radius {F : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F (closedBall 0 |(1 : ℝ)|)) :
    ∃ R : ℝ, 1 < R ∧ AnalyticOnNhd ℂ F (closedBall 0 R) := by
  let D := closedBall (0 : ℂ) 2 \ {z | AnalyticAt ℂ F z}
  have hc : IsCompact D :=
    (isCompact_closedBall _ _).diff (isOpen_analyticAt ℂ F)
  by_cases hD : D.Nonempty
  · obtain ⟨z, hz, hm⟩ := hc.exists_isMinOn hD continuous_norm.continuousOn
    have hz' : 1 < ‖z‖ := by
      by_contra! hb
      exact hz.2 (hf z (by simpa [mem_closedBall] using hb))
    obtain ⟨R,hR,hzR⟩ := exists_between hz'
    refine ⟨R,hR,fun w hw ↦ ?_⟩
    by_contra h
    have hw' : ‖w‖ ≤ R := by simpa [mem_closedBall] using hw
    have h2 : ‖z‖ ≤ 2 := by simpa [mem_closedBall] using hz.1
    have hwD : w ∈ D := ⟨by simp [mem_closedBall]; linarith, h⟩
    exact (not_le_of_gt (hw'.trans_lt hzR)) (hm hwD)
  · exact ⟨2,by norm_num,fun w hw ↦ by
      by_contra h
      exact hD ⟨w,hw,h⟩⟩

/-- Local analytic composition on a neighborhood of the closed unit disk.
A smooth cutoff is used away from the disk only. -/
theorem plane_submean_analytic {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hlap : ∀ z, 0 ≤ planeLap u z)
    {F : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F (closedBall 0 |(1 : ℝ)|)) :
    u (F 0) ≤ Real.circleAverage (u ∘ F) 0 1 := by
  obtain ⟨R,hR,hfR⟩ := analytic_disk_radius hf
  obtain ⟨r,hr,hrR⟩ := exists_between hR
  let b : ContDiffBump (0 : ℂ) := ⟨r,R,by linarith,hrR⟩
  let v (w : ℂ) := b w * u (F w)
  have he (w : ℂ) (hw : ‖w‖ ≤ 1) : v =ᶠ[𝓝 w] u ∘ F := by
    have hwb : w ∈ ball (0 : ℂ) b.rIn := by simpa [b,mem_ball] using hw.trans_lt hr
    filter_upwards [b.eventuallyEq_one_of_mem_ball hwb] with y hy
    simp [v,hy]
  have hv : ContDiff ℝ 2 v := by
    apply contDiff_iff_contDiffAt.mpr
    intro w
    by_cases h : w ∈ closedBall (0 : ℂ) R
    · exact b.contDiffAt.mul (hu.contDiffAt.comp w (hfR w h).harmonicAt.1)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
      have hle : b.rOut ≤ dist y 0 := le_of_lt (lt_of_not_ge hy)
      simp [v,b.zero_of_le_dist hle]
  have hl (w : ℂ) (hw : ‖w‖ < 1) : 0 ≤ planeLap v w := by
    have ee : planeLap v w = planeLap (u ∘ F) w := by
      unfold planeLap
      rw [((he w hw.le).fderiv (𝕜 := ℝ)).fderiv_eq]
    rw [ee, planeLap_comp_analyticAt hu (hf w (by simpa [mem_closedBall] using hw.le))]
    exact mul_nonneg (sq_nonneg _) (hlap _)
  have hec : Real.circleAverage v 0 1 = Real.circleAverage (u ∘ F) 0 1 := by
    apply Real.circleAverage_congr_sphere
    exact fun z hz ↦ (he z (by simpa [mem_sphere] using
      (show dist z 0 ≤ |(1:ℝ)| from (mem_sphere.mp hz).le))).eq_of_nhds
  have h := plane_submean_of_unit hv hl
  rw [hec, (he 0 (by simp)).eq_of_nhds] at h
  exact h


section Orbits

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Transfer any continuous analytic-disk inequality to the probability
space. All integrability inputs for Fubini follow from compactness. -/
theorem HasAnalyticOrbits.integral_nonneg_of_disks {W : Ω → ℂ}
    (hW : HasAnalyticOrbits μ W) (hc : Continuous W)
    {u : ℂ → ℝ} (hu : Continuous u)
    (hdisc : ∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F (closedBall 0 |(1:ℝ)|) →
      F 0 = 0 → 0 ≤ Real.circleAverage (u ∘ F) 0 1) :
    0 ≤ ∫ x, u (W x) ∂μ := by
  obtain ⟨R, F, hr, ha, hz, he, hm⟩ := hW
  let U (x : Ω) := u (W x)
  have hU : Continuous U := hu.comp hc
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hU.continuousOn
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
  have heq : (∫ x, Real.circleAverage (u ∘ F x) 0 1 ∂μ) = ∫ x, U x ∂μ := by
    simp_rw [Real.circleAverage_def, Function.comp_apply, he, smul_eq_mul]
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
  exact integral_nonneg fun x ↦ hdisc (F x) (ha x) (hz x)

/-- Sub-mean for the analytic polynomial products used in the deficit bound. -/
theorem HasAnalyticOrbits.submean {W : Ω → ℂ} (hW : HasAnalyticOrbits μ W)
    (hc : Continuous W) {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hlap : ∀ z, 0 ≤ planeLap u z) :
    u 0 ≤ ∫ x, u (W x) ∂μ := by
  have hh : 0 ≤ ∫ x, u (W x) - u 0 ∂μ := by
    apply hW.integral_nonneg_of_disks hc (u := fun z ↦ u z - u 0)
      (hu.continuous.sub continuous_const)
    intro F hF h0
    have hint : CircleIntegrable (u ∘ F) 0 1 :=
      (hu.continuous.comp_continuousOn
        (hF.continuousOn.mono sphere_subset_closedBall)).circleIntegrable'
    change 0 ≤ Real.circleAverage (fun z ↦ (u ∘ F) z - u 0) 0 1
    rw [Real.circleAverage_fun_sub hint (circleIntegrable_const _ _ _),
      Real.circleAverage_const, sub_nonneg]
    simpa only [h0] using plane_submean_analytic hu hlap hF
  have hint : Integrable (fun x ↦ u (W x)) μ :=
    (hu.continuous.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hint (integrable_const _), integral_const] at hh
  simpa [sub_nonneg] using hh

end Orbits
end Riesz
