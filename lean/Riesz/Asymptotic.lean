import Riesz.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp

/-! # Two-jet of the finite sharpness witness -/
noncomputable section
namespace Riesz.Witness
open MeasureTheory Set Filter Topology

def Dsq (k l x S : ℝ) : ℝ :=
  (1 + k*x*(S-2) + l*x^2*((S-2)^2-2))^2 + x*S

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [CompactSpace Ω] [BorelSpace Ω] [T2Space Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Ω → ℝ}

omit [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω] in
private theorem dsq_pos (hS : Continuous S) (k l : ℝ) :
    ∀ᶠ x in 𝓝 (0:ℝ), ∀ z, 0 < Dsq k l x (S z) := by
  let W := {p : ℝ × Ω | 0 < Dsq k l p.1 (S p.2)}
  have hw : IsOpen W := by
    apply isOpen_lt continuous_const
    unfold Dsq
    fun_prop
  have h0 : ({(0:ℝ)} : Set ℝ) ×ˢ (univ : Set Ω) ⊆ W := by
    rintro ⟨x,z⟩ ⟨hx,_⟩
    change x = 0 at hx
    simp [W,hx,Dsq]
  obtain ⟨U,V,hU,_,h0U,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hw h0
  filter_upwards [hU.mem_nhds (h0U (mem_singleton _))] with x hx z
  exact hUV (show (x,z) ∈ U ×ˢ V from ⟨hx,hV (mem_univ z)⟩)

private theorem int_deriv {F D : ℝ → Ω → ℝ} 
    (hh : ∀ᶠ x in 𝓝 (0:ℝ), ∀ z, ContinuousAt (Function.uncurry F) (x,z) ∧
      ContinuousAt (Function.uncurry D) (x,z) ∧ HasDerivAt (fun y => F y z) (D x z) x) :
    ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt (fun y => ∫ z, F y z ∂μ) (∫ z, D x z ∂μ) x := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hh
  let R := Metric.closedBall (0:ℝ) (r/2)
  have hR : IsCompact R := isCompact_closedBall _ _
  have hR0 : R ∈ 𝓝 (0:ℝ) := Metric.closedBall_mem_nhds _ (by positivity)
  have hsub : R ⊆ Metric.ball (0:ℝ) r :=
    Metric.closedBall_subset_ball (by linarith)
  have hD : ContinuousOn (Function.uncurry D) (R ×ˢ (univ : Set Ω)) := by
    intro x hx
    exact ((h (hsub hx.1) x.2).2.1).continuousWithinAt
  obtain ⟨C,hC⟩ := (hR.prod isCompact_univ).exists_bound_of_continuousOn hD
  have hF (x) (hx : x ∈ R) : Continuous (F x) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (h (hsub hx) z).1.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  filter_upwards [eventually_eventually_nhds.mpr (show ∀ᶠ x in 𝓝 (0:ℝ), x ∈ R from hR0)] with x hx
  have hx0 := hx.self_of_nhds
  have hcD : Continuous (D x) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (h (hsub hx0) z).2.1.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have hi : Integrable (F x) μ := by
    simpa using (hF x hx0).continuousOn.integrableOn_compact (μ := μ)
      (isCompact_univ : IsCompact (univ : Set Ω))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => C) (s := R) hx
    (hx.mono fun y hy => (hF y hy).aestronglyMeasurable)
    hi hcD.aestronglyMeasurable (ae_of_all _ (fun z y hy => hC (y,z) ⟨hy,mem_univ _⟩))
    (integrable_const _) (ae_of_all _ fun z y hy => (h (hsub hy) z).2.2)).2

private theorem jet_limit {F D : ℝ → ℝ} {c : ℝ}
    (h0 : F 0 = 1) (h1 : D 0 = 1)
    (hd : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt F (D x) x)
    (hdd : HasDerivAt D (2*c) 0) :
    Tendsto (fun x => (F x - 1 - x) / x^2) (𝓝[>] (0:ℝ)) (𝓝 c) := by
  let G := fun x => F x - 1 - x - c*x^2
  let H := fun x => D x - 1 - 2*c*x
  have hG : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt G (H x) x := by
    filter_upwards [hd] with x hx
    have hm := (((hx.sub_const 1).sub (hasDerivAt_id' x)).sub
      ((hasDerivAt_pow 2 x).const_mul c))
    convert hm using 1
    unfold H
    norm_num
    ring
  have hH : HasDerivAt H 0 0 := by
    convert (hdd.sub_const 1).sub (hasDerivAt_const_mul (2*c)) using 1
    ring
  have hH0 : H 0 = 0 := by simp [H,h1]
  have hG0 : G 0 = 0 := by simp [G,h0]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε2 : 0 < ε/2 := by positivity
  have hh := (Metric.tendsto_nhds.mp hH.tendsto_slope_zero (ε/2) hε2)
  have hh' : ∀ᶠ y in 𝓝 (0:ℝ), y ≠ 0 → ‖H y‖ ≤ (ε/2)*‖y‖ := by
    rw [eventually_nhdsWithin_iff] at hh
    filter_upwards [hh] with y hy hne
    have h := hy hne
    simp only [zero_add,hH0,sub_zero,dist_zero_right,norm_smul,norm_inv] at h
    exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hne)).mp h.le |>.trans_eq (mul_comm _ _)
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hG.and hh')
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with x hx hxr
  change 0 < x at hx
  have hmem (y : ℝ) (hy : y ∈ Icc 0 x) : y ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_of_nonneg hy.1]
    exact hy.2.trans_lt hxr
  have hmv := (convex_Icc (0:ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := G) (f' := H) (C := (ε/2)*x)
    (fun y hy => (h (hmem y hy)).1.hasDerivWithinAt)
    (fun y hy => by
      by_cases he : y = 0
      · rw [he,hH0,norm_zero]
        positivity
      · apply ((h (hmem y hy)).2 he).trans
        rw [Real.norm_eq_abs,abs_of_nonneg hy.1]
        exact mul_le_mul_of_nonneg_left hy.2 hε2.le)
    (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le)
  rw [hG0,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hx] at hmv
  rw [Real.dist_eq,div_sub' (by positivity : x^2 ≠ 0),mul_comm (x^2) c,abs_div,abs_of_pos (by positivity : 0<x^2)]
  exact (div_lt_iff₀ (by positivity : 0<x^2)).mpr (hmv.trans_lt
    (by nlinarith only [show 0 < ε*x^2 by positivity]))


private def w (k l x s : ℝ) := 1 + k*x*(s-2) + l*x^2*((s-2)^2-2)
private def w' (k l x s : ℝ) := k*(s-2) + 2*l*x*((s-2)^2-2)
private def d1 (k l x s : ℝ) := 2 * w k l x s * w' k l x s + s
private def d2 (k l x s : ℝ) := 2 * (w' k l x s)^2 + 4 * w k l x s * l * ((s-2)^2-2)

private theorem deriv_dsq (k l x s : ℝ) :
    HasDerivAt (fun y => Dsq k l y s) (d1 k l x s) x ∧
    HasDerivAt (fun y => d1 k l y s) (d2 k l x s) x := by
  have hw : HasDerivAt (fun y => w k l y s) (w' k l x s) x := by
    have h := ((((hasDerivAt_id' x).const_mul k).mul_const (s-2)).const_add 1).add
      (((hasDerivAt_pow 2 x).const_mul l).mul_const ((s-2)^2-2))
    convert h using 1
    unfold w'
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hw' : HasDerivAt (fun y => w' k l y s) (2*l*((s-2)^2-2)) x := by
    convert (((hasDerivAt_id' x).const_mul (2*l)).mul_const ((s-2)^2-2)).const_add (k*(s-2)) using 1
    ring
  constructor
  · convert (hw.pow 2).add ((hasDerivAt_id' x).mul_const s) using 1
    unfold d1
    norm_num
  · convert (((hw.const_mul 2).mul hw').add_const s) using 1
    unfold d2
    ring

omit [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω] [CompactSpace Ω] in
private theorem geom_cont (k l : ℝ) (hS : Continuous S) :
    Continuous (fun p : ℝ × Ω => Dsq k l p.1 (S p.2)) ∧
    Continuous (fun p : ℝ × Ω => d1 k l p.1 (S p.2)) ∧
    Continuous (fun p : ℝ × Ω => d2 k l p.1 (S p.2)) := by
  unfold Dsq d1 d2 w w'
  refine ⟨?_,?_,?_⟩ <;> fun_prop

private theorem int_lin (hS : Continuous S) (h₂ : (∫ z, S z ∂μ) = 2)
    (h₄ : (∫ z, (S z)^2 ∂μ) = 6) (V : Ω → ℝ) (a b c : ℝ)
    (h : ∀ z, V z = a * (S z - 2)^2 + b * (S z - 2) + c) :
    (∫ z, V z ∂μ) = a*2+c := by
  have hi : Integrable S μ := by
    simpa using hS.continuousOn.integrableOn_compact (μ := μ)
      (isCompact_univ : IsCompact (univ : Set Ω))
  have hi2 : Integrable (fun z => (S z)^2) μ := by
    simpa using (hS.pow 2).continuousOn.integrableOn_compact (μ := μ)
      (isCompact_univ : IsCompact (univ : Set Ω))
  have he (z) : V z = (a*(S z)^2 + (b-4*a)*S z) + (4*a-2*b+c) := by
    rw [h z]
    ring
  have hsum : Integrable (fun z => a*(S z)^2 + (b-4*a)*S z) μ :=
    (hi2.const_mul _).add (hi.const_mul _)
  simp_rw [he]
  rw [integral_add hsum (integrable_const _),integral_add (hi2.const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,h₂,h₄]
  simp
  ring

private theorem inner_jet (hS : Continuous S) (h₂ : (∫ z, S z ∂μ) = 2)
    (h₄ : (∫ z, (S z)^2 ∂μ) = 6) (k l : ℝ) (φ ψ χ : ℝ → ℝ)
    (hφ : ∀ t, 0 < t → HasDerivAt φ (ψ t) t)
    (hψ : ∀ t, 0 < t → HasDerivAt ψ (χ t) t)
    (hχ : ∀ t, 0 < t → ContinuousAt χ t) :
    ∃ D : ℝ → ℝ, D 0 = 2 * ψ 1 ∧
      (∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt
        (fun y => ∫ z, φ (Dsq k l y (S z)) ∂μ) (D x) x) ∧
      HasDerivAt D (4*k^2 * ψ 1 + (4 + 2*(2*k+1)^2) * χ 1) 0 := by
  let F := fun x z => φ (Dsq k l x (S z))
  let D := fun x z => ψ (Dsq k l x (S z)) * d1 k l x (S z)
  let H := fun x z => χ (Dsq k l x (S z)) * d1 k l x (S z) * d1 k l x (S z) +
    ψ (Dsq k l x (S z)) * d2 k l x (S z)
  obtain ⟨hU,hV,hW⟩ := geom_cont k l hS
  have hf : ∀ᶠ x in 𝓝 (0:ℝ), ∀ z, ContinuousAt (Function.uncurry F) (x,z) ∧
      ContinuousAt (Function.uncurry D) (x,z) ∧ HasDerivAt (fun y => F y z) (D x z) x := by
    filter_upwards [dsq_pos hS k l] with x hx z
    exact ⟨(hφ _ (hx z)).continuousAt.comp (x := (x,z)) hU.continuousAt,
      ((hψ _ (hx z)).continuousAt.comp (x := (x,z)) hU.continuousAt).mul hV.continuousAt,
      (hφ _ (hx z)).comp x (deriv_dsq k l x (S z)).1⟩
  have hd : ∀ᶠ x in 𝓝 (0:ℝ), ∀ z, ContinuousAt (Function.uncurry D) (x,z) ∧
      ContinuousAt (Function.uncurry H) (x,z) ∧ HasDerivAt (fun y => D y z) (H x z) x := by
    filter_upwards [dsq_pos hS k l,hf] with x hx hv z
    have h1 := (hχ _ (hx z)).comp (x := (x,z)) hU.continuousAt
    have h2 := (hψ _ (hx z)).continuousAt.comp (x := (x,z)) hU.continuousAt
    have h3 := ((hψ _ (hx z)).comp x (deriv_dsq k l x (S z)).1).mul
      (deriv_dsq k l x (S z)).2
    refine ⟨(hv z).2.1, ((h1.mul hV.continuousAt).mul hV.continuousAt).add
      (h2.mul hW.continuousAt),?_⟩
    exact h3
  refine ⟨fun x => ∫ z, D x z ∂μ,?_,int_deriv hf,?_⟩
  · have h := int_lin hS h₂ h₄ (D 0) 0 (ψ 1 * (2*k+1)) (2 * ψ 1) (by
      intro z
      simp [D, Dsq,d1,w,w']
      ring)
    simpa using h
  · have h := int_lin hS h₂ h₄ (H 0) (χ 1 * (2*k+1)^2 + ψ 1 * (2*k^2+4*l))
      (4*(2*k+1)*χ 1) (4 * χ 1 - 8*l*ψ 1) (by
      intro z
      simp [H,Dsq,d1,d2,w,w']
      ring)
    have hd0 := (int_deriv (μ := μ) hd).self_of_nhds
    rw [h] at hd0
    convert hd0 using 1
    ring


/-- The second-order coefficient of the normalized positive-exponent mean.
No sign or size assumption on the continuous S is needed beyond its two moments. -/
theorem mean_expansion (hS : Continuous S) (h₂ : (∫ z, S z ∂μ) = 2)
    (h₄ : (∫ z, (S z)^2 ∂μ) = 6) (k l q : ℝ) (hq : 0 < q) :
    Tendsto (fun x : ℝ => ((∫ z, Dsq k l x (S z) ^ (q/2) ∂μ) ^ (1/q) - 1 - x)/x^2)
      (𝓝[>] 0) (𝓝 (k^2 + (q-2)/4*(2*k+1)^2 -1/2)) := by
  let A := fun x => ∫ z, Dsq k l x (S z) ^ (q/2) ∂μ
  have h0 : A 0 = 1 := by simp [A,Dsq]
  obtain ⟨D,h1,hd,hdd⟩ := inner_jet hS h₂ h₄ k l
    (fun t => t^(q/2))
    (fun t => (q/2) * t^(q/2-1))
    (fun t => (q/2) * ((q/2-1) * t^(q/2-1-1)))
    (fun t ht => Real.hasDerivAt_rpow_const (Or.inl ht.ne'))
    (fun t ht => (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (q/2))
    (fun t ht => continuousAt_const.mul (continuousAt_const.mul
      (continuousAt_id.rpow_const (Or.inl ht.ne'))))
  simp only [Real.one_rpow,mul_one] at h1 hdd
  have hD : D 0 = q := by linarith
  have hd0 : HasDerivAt A (D 0) 0 := hd.self_of_nhds
  let B := fun x => D x * (1/q) * A x ^ (1/q-1)
  have hB : B 0 = 1 := by
    unfold B
    rw [hD,h0,Real.one_rpow,mul_one,mul_one_div_cancel hq.ne']
  refine jet_limit (F := fun x => A x ^ (1/q)) (D := B) (by simp [h0]) hB ?_ ?_
  · have hpos : ∀ᶠ x in 𝓝 (0:ℝ), 0 < A x :=
      hd0.continuousAt.eventually (lt_mem_nhds (by rw [h0]; norm_num))
    filter_upwards [hd,hpos] with x hx hx0
    exact hx.rpow_const (Or.inl hx0.ne')
  · have hd2 := (hdd.mul_const (1/q)).mul
      (hd0.rpow_const (p := 1/q-1) (Or.inl (by rw [h0]; norm_num)))
    convert hd2 using 1
    simp only [h0,hD,Real.one_rpow,mul_one]
    field_simp
    ring

/-- Geometric mean of the projected witness Y, represented by S=Y². -/
theorem mean_zero_expansion (hS : Continuous S) (h₂ : (∫ z, S z ∂μ) = 2)
    (h₄ : (∫ z, (S z)^2 ∂μ) = 6) :
    Tendsto (fun x : ℝ => (Real.exp ((∫ z, Real.log (Dsq 0 0 x (S z)) ∂μ)/2) - 1 - x)/x^2)
      (𝓝[>] 0) (𝓝 (-1)) := by
  let A := fun x => ∫ z, Real.log (Dsq 0 0 x (S z)) ∂μ
  have h0 : A 0 = 0 := by simp [A,Dsq]
  obtain ⟨D,h1,hd,hdd⟩ := inner_jet hS h₂ h₄ 0 0 Real.log
    (fun t => t⁻¹) (fun t => -(t^2)⁻¹)
    (fun t ht => Real.hasDerivAt_log ht.ne')
    (fun t ht => by
      convert (hasDerivAt_id' t).inv ht.ne' using 1
      simp [div_eq_mul_inv])
    (fun t ht => by fun_prop (disch := positivity))
  norm_num at h1 hdd
  have hd0 : HasDerivAt A (D 0) 0 := hd.self_of_nhds
  let B := fun x => Real.exp (A x/2) * (D x/2)
  have hB : B 0 = 1 := by norm_num [B,h0,h1]
  refine jet_limit (F := fun x => Real.exp (A x/2)) (D := B)
    (by simp [h0]) hB ?_ ?_
  · filter_upwards [hd] with x hx
    exact (hx.div_const 2).exp
  · have hd2 := (hd0.div_const 2).exp.mul (hdd.div_const 2)
    convert hd2 using 1
    norm_num [h0,h1]

end Riesz.Witness
