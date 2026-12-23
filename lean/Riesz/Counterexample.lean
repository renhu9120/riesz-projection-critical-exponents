import Riesz.Witness
import Riesz.Operator
import Riesz.Endpoints
import Riesz.Asymptotic

/-! # Finite-input obstructions to the critical exponent and the endpoint -/
noncomputable section
namespace Riesz

open MeasureTheory UnitAddTorus Filter Topology Set
open scoped ENNReal
attribute [local instance] fourierCircleMeasure fourierCircleProb

variable {d : ℕ} {q p : ℝ}

section Uniqueness

private lemma pair_test_integrable {f : Torus d → ℂ} (hf : Integrable f (Haar d))
    (u : C(Torus d, ℂ)) : Integrable (fun x ↦ u x * f x) (Haar d) :=
  hf.bdd_mul u.continuous.aestronglyMeasurable (Eventually.of_forall u.norm_coe_le_norm)

private def testFunctional {f : Torus d → ℂ} (hf : Integrable f (Haar d)) :
    C(Torus d, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x, u x * f x ∂Haar d
      map_add' := by
        intro u v
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add (pair_test_integrable hf u) (pair_test_integrable hf v)
      map_smul' := by
        intro a u
        simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul,
          mul_assoc, integral_const_mul] }
    (∫ x, ‖f x‖ ∂Haar d) (by
      intro u
      change ‖∫ x, u x * f x ∂Haar d‖ ≤ _
      rw [mul_comm, ← integral_const_mul]
      apply norm_integral_le_of_norm_le (hf.norm.const_mul _)
      exact Eventually.of_forall fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (u.norm_coe_le_norm x) (norm_nonneg _))

private lemma pair_test_zero {f : Torus d → ℂ} (hf : Integrable f (Haar d))
    (he : ∀ k, mFourierCoeff f k = 0) (u : C(Torus d, ℂ)) :
    (∫ x, u x * f x ∂Haar d) = 0 := by
  have hsub : Submodule.span ℂ (range (mFourier (d := Fin d))) ≤
      LinearMap.ker (testFunctional hf).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    change (∫ x, mFourier n x * f x ∂Haar d) = 0
    simpa only [mFourierCoeff, neg_neg, smul_eq_mul] using he (-n)
  have hker := (testFunctional hf).isClosed_ker
  have hcl : u ∈ closure (↑(Submodule.span ℂ (range (mFourier (d := Fin d)))) :
      Set C(Torus d,ℂ)) := by
    change u ∈ (Submodule.span ℂ (range (mFourier (d := Fin d)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  exact closure_minimal hsub hker hcl

/-- L¹ Fourier uniqueness on the finite torus. Uniform density handles
continuous test functions, followed by bounded approximation of closed sets. -/
theorem coeff_unique_integrable {f g : Torus d → ℂ}
    (hf : Integrable f (Haar d)) (hg : Integrable g (Haar d))
    (he : ∀ k, mFourierCoeff f k = mFourierCoeff g k) : f =ᵐ[Haar d] g := by
  let F := f - g
  have hF : Integrable F (Haar d) := hf.sub hg
  have h0 (k : Freq d) : mFourierCoeff F k = 0 := by
    have h := he k
    simp only [mFourierCoeff, smul_eq_mul] at h
    simp only [mFourierCoeff, smul_eq_mul, F, Pi.sub_apply, mul_sub]
    rw [integral_sub (pair_test_integrable hf _) (pair_test_integrable hg _),h,sub_self]
  rw [← sub_ae_eq_zero]
  apply ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hF
  intro S hS
  rcases S.eq_empty_or_nonempty with h | hs
  · simp [h]
  let r (n : ℕ) (x : Torus d) := (1 + n * Metric.infDist x S)⁻¹
  have hr (n : ℕ) : Continuous (r n) :=
    (continuous_const.add (continuous_const.mul (Metric.continuous_infDist_pt S))).inv₀
      (fun x ↦ by
        have h := Metric.infDist_nonneg (x := x) (s := S)
        exact ne_of_gt (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg n) h)))
  let phi (n : ℕ) : C(Torus d,ℂ) := ⟨fun x ↦ (r n x : ℂ), Complex.continuous_ofReal.comp (hr n)⟩
  have hb (n : ℕ) (x : Torus d) : ‖phi n x * F x‖ ≤ ‖F x‖ := by
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    change ‖(r n x : ℂ)‖ ≤ 1
    have hh := Metric.infDist_nonneg (x := x) (s := S)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ r n x by unfold r; positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have ht (x : Torus d) : Tendsto (fun n ↦ phi n x * F x) atTop (𝓝 (S.indicator F x)) := by
    by_cases hx : x ∈ S
    · simp [phi,r,Metric.infDist_zero_of_mem hx, hx]
    · have hpos : 0 < Metric.infDist x S := (hS.notMem_iff_infDist_pos hs).mp hx
      have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hpos
      have hi : Tendsto (fun n ↦ r n x) atTop (𝓝 0) :=
        (tendsto_atTop_add_const_left _ _ hnat).inv_tendsto_atTop
      simpa [hx,phi] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hi).mul_const (F x)
  have lim := tendsto_integral_of_dominated_convergence (μ := Haar d)
    (F := fun n x ↦ phi n x * F x) (f := S.indicator F) (fun x ↦ ‖F x‖)
    (fun n ↦ (pair_test_integrable hF (phi n)).1) hF.norm
    (fun n ↦ Eventually.of_forall (hb n)) (Eventually.of_forall ht)
  rw [← integral_indicator hS.measurableSet]
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n ↦ (pair_test_zero hF h0 (phi n)).symm))

end Uniqueness


namespace Witness

private lemma wMem {f : Torus d → ℂ} (hc : Continuous f) (q : ℝ) (hq : 0 < q) :
    MemLp f (ENNReal.ofReal q) (Haar d) := by
  apply opp_memLp_of_moment hq hc.measurable
  simpa using (hc.norm.rpow_const (p := q) (fun _ ↦ Or.inr hq.le)).continuousOn.integrableOn_compact
    (μ := Haar d) (isCompact_univ : IsCompact (Set.univ : Set (Torus d)))

variable (hd : 2 ≤ d)
include hd

private lemma m4 : (∫ x, (Y hd x^2)^2 ∂Haar d) = 6 := by
  simpa only [← pow_mul,show 2*2 = (4:ℕ) by norm_num] using Y_four_integral hd

theorem input_expansion (k l : ℝ) (hq : 0 < q) :
    Tendsto (fun x : ℝ ↦ ((eLpNorm (input hd (Real.sqrt x) x k l)
      (ENNReal.ofReal q) (Haar d)).toReal - 1 - x)/x^2)
      (𝓝[>] 0) (𝓝 (k^2 + (q-2)/4*(2*k+1)^2 - 1/2)) := by
  have h := mean_expansion (S := fun z ↦ Y hd z^2)
    ((Y_cont hd).pow 2) (Y_sq_integral hd) (m4 hd) k l q hq
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxn : 0 ≤ x := le_of_lt hx
  have he (z : Torus d) : Dsq k l x (Y hd z^2)^(q/2) =
      ‖input hd (Real.sqrt x) x k l z‖^q := by
    have h1 : Dsq k l x (Y hd z^2) = ‖input hd (Real.sqrt x) x k l z‖^2 := by
      rw [input_norm_sq, Real.sq_sqrt hxn]; rfl
    rw [h1, ← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num
    ring_nf
  simp_rw [he]
  rw [opp_moment_eq hq (wMem (input_cont hd _ _ _ _) q hq), one_div,
    Real.rpow_rpow_inv ENNReal.toReal_nonneg hq.ne']

theorem output_expansion (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ ((eLpNorm (output hd (Real.sqrt x))
      (ENNReal.ofReal p) (Haar d)).toReal - 1 - x)/x^2)
      (𝓝[>] 0) (𝓝 ((p-4)/4)) := by
  have he (x : ℝ) : input hd (Real.sqrt x) x 0 0 = output hd (Real.sqrt x) := by
    funext z
    simp [input,output]
  have h := input_expansion hd 0 0 hp
  rw [show (0:ℝ)^2 + (p-2)/4*(2*0+1)^2 - 1/2 = (p-4)/4 by ring] at h
  simp_rw [he] at h
  exact h

theorem output_geometric_expansion :
    Tendsto (fun x : ℝ ↦ (geometricMean (Haar d) (output hd (Real.sqrt x)) - 1 - x)/x^2)
      (𝓝[>] 0) (𝓝 (-1)) := by
  have h := mean_zero_expansion (S := fun z ↦ Y hd z^2)
    ((Y_cont hd).pow 2) (Y_sq_integral hd) (m4 hd)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxn : 0 ≤ x := le_of_lt hx
  have hne (z : Torus d) : output hd (Real.sqrt x) z ≠ 0 := by
    have hsq := output_norm_sq hd (Real.sqrt x) z
    intro he
    rw [he,norm_zero,Real.sq_sqrt hxn] at hsq
    nlinarith only [hsq,mul_nonneg hxn (sq_nonneg (Y hd z))]
  have hi : Integrable (fun z ↦ Real.log ‖output hd (Real.sqrt x) z‖) (Haar d) := by
    have hc := (output_cont hd (Real.sqrt x)).norm.log (fun z ↦ norm_ne_zero_iff.mpr (hne z))
    simpa using hc.continuousOn.integrableOn_compact
      (μ := Haar d) (isCompact_univ : IsCompact (Set.univ : Set (Torus d)))
  have he (z : Torus d) : Real.log (Dsq 0 0 x (Y hd z^2)) =
      2 * Real.log ‖output hd (Real.sqrt x) z‖ := by
    have h1 : Dsq 0 0 x (Y hd z^2) = ‖output hd (Real.sqrt x) z‖^2 := by
      rw [output_norm_sq,Real.sq_sqrt hxn]
      simp [Dsq]
    rw [h1, Real.log_pow]
    norm_num
  simp_rw [he]
  have hmean : geometricMean (Haar d) (output hd (Real.sqrt x)) =
      Real.exp (∫ z, Real.log ‖output hd (Real.sqrt x) z‖ ∂Haar d) :=
    if_pos ⟨Eventually.of_forall hne, hi⟩
  rw [hmean, integral_const_mul, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end Witness


namespace Witness

/-- Any strict gap of quadratic coefficients eventually gives strict
separation of the original means. -/
theorem strict_of_expansions {F G : ℝ → ℝ} {A B : ℝ}
    (hF : Tendsto (fun x ↦ (F x - 1 - x)/x^2) (𝓝[>] 0) (𝓝 A))
    (hG : Tendsto (fun x ↦ (G x - 1 - x)/x^2) (𝓝[>] 0) (𝓝 B)) (h : A < B) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), F x < G x := by
  filter_upwards [hF.eventually_lt hG h, self_mem_nhdsWithin] with x hx hx0
  have hpos : 0 < x := hx0
  have hd := (div_lt_div_iff_of_pos_right (pow_pos hpos 2)).mp hx
  linarith

def optimalK (q : ℝ) : ℝ := (2-q)/(2*(q-1))

theorem optimized_expansion (hd : 2 ≤ d) (hq : 1 < q) :
    Tendsto (fun x : ℝ ↦ ((eLpNorm (input hd (Real.sqrt x) x (optimalK q) 0)
      (ENNReal.ofReal q) (Haar d)).toReal - 1 - x)/x^2)
      (𝓝[>] 0) (𝓝 (-(dual q)/4)) := by
  have h := input_expansion hd (optimalK q) 0 (by linarith : 0 < q)
  have h1 : q - 1 ≠ 0 := by linarith
  have he : optimalK q ^ 2 + (q-2)/4*(2*optimalK q+1)^2 - 1/2 = -(dual q)/4 := by
    unfold optimalK dual
    field_simp
    ring
  rwa [he] at h

theorem fails_eventually (hd : 2 ≤ d) (hq : 1 < q) (hp : 0 < p)
    (hgt : 4 - dual q < p) :
    ∀ᶠ x in 𝓝[>] (0:ℝ),
      (eLpNorm (input hd (Real.sqrt x) x (optimalK q) 0)
        (ENNReal.ofReal q) (Haar d)).toReal <
      (eLpNorm (output hd (Real.sqrt x)) (ENNReal.ofReal p) (Haar d)).toReal :=
  strict_of_expansions (optimized_expansion hd hq) (output_expansion hd hp) (by linarith)

theorem geometric_fails_eventually (hd : 2 ≤ d) (hq : 1 < q) (hlt : q < 4/3) :
    ∀ᶠ x in 𝓝[>] (0:ℝ),
      (eLpNorm (input hd (Real.sqrt x) x (optimalK q) 0)
        (ENNReal.ofReal q) (Haar d)).toReal <
      geometricMean (Haar d) (output hd (Real.sqrt x)) := by
  have h4 : 4 < dual q := (lt_div_iff₀ (sub_pos.mpr hq)).mpr (by linarith)
  exact strict_of_expansions (optimized_expansion hd hq) (output_geometric_expansion hd)
    (by linarith)

end Witness

open Witness

theorem counterexample_upper (hd : 2 ≤ d) (hq : 1 < q) (hp : 0 < p)
    (hgt : 4 - dual q < p) :
    ∃ f g : Torus d → ℂ, Continuous f ∧ Continuous g ∧ Projected f g ∧
      eLpNorm f (ENNReal.ofReal q) (Haar d) < eLpNorm g (ENNReal.ofReal p) (Haar d) := by
  obtain ⟨x,hx⟩ := (fails_eventually hd hq hp hgt).exists
  refine ⟨_,_,input_cont hd (Real.sqrt x) x (optimalK q) 0, output_cont hd (Real.sqrt x),
    projected hd _ _ _ _, ?_⟩
  exact lt_of_not_ge fun hn ↦ hx.not_ge
    (ENNReal.toReal_mono (wMem (input_cont hd _ _ _ _) q (by linarith)).2.ne hn)

theorem not_contract_upper (hd : 2 ≤ d) (hq : 1 < q) (hp : 0 < p)
    (hgt : 4 - dual q < p) : ¬ Contract d q p := by
  intro h
  obtain ⟨f,g,hf,hg,hpfg,hbad⟩ := counterexample_upper hd hq hp hgt
  have he := projection_eq_of_projected hpfg hq (wMem hg q (by linarith))
  have hc := h.apply hq (wMem hf q (by linarith))
  rw [eLpNorm_congr_ae he] at hc
  exact hbad.not_ge hc

/-- A pair of continuous witnesses, also for input exponent one. -/
theorem geometric_counterexample (hd : 2 ≤ d) (hq : 1 ≤ q) (hlt : q < 4/3) :
    ∃ f g : Torus d → ℂ, Continuous f ∧ Continuous g ∧ Projected f g ∧
      (eLpNorm f (ENNReal.ofReal q) (Haar d)).toReal < geometricMean (Haar d) g := by
  obtain ⟨s,hqs,hsl⟩ := exists_between hlt
  obtain ⟨x,hx⟩ := (geometric_fails_eventually hd (hq.trans_lt hqs) hsl).exists
  refine ⟨_,_,input_cont hd (Real.sqrt x) x (optimalK s) 0, output_cont hd (Real.sqrt x),
    projected hd _ _ _ _, ?_⟩
  have hm := wMem (input_cont hd (Real.sqrt x) x (optimalK s) 0) s (by linarith)
  exact lt_of_le_of_lt (ENNReal.toReal_mono hm.2.ne
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqs.le) hm.1)) hx

theorem not_geometric_lower (hd : 2 ≤ d) (hq : 1 ≤ q) (hlt : q < 4/3) :
    ¬ GeometricContract d q := by
  intro h
  obtain ⟨f,g,hf,hg,hP,hbad⟩ := geometric_counterexample hd hq hlt
  obtain ⟨g',hg',hP',hc⟩ := h f (wMem hf q (by linarith))
  have he : g =ᵐ[Haar d] g' := coeff_unique_integrable
    ((wMem hg q (by linarith)).integrable (ENNReal.one_le_ofReal.mpr hq))
    (hg'.integrable (ENNReal.one_le_ofReal.mpr hq))
    (fun n ↦ (hP n).trans (hP' n).symm)
  have he' : geometricMean (Haar d) g = geometricMean (Haar d) g' := by
    have hel : (fun x ↦ Real.log ‖g x‖) =ᵐ[Haar d] fun x ↦ Real.log ‖g' x‖ := by
      filter_upwards [he] with z hz
      rw [hz]
    have hne : (∀ᵐ x ∂Haar d, g x ≠ 0) ↔ (∀ᵐ x ∂Haar d, g' x ≠ 0) := by
      constructor
      · intro hn
        filter_upwards [he,hn] with z hz hnz
        exact hz ▸ hnz
      · intro hn
        filter_upwards [he,hn] with z hz hnz
        exact hz.symm ▸ hnz
    unfold geometricMean
    have eqq := and_congr hne (integrable_congr hel)
    split_ifs with h1 h2 h2
    · exact congrArg Real.exp (integral_congr_ae hel)
    · exact False.elim (h2 (eqq.mp h1))
    · exact False.elim (h1 (eqq.mpr h2))
    · rfl
  exact hbad.not_ge (he'.trans_le hc)

/-- The same witness defeats every positive output exponent, including p > q. -/
theorem not_contract_lower (hd : 2 ≤ d) (hq : 1 ≤ q) (hlt : q < 4/3)
    (hp : 0 < p) : ¬ Contract d q p := by
  intro h
  obtain ⟨f,g,hf,hg,hP,hbad⟩ := geometric_counterexample hd hq hlt
  obtain ⟨g',hg',hP',hc⟩ := h f (wMem hf q (by linarith))
  have he : g =ᵐ[Haar d] g' := coeff_unique_integrable
    ((wMem hg q (by linarith)).integrable (ENNReal.one_le_ofReal.mpr hq))
    (hg'.integrable (ENNReal.one_le_ofReal.mpr hq))
    (fun n ↦ (hP n).trans (hP' n).symm)
  rw [← eLpNorm_congr_ae he] at hc
  exact hbad.not_ge ((geometricMean_le_eLpNorm hp (wMem hg p hp)).trans
    (ENNReal.toReal_mono (wMem hf q (by linarith)).2.ne hc))

end Riesz
