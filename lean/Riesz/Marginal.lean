import Riesz.Uniform
import Riesz.TailPoint
import Riesz.Radial

/-! # From the envelope to one-coordinate contraction and strong tails -/

noncomputable section
namespace Riesz
open Set MeasureTheory Envelope

private lemma marginal_b_pos {q : ℝ} (hq : 1 < q) : 0 < b q := by
  unfold b
  have h := (div_lt_one (by linarith : 0 < q)).mpr hq
  linarith

section Measure
variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] [T2Space Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f u : Ω → ℂ} {q : ℝ}

private lemma marg_int {v : Ω → ℝ} (hv : Continuous v) : Integrable v μ := by
  simpa using (hv.continuousOn.integrableOn_compact (μ := μ)
    (isCompact_univ : IsCompact (Set.univ : Set Ω)))

omit [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [T2Space Ω] in
private lemma marginal_cont_H (hq : 1 < q) (hne : q ≠ 2)
    (hf : Continuous f) (hu : Continuous u) :
    Continuous (fun z ↦ H q (u z * star (f z - u z))) :=
  (H_smooth hq hne).continuous.comp (hu.mul (hf.sub hu).star)

omit [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [T2Space Ω] in
private lemma marginal_cont_L (hq : 1 < q) (hne : q ≠ 2)
    (hf : Continuous f) (hu : Continuous u) :
    Continuous (fun z ↦ L q (u z) (star (f z - u z))) := by
  change Continuous ((fun p : ℂ × ℂ ↦ L q p.1 p.2) ∘ (fun z ↦ (u z, star (f z - u z))))
  exact (L_continuous hq hne).comp (hu.prodMk (hf.sub hu).star)

/-- Decomposition of a normalized one-coordinate deficit into the
integrated pointwise loss and the integral of the envelope. -/
theorem marginal_identity (hq : 1 < q) (hne : q ≠ 2)
    (hf : Continuous f) (hu : Continuous u)
    (hn : (∫ z, ‖f z‖^q ∂μ) = 1) :
    (∫ z, L q (u z) (star (f z - u z)) ∂μ) +
      (∫ z, H q (u z * star (f z - u z)) ∂μ) =
      1 - ∫ z, ‖u z‖^(b q) ∂μ := by
  let ell := alpha q / beta q
  have hi : Integrable (fun z ↦ ‖f z‖^q) μ :=
    marg_int (hf.norm.rpow_const fun _ ↦ Or.inr (by linarith))
  have hj : Integrable (fun z ↦ ‖u z‖^(b q)) μ :=
    marg_int (hu.norm.rpow_const fun _ ↦ Or.inr (marginal_b_pos hq).le)
  have he (z : Ω) : L q (u z) (star (f z - u z)) + H q (u z * star (f z - u z))
      = ell * ‖f z‖^q + (1-ell) - ‖u z‖^(b q) := by
    unfold L ell b
    rw [sub_add_cancel, star_star, add_comm (u z), sub_add_cancel]
    ring
  rw [← integral_add (marg_int (marginal_cont_L hq hne hf hu))
    (marg_int (marginal_cont_H hq hne hf hu))]
  simp_rw [he]
  have hsum : Integrable (fun z ↦ ell * ‖f z‖^q + (1-ell)) μ :=
    (hi.const_mul ell).add (integrable_const _)
  rw [integral_sub hsum hj,
    integral_add (hi.const_mul ell) (integrable_const _),
    integral_const_mul, hn, integral_const]
  simp

omit [T2Space Ω] in
private lemma marginal_H_nonneg (hq : 1 < q) (hne : q ≠ 2)
    (hf : Continuous f) (hu : Continuous u)
    (ha : HasAnalyticOrbits μ (fun z ↦ u z * star (f z - u z))) :
    0 ≤ ∫ z, H q (u z * star (f z - u z)) ∂μ := by
  have hs : ContDiff ℝ 2 (H q) := contDiff_infty.mp (H_smooth hq hne) 2
  have h := ha.submean (hu.mul (hf.sub hu).star) hs (H_laplacian_nonneg hq hne)
  rw [H_zero hq hne] at h
  exact h

theorem marginal_deficit (hq : 1 < q) (hne : q ≠ 2)
    (hf : Continuous f) (hu : Continuous u)
    (ha : HasAnalyticOrbits μ (fun z ↦ u z * star (f z - u z)))
    (hn : (∫ z, ‖f z‖^q ∂μ) = 1) :
    0 ≤ 1 - ∫ z, ‖u z‖^(b q) ∂μ := by
  rw [← marginal_identity hq hne hf hu hn]
  exact add_nonneg (integral_nonneg fun z ↦ L_nonneg hq hne _ _)
    (marginal_H_nonneg hq hne hf hu ha)


/-- The integrated pointwise loss plus the radial budget is bounded by the
deficit. This version keeps the interval constant c explicit. -/
theorem marginal_budget (hq : 1 < q) (hq2 : q < 2)
    (hf : Continuous f) (hu : Continuous u)
    (ha : HasAnalyticOrbits μ (fun z ↦ u z * star (f z - u z)))
    (hn : (∫ z, ‖f z‖^q ∂μ) = 1) {c : ℝ} (hc : 0 < c)
    (hlap : ∀ z : ℂ, c * ‖z‖^2 * (1+‖z‖^2)^((q/2-4)/2) ≤ planeLap (H q) z) :
    (∫ z, L q (u z) (star (f z - u z)) ∂μ) +
      (∫ z, Radial.B (q/2) (u z * star (f z - u z)) ∂μ) ≤
        (1 + 16/c) * (1 - ∫ z, ‖u z‖^(b q) ∂μ) := by
  have hs : ContDiff ℝ 2 (H q) := contDiff_infty.mp (H_smooth hq hq2.ne) 2
  have hw : Continuous (fun z ↦ u z * star (f z - u z)) := hu.mul (hf.sub hu).star
  have hB := Radial.B_submean ha hw hs (H_zero hq hq2.ne) hc.le
    (show 0 ≤ q/2 by linarith) (by linarith) hlap
  have hL : 0 ≤ ∫ z, L q (u z) (star (f z - u z)) ∂μ :=
    integral_nonneg fun z ↦ L_nonneg hq hq2.ne _ _
  have hH := marginal_H_nonneg hq hq2.ne hf hu ha
  rw [← marginal_identity hq hq2.ne hf hu hn, add_mul, one_mul]
  apply add_le_add
  · exact le_add_of_nonneg_right hH
  · rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith only [hB, hL]

theorem marginal_tail_bounds {l r : ℝ} (hl : 1 < l) (hr : r < 2)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ Icc l r, ∀ f u : Ω → ℂ,
      Continuous f → Continuous u →
      HasAnalyticOrbits μ (fun z ↦ u z * star (f z - u z)) →
      (∫ z, ‖f z‖^q ∂μ) = 1 → StrongTail μ q τ C f u := by
  obtain ⟨c,hc,hL⟩ := H_uniform hl hr
  obtain ⟨C,hC,hP⟩ := tailPoint hl hr hτ
  refine ⟨C*(1+16/c), by positivity, ?_⟩
  intro q hq f u hf hu ha hn
  have hq1 := hl.trans_le hq.1
  have hq2 := lt_of_le_of_lt hq.2 hr
  have hq0 : 0 < q := by linarith
  let S := {z | τ < |‖f z‖ - 1| + ‖f z - u z‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (((hf.norm.sub continuous_const).abs.add (hf.sub hu).norm).measurable)
  let V z := star (f z - u z)
  let Z z := L q (u z) (V z) + Radial.B (q/2) (u z * V z)
  have hLi : Integrable (fun z ↦ L q (u z) (V z)) μ :=
    marg_int (marginal_cont_L hq1 hq2.ne hf hu)
  have hBi : Integrable (fun z ↦ Radial.B (q/2) (u z * V z)) μ :=
    marg_int ((Radial.B_contDiff _).continuous.comp (hu.mul (hf.sub hu).star))
  have hZi : Integrable Z μ := hLi.add hBi
  have hZi' : Integrable (fun z ↦ C * Z z) μ := hZi.const_mul C
  have hfi : Integrable (fun z ↦ 1 + ‖f z‖^q + ‖f z - u z‖^q) μ :=
    marg_int ((continuous_const.add (hf.norm.rpow_const fun _ ↦ Or.inr hq0.le)).add
      ((hf.sub hu).norm.rpow_const fun _ ↦ Or.inr hq0.le))
  unfold StrongTail
  refine le_trans (b := ∫ z in S, C * Z z ∂μ) ?_ ?_
  · apply setIntegral_mono_on hfi.integrableOn hZi'.integrableOn hS
    intro z hz
    have he : u z + star (V z) = f z := by
      unfold V
      rw [star_star, add_comm, sub_add_cancel]
    have hV : ‖V z‖ = ‖f z - u z‖ := norm_star _
    have hz' : τ < |‖u z + star (V z)‖ - 1| + ‖V z‖ := by
      rw [he, hV]; exact hz
    have h := hP q hq (u z) (V z) hz'
    rw [he, hV] at h
    exact h
  · have hZ : ∀ z, 0 ≤ C * Z z := fun z ↦ mul_nonneg hC.le
      (add_nonneg (L_nonneg hq1 hq2.ne _ _) (Radial.B_nonneg _ _))
    apply (setIntegral_le_integral hZi' (ae_of_all _ hZ)).trans
    unfold Z
    rw [integral_const_mul, integral_add hLi hBi, mul_assoc C]
    exact mul_le_mul_of_nonneg_left
      (marginal_budget hq1 hq2 hf hu ha hn hc (fun z ↦ (hL q hq z).1)) hC.le

end Measure

section Torus
open UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ} {q : ℝ}

theorem coord_analytic_orbits (c : Coeff d) (j : Fin d) :
    HasAnalyticOrbits (Haar d)
      (fun z ↦ trig (coord j c) z * star (trig c z - trig (coord j c) z)) := by
  have he (z : Torus d) : trig c z - trig (coord j c) z = trig (negCoord j c) z :=
    sub_eq_of_eq_add' (trig_split j c z).symm
  simp_rw [he, mul_comm (trig (coord j c) _)]
  exact trig_orbit j c

theorem coord_deficit (hq : 1 < q) (hq2 : q < 2) (c : Coeff d)
    (hn : (∫ z, ‖trig c z‖^q ∂Haar d) = 1) (j : Fin d) :
    0 ≤ 1 - ∫ z, ‖trig (coord j c) z‖^(b q) ∂Haar d :=
  marginal_deficit hq hq2.ne (trig_cont c) (trig_cont _) (coord_analytic_orbits c j) hn

/-- Removing normalization works below exponent one as well. -/
theorem coord_contraction_ne (hq : 1 < q) (hq2 : q ≠ 2) (c : Coeff d) (j : Fin d) :
    eLpNorm (trig (coord j c)) (ENNReal.ofReal (b q)) (Haar d) ≤
      eLpNorm (trig c) (ENNReal.ofReal q) (Haar d) := by
  have hq0 : 0 < q := by linarith
  have hp := marginal_b_pos hq
  by_cases hc : c = 0
  · subst c
    have hz : trig (0 : Coeff d) = 0 := by ext; simp [trig]
    have hz' : coord j (0 : Coeff d) = 0 := by
      ext k; simp [coord,Finsupp.filter_apply]
    simp [hz',hz]
  let N := (eLpNorm (trig c) (ENNReal.ofReal q) (Haar d)).toReal
  have hN : 0 < N := uniform_trig_positive hc hq0
  have ha := inv_pos.mpr hN
  have he : (ENNReal.ofReal ‖N⁻¹‖).toReal = N⁻¹ := by
    rw [ENNReal.toReal_ofReal (norm_nonneg _),Real.norm_eq_abs,abs_of_pos ha]
  have hh := uniform_trig_smul c _ ha
  have hq1 : (∫ z, ‖trig (N⁻¹ • c) z‖^q ∂Haar d) = 1 := by
    rw [uniform_trig_norm _ hq0,hh,eLpNorm_const_smul,ENNReal.toReal_mul,← ofReal_norm_eq_enorm,
      he]
    change (N⁻¹ * N)^q = 1
    rw [inv_mul_cancel₀ hN.ne', Real.one_rpow]
  have h := sub_nonneg.mp (marginal_deficit hq hq2 (trig_cont _) (trig_cont _)
    (coord_analytic_orbits _ j) hq1)
  have heq : coord j (N⁻¹ • c) = N⁻¹ • coord j c := Finsupp.filter_smul
  rw [uniform_trig_norm _ hp, heq,uniform_trig_smul _ _ ha,eLpNorm_const_smul,
    ENNReal.toReal_mul,← ofReal_norm_eq_enorm,he] at h
  have hu := opp_memLp_of_moment (μ := Haar d) hp (trig_cont (coord j c)).measurable
    (marg_int ((trig_cont (coord j c)).norm.rpow_const fun _ ↦ Or.inr hp.le))
  have hf := opp_memLp_of_moment (μ := Haar d) hq0 (trig_cont c).measurable
    (marg_int ((trig_cont c).norm.rpow_const fun _ ↦ Or.inr hq0.le))
  apply (ENNReal.toReal_le_toReal hu.2.ne hf.2.ne).mp
  have h1 : N⁻¹ * (eLpNorm (trig (coord j c)) (ENNReal.ofReal (b q)) (Haar d)).toReal ≤ 1 := by
    apply (Real.rpow_le_rpow_iff (by positivity) zero_le_one hp).mp
    rw [Real.one_rpow]
    exact h
  exact (inv_mul_le_iff₀ hN).mp h1 |>.trans_eq (mul_one N)


theorem coord_strong {l r : ℝ} (hl : 1 < l) (hr : r < 2) (τ : ℝ) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ Icc l r, ∀ c : Coeff d,
      (∫ z, ‖trig c z‖^q ∂Haar d) = 1 →
      ∀ j, StrongTail (Haar d) q τ C (trig c) (trig (coord j c)) := by
  obtain ⟨C,hC,h⟩ := marginal_tail_bounds (μ := Haar d) hl hr τ hτ
  exact ⟨C,hC,fun q hq c hn j ↦ h q hq _ _ (trig_cont c) (trig_cont _)
    (coord_analytic_orbits c j) hn⟩

theorem coord_contraction (hq : 1 < q) (hq2 : q < 2) (c : Coeff d) (j : Fin d) :
    eLpNorm (trig (coord j c)) (ENNReal.ofReal (b q)) (Haar d) ≤
      eLpNorm (trig c) (ENNReal.ofReal q) (Haar d) :=
  coord_contraction_ne hq hq2.ne c j

end Torus
end Riesz
