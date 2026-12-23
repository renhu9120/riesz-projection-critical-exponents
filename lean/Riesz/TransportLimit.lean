import Riesz.Extension
import Riesz.Uniform

/-!
# Power transport from polynomial estimates

Only the truncated input is approximated in L⁴. The other input and its
image are defined by subtraction so the same two limit functions give
the estimates for all three exponents.
-/

noncomputable section
namespace Riesz
open MeasureTheory UnitAddTorus Filter Topology
open scoped ENNReal
attribute [local instance] fourierCircleMeasure fourierCircleProb

variable {d : ℕ} {K q : ℝ} {T : Coeff d →ₗ[ℂ] Coeff d}
local instance : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
abbrev Lfour (d : ℕ) := Lp ℂ 4 (Haar d)

private theorem transport_four_trig (c : Coeff d) :
    (∫ z, ‖trig c z‖^4 ∂Haar d) = ‖synth 4 c‖ ^ 4 := by
  have h := uniform_trig_norm c (by norm_num : (0:ℝ) < 4)
  rw [trig_lp_norm]
  norm_num at h
  exact h

private theorem transport_four_le (hK : 0 ≤ K)
    (h4 : ∀ c, (∫ z, ‖trig (T c) z‖^4 ∂Haar d) ≤ K * (∫ z, ‖trig c z‖^4 ∂Haar d))
    (c : Coeff d) :
    ‖synth 4 (T c)‖ ≤ (K+1) * ‖synth 4 c‖ := by
  have h := h4 c
  rw [transport_four_trig,transport_four_trig] at h
  apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
  rw [mul_pow]
  have hK' : K ≤ (K+1)^4 :=
    le_trans (le_add_of_nonneg_right zero_le_one) (le_self_pow₀ (by linarith) (by norm_num))
  exact h.trans (mul_le_mul_of_nonneg_right hK' (by positivity))

theorem transport_four_limit (hK : 0 ≤ K)
    (h4 : ∀ c, (∫ z, ‖trig (T c) z‖^4 ∂Haar d) ≤ K * (∫ z, ‖trig c z‖^4 ∂Haar d))
    {c : ℕ → Coeff d} {x : Lfour d} (hx : Tendsto (fun n => synth 4 (c n)) atTop (𝓝 x)) :
    ∃ y : Lfour d, Tendsto (fun n => synth 4 (T (c n))) atTop (𝓝 y) := by
  obtain ⟨b,_,hl,ht⟩ := cauchySeq_iff_le_tendsto_0.mp hx.cauchySeq
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_le_tendsto_0 (fun n => (K+1) * b n) ?_ (by simpa using ht.const_mul (K+1))
  intro n m N hn hm
  apply le_trans _ (mul_le_mul_of_nonneg_left (hl n m N hn hm) (by positivity))
  simp only [dist_eq_norm, ← map_sub]
  exact transport_four_le hK h4 _

private theorem transport_mem (x : Lfour d) (hu : q ≤ 4) :
    MemLp (⇑x) (ENNReal.ofReal q) (Haar d) := by
  have h : ENNReal.ofReal q ≤ 4 := by
    simpa using ENNReal.ofReal_le_ofReal hu
  exact (Lp.memLp x).mono_exponent h

private theorem transport_lower_norm {c : ℕ → Coeff d} {x : Lfour d}
    (hx : Tendsto (fun n => synth 4 (c n)) atTop (𝓝 x))
    (hq : 1 ≤ q) (hu : q ≤ 4) :
    Tendsto (fun n => (eLpNorm (trig (c n)) (ENNReal.ofReal q) (Haar d)).toReal) atTop
      (𝓝 (eLpNorm (⇑x) (ENNReal.ofReal q) (Haar d)).toReal) := by
  let Q := ENNReal.ofReal q
  haveI : Fact (1 ≤ Q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  have hQ : Q ≤ 4 := by simpa [Q] using ENNReal.ofReal_le_ofReal hu
  have hm : MemLp (⇑x) Q (Haar d) := transport_mem x hu
  let y := hm.toLp (⇑x)
  have hy : Tendsto (fun n => synth Q (c n)) atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _ => dist_nonneg) ?_
    intro n
    dsimp only
    rw [dist_eq_norm,dist_eq_norm,Lp.norm_def,Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    rw [eLpNorm_congr_ae (Lp.coeFn_sub _ _),eLpNorm_congr_ae (Lp.coeFn_sub (synth 4 _) _),
      eLpNorm_congr_ae ((synth_ae Q (c n)).sub hm.coeFn_toLp),
      eLpNorm_congr_ae ((synth_ae 4 (c n)).sub (Filter.EventuallyEq.refl (ae (Haar d)) (⇑x)))]
    have hme := ((Lp.memLp (synth 4 (c n))).1.congr (synth_ae 4 (c n))).sub (Lp.memLp x).1
    exact eLpNorm_le_eLpNorm_of_exponent_le hQ hme
  have hyn := hy.norm
  have hy0 : ‖y‖ = (eLpNorm (⇑x) Q (Haar d)).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae hm.coeFn_toLp]
  simp only [hy0,trig_lp_norm] at hyn
  exact hyn

private theorem transport_moment_limit {c : ℕ → Coeff d} {x : Lfour d}
    (hx : Tendsto (fun n => synth 4 (c n)) atTop (𝓝 x))
    (hq : 1 ≤ q) (hu : q ≤ 4) :
    Tendsto (fun n => ∫ z, ‖trig (c n) z‖^q ∂Haar d) atTop
      (𝓝 (∫ z, ‖x z‖^q ∂Haar d)) := by
  have hq0 : 0 < q := by linarith
  simp_rw [uniform_trig_norm _ hq0,opp_moment_eq hq0 (transport_mem x hu)]
  exact (transport_lower_norm hx hq hu).rpow_const (Or.inr hq0.le)

theorem transport_moment_bound {c : ℕ → Coeff d} {x y : Lfour d}
    (hx : Tendsto (fun n => synth 4 (c n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => synth 4 (T (c n))) atTop (𝓝 y))
    (hq : 1 ≤ q) (hu : q ≤ 4)
    (hb : ∀ c, (∫ z, ‖trig (T c) z‖^q ∂Haar d) ≤ K * (∫ z, ‖trig c z‖^q ∂Haar d)) :
    (∫ z, ‖y z‖^q ∂Haar d) ≤ K * (∫ z, ‖x z‖^q ∂Haar d) :=
  le_of_tendsto_of_tendsto' (transport_moment_limit (c := fun n => T (c n)) hy hq hu)
    ((transport_moment_limit hx hq hu).const_mul K) (fun n => hb (c n))


private theorem transport_indicator {x : Lfour d} {f : Torus d → ℂ}
    {S : Set (Torus d)} (hS : MeasurableSet S)
    (he : ⇑x =ᵐ[Haar d] S.indicator f) (hq : 0 < q) :
    (∫ z, ‖x z‖^q ∂Haar d) = ∫ z in S, ‖f z‖^q ∂Haar d := by
  rw [← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  by_cases h : z ∈ S <;> simp [hz,Set.indicator,h,Real.zero_rpow hq.ne']

/-- The split estimates only use the polynomial bounds. No multiplier on all
measurable functions and no uniqueness of generalized extensions is assumed. -/
theorem powerTransport_trig (T : Coeff d →ₗ[ℂ] Coeff d)
    (hq : 1 ≤ q) (hu : q ≤ 2) (hK : 0 ≤ K)
    (h2 : ∀ c, (∫ z, ‖trig (T c) z‖^2 ∂Haar d) ≤ K * (∫ z, ‖trig c z‖^2 ∂Haar d))
    (h4 : ∀ c, (∫ z, ‖trig (T c) z‖^4 ∂Haar d) ≤ K * (∫ z, ‖trig c z‖^4 ∂Haar d))
    (hqt : ∀ c, (∫ z, ‖trig (T c) z‖^q ∂Haar d) ≤ K * (∫ z, ‖trig c z‖^q ∂Haar d))
    (c : Coeff d) : PowerTransport (Haar d) q K (trig c) (trig (T c)) := by
  intro δ _ _
  let S := {z | ‖trig c z‖ ≤ δ}
  have hS : MeasurableSet S := measurableSet_le (trig_cont c).measurable.norm measurable_const
  have hc : MemLp (trig c) 4 (Haar d) := (Lp.memLp _).ae_eq (synth_ae 4 c)
  let x := (hc.indicator hS).toLp _
  have hx : ⇑x =ᵐ[Haar d] S.indicator (trig c) := (hc.indicator hS).coeFn_toLp
  obtain ⟨a,ha⟩ := synth_dense 4 (by norm_num) x
  obtain ⟨y,hy⟩ := transport_four_limit hK h4 ha
  let w := synth 4 c - x
  let v := synth 4 (T c) - y
  have hw : ⇑w =ᵐ[Haar d] Sᶜ.indicator (trig c) := by
    filter_upwards [Lp.coeFn_sub (synth 4 c) x,synth_ae 4 c,hx] with z hwz hcz hxz
    change (synth 4 c - x : Lfour d) z = _
    rw [hwz,Pi.sub_apply,hcz,hxz]
    by_cases h : z ∈ S <;> simp [Set.indicator,h]
  have hv : ∀ᵐ z ∂Haar d, trig (T c) z = y z + v z := by
    filter_upwards [Lp.coeFn_sub (synth 4 (T c)) y,synth_ae 4 (T c)] with z hvz hcz
    change _ = y z + (synth 4 (T c) - y : Lfour d) z
    rw [hvz,Pi.sub_apply,hcz]
    ring
  have hw' : Tendsto (fun n => synth 4 (c - a n)) atTop (𝓝 w) := by
    simp only [map_sub]
    exact tendsto_const_nhds.sub ha
  have hv' : Tendsto (fun n => synth 4 (T (c - a n))) atTop (𝓝 v) := by
    simp only [map_sub]
    exact tendsto_const_nhds.sub hy
  have h2b := transport_moment_bound ha hy (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num) (T := T) (K := K) (by simpa only [Real.rpow_two] using h2)
  have h4eq (a : ℝ) : a ^ (4:ℝ) = a ^ (4:ℕ) := by exact_mod_cast Real.rpow_natCast a 4
  have h4b := transport_moment_bound ha hy (by norm_num : (1:ℝ) ≤ 4)
    (by norm_num) (T := T) (K := K) (by simpa only [h4eq] using h4)
  have hq4 : q ≤ 4 := by linarith
  have hqb := transport_moment_bound hw' hv' hq hq4 (T := T) hqt
  rw [transport_indicator hS hx (by norm_num : (0:ℝ)<2)] at h2b
  rw [transport_indicator hS hx (by norm_num : (0:ℝ)<4)] at h4b
  rw [transport_indicator hS.compl hw (by linarith : 0<q)] at hqb
  have hs' : Sᶜ = {z | δ < ‖trig c z‖} := by ext; simp [S]
  rw [hs'] at hqb
  refine ⟨⇑y,⇑v,hv,?_,?_,?_,?_,?_,hqb⟩
  · simpa only [Real.rpow_two] using opp_moment_of_memLp (by norm_num : (0:ℝ)<2) (transport_mem y (by norm_num))
  · simpa only [h4eq] using opp_moment_of_memLp (by norm_num : (0:ℝ)<4) (transport_mem y (by norm_num))
  · exact opp_moment_of_memLp (by linarith) (transport_mem v hq4)
  · simpa only [Real.rpow_two] using h2b
  · simpa only [h4eq] using h4b

end Riesz
