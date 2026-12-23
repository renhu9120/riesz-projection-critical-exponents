import Riesz.Extension
import Riesz.DualParameters
import Riesz.Opposite

noncomputable section
namespace Riesz
open MeasureTheory UnitAddTorus
open scoped ENNReal ComplexConjugate
attribute [local instance] fourierCircleMeasure fourierCircleProb

variable {d : ℕ} {u v K : ℝ}

lemma pair_trig (c : Coeff d) {h : Torus d → ℂ} (hh : Integrable h (Haar d)) :
    (∫ x, conj (trig c x) * h x ∂Haar d) =
      ∑ k ∈ c.support, conj (c k) * mFourierCoeff h k := by
  simp only [trig, map_sum, map_mul, Finset.sum_mul, mul_assoc, ← mFourier_neg]
  rw [integral_finset_sum _ (fun k _ => (coeff_integrable hh (-k)).const_mul (conj (c k)))]
  simp only [integral_const_mul, mFourierCoeff, smul_eq_mul]

lemma pair_projected (c : Coeff d) {w h : Torus d → ℂ} (hw : Integrable w (Haar d))
    (hh : Integrable h (Haar d)) (hP : Projected w h) :
    (∫ x, conj (trig (posPart c) x) * w x ∂Haar d) =
      ∫ x, conj (trig c x) * h x ∂Haar d := by
  rw [pair_trig _ hw, pair_trig _ hh]
  simp only [posPart, Finsupp.support_filter, Finset.sum_filter, Finsupp.filter_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [hP k]
  split <;> simp

lemma holder_dual (hv : 1 < v) : v.HolderConjugate (dual v) := by
  refine Real.holderConjugate_iff.mpr ⟨hv,?_⟩
  have : 0 < v := by linarith
  rw [dual, inv_div]
  field_simp
  ring

lemma pair_holder (hv : 1 < v) {f h : Torus d → ℂ}
    (hf : MemLp f (ENNReal.ofReal (dual v)) (Haar d))
    (hh : MemLp h (ENNReal.ofReal v) (Haar d)) :
    ‖∫ x, conj (f x) * h x ∂Haar d‖ ≤
      (eLpNorm f (ENNReal.ofReal (dual v)) (Haar d)).toReal *
      (eLpNorm h (ENNReal.ofReal v) (Haar d)).toReal := by
  have hv0 : 0 < v := by linarith
  have hvd : 0 < dual v := by linarith [dual_gt_one hv]
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul, RCLike.norm_conj]
  have r := integral_mul_le_Lp_mul_Lq_of_nonneg (holder_dual hv).symm
    (Filter.Eventually.of_forall (fun x => norm_nonneg (f x)))
    (Filter.Eventually.of_forall (fun x => norm_nonneg (h x))) hf.norm hh.norm
  rwa [opp_moment_eq hvd hf, opp_moment_eq hv0 hh, one_div, one_div,
    Real.rpow_rpow_inv ENNReal.toReal_nonneg hvd.ne',
    Real.rpow_rpow_inv ENNReal.toReal_nonneg hv0.ne'] at r

def witness (u : ℝ) (z : ℂ) : ℂ := (‖z‖ ^ (dual u - 2) : ℝ) * z

lemma dual_bounds (hu : 1 < u) (hu2 : u ≤ 2) :
    2 ≤ dual u ∧ (dual u - 1) * u = dual u := by
  have : 0 < u - 1 := by linarith
  unfold dual
  constructor
  · rw [le_div_iff₀ this]
    linarith
  · field_simp
    ring

lemma witness_pair (hu : 1 < u) (hu2 : u ≤ 2) (z : ℂ) :
    conj z * witness u z = ↑(‖z‖ ^ dual u) := by
  have ht := (dual_bounds hu hu2).1
  rw [witness, mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Real.rpow_two, ← Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) (by norm_num),
    sub_add_cancel]

lemma witness_power (hu : 1 < u) (hu2 : u ≤ 2) (z : ℂ) :
    ‖witness u z‖ ^ u = ‖z‖ ^ dual u := by
  obtain ⟨ht,he⟩ := dual_bounds hu hu2
  rw [witness, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have h : ‖z‖ ^ (dual u - 2) * ‖z‖ = ‖z‖ ^ (dual u - 1) := by
    rw [show dual u - 1 = dual u - 2 + 1 by ring,
      Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) (by norm_num), Real.rpow_one]
  rw [h, ← Real.rpow_mul (norm_nonneg _), he]

lemma trig_mem (c : Coeff d) (p : ℝ) : MemLp (trig c) (ENNReal.ofReal p) (Haar d) :=
  (trig_cont c).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma dual_cancel {A B W : ℝ} (hu : 1 < u) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hW : 0 ≤ W) (he : W ^ u = A ^ dual u) (h : A ^ dual u ≤ B * W) : A ≤ B := by
  have hu0 : 0 < u := by linarith
  have hd0 : 0 < dual u := by linarith [dual_gt_one hu]
  rcases hA.eq_or_lt with h0|h0
  · exact h0 ▸ hB
  have ht := Real.rpow_pos_of_pos h0 (dual u)
  have hw : W = (A ^ dual u) ^ u⁻¹ := by
    rw [← he, Real.rpow_rpow_inv hW hu0.ne']
  rw [hw] at h
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos ht u⁻¹)
  convert h using 1
  conv_lhs => lhs; rw [← Real.rpow_rpow_inv hA hd0.ne']
  rw [← Real.rpow_add ht, (holder_dual hu).symm.inv_add_inv_eq_one, Real.rpow_one]

/-- Dualization needs only one polynomial in the pairing. The other function
is a genuine Lᵘ norming vector, even when its frequencies have no finite support. -/
theorem poly_dual (hu : 1 < u) (hu2 : u ≤ 2) (hv : 1 < v) (hvu : v ≤ u)
    (hK : 0 ≤ K) (hs : SameBound d u) (hb : PolyBound d u v K) :
    PolyBound d (dual v) (dual u) K := by
  intro c
  let g := trig (posPart c)
  let w := fun x => witness u (g x)
  have hd := (dual_bounds hu hu2).1
  have hd0 : 0 < dual u := by linarith
  have hu0 : 0 < u := by linarith
  have hg : Continuous g := trig_cont _
  have wc : Continuous w :=
    (Complex.continuous_ofReal.comp (hg.norm.rpow_const
      (fun _ => Or.inr (by linarith : 0 ≤ dual u - 2)))).mul hg
  have hw : MemLp w (ENNReal.ofReal u) (Haar d) :=
    wc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨h,hh,hP,hb'⟩ := extend_bound hu.le hs hb w hw
  have hf := trig_mem c (dual v)
  have hgm := trig_mem (posPart c) (dual u)
  have hn := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := K)) hf.2.ne
  apply (ENNReal.toReal_le_toReal hgm.2.ne hn).mp
  refine dual_cancel (u := u) (W := (eLpNorm w (ENNReal.ofReal u) (Haar d)).toReal)
    hu ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg ?_ ?_
  · rw [← opp_moment_eq hu0 hw, ← opp_moment_eq hd0 hgm]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => witness_power hu hu2 _))
  have hpair := pair_projected c (hw.integrable (ENNReal.one_le_ofReal.mpr hu.le))
    (hh.integrable (ENNReal.one_le_ofReal.mpr hu.le)) hP
  have hp : (∫ x, conj (trig (posPart c) x) * w x ∂Haar d) =
      ↑((eLpNorm (trig (posPart c)) (ENNReal.ofReal (dual u)) (Haar d)).toReal ^ dual u) := by
    rw [← opp_moment_eq hd0 hgm, ← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => witness_pair hu hu2 _)
  rw [hp] at hpair
  have hh' := hh.mono_exponent (ENNReal.ofReal_le_ofReal hvu)
  have h1 := pair_holder hv hf hh'
  rw [← hpair, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.2.ne) hb'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at h2 ⊢
  apply h1.trans
  rw [mul_comm K, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg

theorem dual_same (hu : 1 < u) (hu2 : u ≤ 2) (hs : SameBound d u) :
    SameBound d (dual u) := by
  obtain ⟨M,hM,h⟩ := hs
  exact ⟨M,hM,poly_dual hu hu2 hu le_rfl hM.le ⟨M,hM,h⟩ h⟩

def LowerBounded (d : ℕ) : Prop := ∀ q, 1 < q → q < 2 → SameBound d q

def PolyLow (d : ℕ) : Prop :=
  ∀ s : ℝ, q₀ d ≤ s → s < 2 →
    ∃ u v : ℝ, 1 < u ∧ u < s ∧ a d s < v ∧ 0 < v ∧ v < u ∧ PolyBound d u v 1

lemma reverse_low (hs : LowerBounded d) (hu : 1 < u) (hu2 : u < 2)
    (hv : 1 < v) (hvu : v < u) (hc : PolyBound d u v 1) :
    Contract d (dual v) (dual u) := by
  have hv2 := hvu.trans hu2
  exact extend_contract (dual_gt_one hv).le (dual_same hv hv2.le (hs v hv hv2))
    (poly_dual hu hu2.le hv hvu.le zero_le_one (hs u hu hu2) hc)

theorem full_of_low (hd : 3 ≤ d) (hs : LowerBounded d) (hL : PolyLow d) :
    (∀ q : ℝ, q₀ d ≤ q → q ≠ 2 → Rectangle d q) ∧ RectangleInf d := by
  constructor
  · intro q hq hne
    rcases lt_or_gt_of_ne hne with h|h
    · obtain ⟨u,v,hu,hus,hv,hvp,hvu,hc⟩ := hL q hq h
      exact ⟨u,v,hu,hus,hv,hvp,hvu,extend_contract hu.le (hs u hu (hus.trans h)) hc⟩
    have ha := (a_high hd h).1
    obtain ⟨hu,eq⟩ := dual_a hd h
    obtain ⟨u,v,hu1,hu2,hv1,-,hv2,hc⟩ := hL _ hu.le (dual_lt_two ha)
    rw [eq] at hv1
    have hq1 : 1 < q := by linarith
    have hv : 1 < v := lt_trans (dual_gt_one hq1) hv1
    have h1 := dual_strict (dual_gt_one hq1) hv1
    have h2 := dual_strict hu1 hu2
    rw [dual_invol hq1] at h1
    rw [dual_invol (by linarith : 1 < a d q)] at h2
    exact ⟨_,_,dual_gt_one hv,h1,h2,by linarith,dual_strict hv hv2,reverse_low hs hu1 (hu2.trans (dual_lt_two ha)) hv hv2 hc⟩
  · obtain ⟨hl,eq⟩ := dual_aInf hd
    have ha := aInf_high hd
    obtain ⟨u,v,hu1,hu2,hv,-,hv2,hc⟩ := hL _ hl.le (dual_lt_two ha)
    rw [eq] at hv
    have h := dual_strict hu1 hu2
    rw [dual_invol (by linarith : 1 < aInf d)] at h
    exact ⟨_,_,dual_gt_one hv,h,by linarith,dual_strict hv hv2,reverse_low hs hu1 (hu2.trans (dual_lt_two ha)) hv hv2 hc⟩

theorem three_four_of_low (hs : LowerBounded 3) (hL : PolyLow 3) : ThreeFour := by
  obtain ⟨u,v,hu,hu2,hv,_,hvu,hc⟩ := hL (5/3) (by rw [q₀_three]; norm_num) (by norm_num)
  rw [a3_low] at hv
  have hv1 : 1 < v := by linarith
  have hdu := dual_strict hu hu2
  have hdv := dual_strict (show (1 : ℝ) < 4/3 by norm_num) hv
  norm_num [dual] at hdu hdv
  have hp := poly_dual hu (by linarith) hv1 hvu.le zero_le_one (hs u hu (by linarith)) hc
  have hw : SameBound 3 4 := by
    have h := dual_same (show (1 : ℝ) < 4/3 by norm_num) (by norm_num)
      (hs (4/3) (by norm_num) (by norm_num))
    norm_num [dual] at h
    exact h
  have h4 : dual v < 4 := by unfold dual; linarith
  refine ⟨dual u, by unfold dual; linarith, (dual_strict hv1 hvu).trans h4,
    extend_contract (by norm_num) hw ?_⟩
  intro c
  exact (hp c).trans (mul_le_mul_right
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal h4.le)
      (trig_cont c).aestronglyMeasurable) _)

end Riesz
