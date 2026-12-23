import Riesz.Statement
import Riesz.Cancellation

/-! Analytic slice certificates for finite Fourier sums on the actual torus. -/
noncomputable section
namespace Riesz

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

/-- Rotation on the j-th circle, parametrized in radians. -/
def orbitShift (j : Fin d) (θ : ℝ) : Torus d :=
  Pi.single j ((θ / (2 * Real.pi) : ℝ) : UnitAddCircle)

lemma continuous_orbitShift (j : Fin d) : Continuous (orbitShift j) := by
  apply continuous_pi
  intro i
  by_cases h : i = j
  · subst i
    simp only [orbitShift, Pi.single_eq_same]
    exact (AddCircle.continuous_mk' _).comp (continuous_id.div_const _)
  · simp only [orbitShift, Pi.single_eq_of_ne h]
    exact continuous_const

lemma fourier_radian_nat {n : ℤ} (hn : 0 ≤ n) (θ : ℝ) :
    fourier n ((θ / (2 * Real.pi) : ℝ) : UnitAddCircle) =
      (circleMap 0 1 θ) ^ n.toNat := by
  rw [fourier_coe_apply, circleMap_zero_pow, one_pow, circleMap_zero]
  have hcast : (n.toNat : ℂ) = (n : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
  simp only [Complex.ofReal_one, one_mul, div_one, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast, hcast]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

lemma mFourier_orbitShift (j : Fin d) (θ : ℝ) (n : Freq d) (x : Torus d) :
    mFourier n (orbitShift j θ + x) =
      mFourier n x * fourier (n j) ((θ / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
  have hs : mFourier n (orbitShift j θ) =
      fourier (n j) ((θ / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
    simp only [mFourier, ContinuousMap.coe_mk]
    rw [Finset.prod_eq_single j]
    · simp [orbitShift]
    · intro i _ h
      rw [orbitShift, Pi.single_eq_of_ne h, fourier_eval_zero]
    · simp
  rw [add_comm]
  have hadd : mFourier n (x + orbitShift j θ) =
      mFourier n x * mFourier n (orbitShift j θ) := by
    simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
      smul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]
  rw [hadd, hs]

/-- The two supports and their coefficients need not agree. The zero mode is
excluded on the conjugated factor, and admitted on the other factor. -/
theorem mFourier_product_analyticOrbits
    (j : Fin d) (s t : Finset (Freq d)) (c b : Freq d → ℂ)
    (hs : ∀ n ∈ s, n j < 0) (ht : ∀ n ∈ t, 0 ≤ n j) :
    HasAnalyticOrbits (Haar d) (fun x ↦
      star (∑ n ∈ s, c n * mFourier n x) * (∑ n ∈ t, b n * mFourier n x)) := by
  let A (x : Torus d) (z : ℂ) := ∑ n ∈ s, star (c n * mFourier n x) * z ^ (-n j).toNat
  let B (x : Torus d) (z : ℂ) := ∑ n ∈ t, b n * mFourier n x * z ^ (n j).toNat
  refine ⟨fun θ x ↦ orbitShift j θ + x, fun x z ↦ A x z * B x z, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ
    exact measurePreserving_add_left (Haar d) (orbitShift j θ)
  · intro x
    apply AnalyticOnNhd.mul
    · apply Finset.analyticOnNhd_fun_sum
      exact fun n _ ↦ analyticOnNhd_const.mul (analyticOnNhd_id.pow _)
    · apply Finset.analyticOnNhd_fun_sum
      exact fun n _ ↦ analyticOnNhd_const.mul (analyticOnNhd_id.pow _)
  · intro x
    have hz : A x 0 = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have he : (-n j).toNat ≠ 0 := by have := hs n hn; omega
      rw [zero_pow he, mul_zero]
    exact mul_eq_zero_of_left hz _
  · intro x θ
    dsimp only [A, B]
    rw [star_sum]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro n hn
      have hθ : star (fourier (n j) ((θ / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
          circleMap 0 1 θ ^ (-n j).toNat := by
        rw [Complex.star_def, ← fourier_neg, fourier_radian_nat (le_of_lt (neg_pos.mpr (hs n hn)))]
      rw [mFourier_orbitShift, ← mul_assoc, star_mul (c n * mFourier n x), hθ, mul_comm]
    · refine Finset.sum_congr rfl ?_
      intro n hn
      rw [mFourier_orbitShift, fourier_radian_nat (ht n hn), mul_assoc]
  · have hcont : Continuous (fun p : ℝ × Torus d ↦ orbitShift j p.1 + p.2) :=
      ((continuous_orbitShift j).comp continuous_fst).add continuous_snd
    exact hcont.measurable


/-- The orbit criterion can be used directly from support witnesses for the
two factors. No Fourier coefficients need to be grouped by their j-th index. -/
theorem analyticOrbits_of_mFourier_repr
    (j : Fin d) {k g : Torus d → ℂ}
    (hk : ∃ (s : Finset (Freq d)) (c : Freq d → ℂ),
      (∀ n ∈ s, n j < 0) ∧ ∀ x, k x = ∑ n ∈ s, c n * mFourier n x)
    (hg : ∃ (t : Finset (Freq d)) (b : Freq d → ℂ),
      (∀ n ∈ t, 0 ≤ n j) ∧ ∀ x, g x = ∑ n ∈ t, b n * mFourier n x) :
    HasAnalyticOrbits (Haar d) (fun x ↦ star (k x) * g x) := by
  obtain ⟨s, c, hs, hks⟩ := hk
  obtain ⟨t, b, ht, hgt⟩ := hg
  simp_rw [hks, hgt]
  exact mFourier_product_analyticOrbits j s t c b hs ht

/-- Lemma 3.2 with scalar good and bad set budgets for each coordinate. -/
theorem mFourier_truncated_cancellation
    {B : Set (Torus d)} (hB : MeasurableSet B)
    {q : ℝ} (hq : 1 ≤ q) {E M : ℝ} (hE : 0 ≤ E) (hM : 0 ≤ M)
    {k : Fin d → Torus d → ℂ} {f g : Torus d → ℂ}
    (hk : ∀ j, ∃ (s : Finset (Freq d)) (c : Freq d → ℂ),
      (∀ n ∈ s, n j < 0) ∧ ∀ x, k j x = ∑ n ∈ s, c n * mFourier n x)
    (hg : ∃ (t : Finset (Freq d)) (b : Freq d → ℂ),
      (∀ n ∈ t, ∀ j, 0 ≤ n j) ∧ ∀ x, g x = ∑ n ∈ t, b n * mFourier n x)
    (hsum : ∀ z, f z - g z = ∑ j, k j z)
    (hsmall : ∀ z ∈ B, ‖g z‖ ≤ 2)
    (hgood : ∀ j, (∫ z in B, ‖k j z‖^2 ∂Haar d) ≤ E)
    (hbad : ∀ j, (∫ z in Bᶜ, 1 + ‖k j z‖^q + ‖g z‖^q ∂Haar d) ≤ M) :
    ‖∫ z in B, star (f z - g z) * g z ∂Haar d‖ ≤
      (d : ℝ) * (2 * Real.sqrt ((4*E)*(2*M)) + 4*(2*M)) := by
  have hkc (j : Fin d) : Continuous (k j) := by
    obtain ⟨s,c,_,h⟩ := hk j
    rw [funext h]
    exact continuous_finset_sum _ (fun n _ ↦ continuous_const.mul (mFourier n).continuous)
  obtain ⟨t, b, ht, hgt⟩ := hg
  have hgc : Continuous g := by
    rw [funext hgt]
    exact continuous_finset_sum _ (fun n _ ↦ continuous_const.mul (mFourier n).continuous)
  have lint {u : Torus d → ℝ} (hu : Continuous u) (A : Set (Torus d)) :
      IntegrableOn u A (Haar d) :=
    (show Integrable u (Haar d) by
      simpa using (hu.continuousOn.integrableOn_compact (μ := Haar d)
        (isCompact_univ : IsCompact (Set.univ : Set (Torus d))))).integrableOn
  refine truncated_cancellation (k := k) hB hq (by positivity) (by positivity)
    hkc hgc hsum ?_ ?_ ?_
  · intro j
    exact analyticOrbits_of_mFourier_repr j (hk j) ⟨t,b,fun n hn ↦ ht n hn j,hgt⟩
  · intro j
    refine le_trans (b := ∫ z in B, (4:ℝ) * ‖k j z‖^2 ∂Haar d) ?_ ?_
    · apply setIntegral_mono_on (lint (((hkc j).star.mul hgc).norm.pow 2) _)
        (lint (continuous_const.mul ((hkc j).norm.pow 2)) _) hB
      intro x hx
      simp only [Pi.mul_apply]
      rw [norm_mul, norm_star, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (g x), hsmall x hx])
        (sq_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hgood j) (by norm_num)
  · intro j
    have hq' : 0 ≤ q := by linarith
    have hc (a : ℝ) : Continuous (fun z ↦ a + ‖k j z‖^q + ‖g z‖^q) :=
      (continuous_const.add ((hkc j).norm.rpow_const (fun _ ↦ Or.inr hq'))).add
        (hgc.norm.rpow_const (fun _ ↦ Or.inr hq'))
    refine le_trans (b := ∫ z in Bᶜ, (2:ℝ) * (1 + ‖k j z‖^q + ‖g z‖^q) ∂Haar d) ?_ ?_
    · apply setIntegral_mono_on (lint (hc 2) _) (lint (continuous_const.mul (hc 1)) _) hB.compl
      intro x _
      simp only [Pi.mul_apply]
      linarith [Real.rpow_nonneg (norm_nonneg (k j x)) q, Real.rpow_nonneg (norm_nonneg (g x)) q]
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hbad j) (by norm_num)

end Riesz
