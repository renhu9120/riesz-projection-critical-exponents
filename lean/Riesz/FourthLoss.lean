import Riesz.Polynomial
import Riesz.Power

/-! A loss-sensitive fourth moment bound using the parallelogram identity.
No partition of the integration domain or interpolation theorem is needed. -/
noncomputable section
open MeasureTheory
namespace Riesz

lemma loss_pointwise (u v : ℂ) :
    2 * (‖u+v‖^2 * ‖u-v‖^2) ≤
      2 * ‖u‖^4 + ‖v‖^4 + 4 * ‖v‖^2 + 4 * (‖u+v‖^2 - 1)^2 := by
  have h := parallelogram_law_with_norm ℂ u v
  simp only [← sq] at h
  linarith only [congrArg (fun t : ℝ => ‖u+v‖^2 * t) h,
    sq_nonneg (‖u‖^2 - ‖u+v‖^2), sq_nonneg (‖v‖^2 - 2 * (‖u+v‖^2 - 1))]

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma finite_moment {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma variance_four {f : Ω → ℂ} (hf : Continuous f)
    (h4 : (∫ z, ‖f z‖^4 ∂μ) = 1) :
    (∫ z, (‖f z‖^2 - 1)^2 ∂μ) = 2 * (1 - ∫ z, ‖f z‖^2 ∂μ) := by
  have he (z : Ω) : (‖f z‖^2 - 1)^2 = ‖f z‖^4 - 2 * ‖f z‖^2 + 1 := by ring
  simp_rw [he]
  rw [integral_add (finite_moment (by fun_prop)) (integrable_const _),
    integral_sub (finite_moment (by fun_prop)) (finite_moment (by fun_prop)),
    integral_const_mul, h4, integral_const, probReal_univ, one_smul]
  ring

theorem fourth_loss_of_square {u v : Ω → ℂ} {E : ℝ} (hu : Continuous u)
    (hv : Continuous v)
    (hsq : (∫ z, ‖u z‖^4 ∂μ) + (∫ z, ‖v z‖^4 ∂μ) =
      ∫ z, ‖u z + v z‖^2 * ‖u z - v z‖^2 ∂μ)
    (hn : (∫ z, ‖u z + v z‖^4 ∂μ) = 1)
    (h2 : 1 - (∫ z, ‖u z + v z‖^2 ∂μ) ≤ E)
    (hv2 : (∫ z, ‖v z‖^2 ∂μ) ≤ E) :
    (∫ z, ‖v z‖^4 ∂μ) ≤ 12 * E := by
  have h := integral_mono (μ := μ) (f := fun z => 2 * (‖u z + v z‖^2 * ‖u z - v z‖^2))
    (g := fun z => 2 * ‖u z‖^4 + ‖v z‖^4 + 4 * ‖v z‖^2 + 4 * (‖u z+v z‖^2 - 1)^2)
    (finite_moment (by fun_prop)) (finite_moment (by fun_prop))
    (fun z => loss_pointwise (u z) (v z))
  rw [integral_const_mul, ← hsq,
    integral_add (finite_moment (by fun_prop)) (finite_moment (by fun_prop)),
    integral_add (finite_moment (by fun_prop)) (finite_moment (by fun_prop)),
    integral_add (finite_moment (by fun_prop)) (finite_moment (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    variance_four (f := fun z => u z + v z) (by fun_prop) hn] at h
  linarith

attribute [local instance] fourierCircleMeasure fourierCircleProb

variable {d : ℕ}

theorem trig_parseval (c : Coeff d) :
    HasSum (fun k => ‖c k‖^2) (∫ x, ‖trig c x‖^2 ∂Haar d) := by
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff (synth 2 c)
  simp only [synth_coeff] at h
  have he : (∫ x, ‖synth 2 c x‖^2 ∂Haar d) = ∫ x, ‖trig c x‖^2 ∂Haar d := by
    apply integral_congr_ae
    filter_upwards [synth_ae 2 c] with x hx
    rw [hx]
  rw [← he]
  exact h

/-- The loss bound for the actual negative coordinate frequencies, in any dimension. -/
theorem trig_fourth_loss (c : Coeff d) (j : Fin d)
    (hn : (∫ z, ‖trig c z‖^4 ∂Haar d) = 1) :
    (∫ z, ‖trig (negCoord j c) z‖^4 ∂Haar d) ≤
      12 * (1 - ∫ z, ‖trig (posPart c) z‖^2 ∂Haar d) := by
  have hslice := power_four_identity (trig_cont _) (trig_cont _) (trig_orbit j c)
  have hsum : (∫ z, ‖trig (negCoord j c) z‖^2 ∂Haar d) +
      (∫ z, ‖trig (posPart c) z‖^2 ∂Haar d) ≤ ∫ z, ‖trig c z‖^2 ∂Haar d := by
    refine hasSum_le ?_ ((trig_parseval _).add (trig_parseval _)) (trig_parseval _)
    intro k
    simp only [negCoord, posPart, Finsupp.filter_apply]
    by_cases hk : ∀ i, 0 ≤ k i
    · simp [hk, not_lt.mpr (hk j)]
    · simp only [if_neg hk, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      split
      · exact le_rfl
      · simp
  have hle : (∫ z, ‖trig c z‖^2 ∂Haar d) ≤ 1 := by
    have h0 : 0 ≤ ∫ z, (‖trig c z‖^2 - 1)^2 ∂Haar d := integral_nonneg (fun _ => sq_nonneg _)
    rw [variance_four (trig_cont c) hn] at h0
    linarith
  have hz : 0 ≤ ∫ z, ‖trig (negCoord j c) z‖^2 ∂Haar d :=
    integral_nonneg (fun _ => sq_nonneg _)
  refine fourth_loss_of_square (trig_cont _) (trig_cont _) hslice ?_ ?_ ?_
  · simpa only [trig_split] using hn
  · simp only [trig_split]
    linarith
  · linarith

end Riesz
