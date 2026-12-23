import Riesz.AppendixBounds

/-! A polynomial majorant at the two exponents in Appendix A. -/
noncomputable section
namespace Riesz.Appendix
open MeasureTheory
attribute [local instance] fourierCircleMeasure fourierCircleProb

private theorem polynomial_majorant {a : ℝ} (ha : 0 ≤ a) :
    32*a^15 + 45*a^8 ≤ 7 + 70*(a^6)^2 + 60*|a^6-1|^3 := by
  rcases le_total a 1 with h | h
  · have hx : 0 ≤ (1-a)^3*(32*a^12+96*a^11+192*a^10+250*a^9+270*a^8+252*a^7+
        196*a^6+147*a^5+105*a^4+70*a^3+42*a^2+21*a+7) := by
      have := sub_nonneg.mpr h
      positivity
    linarith only [hx, show 0 ≤ |a^6-1|^3 by positivity]
  · rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ h))]
    have hx : 0 ≤ (a-1)^3*(60*a^15+180*a^14+360*a^13+568*a^12+804*a^11+1068*a^10+
        1250*a^9+1350*a^8+1368*a^7+1304*a^6+1113*a^5+795*a^4+530*a^3+318*a^2+159*a+53) := by
      have := sub_nonneg.mpr h
      positivity
    linarith only [hx]

theorem scalar_majorant {t : ℝ} (ht : 0 ≤ t) :
    32*t^(5/2:ℝ)+45*t^(4/3:ℝ) ≤ 7+70*t^2+60*|t-1|^3 := by
  have h := polynomial_majorant (Real.rpow_nonneg ht (1/6))
  rw [← Real.rpow_mul_natCast ht, ← Real.rpow_mul_natCast ht, ← Real.rpow_mul_natCast ht] at h
  norm_num at h
  exact h

theorem moment_gap (c : Coeff 3) (hn : (∫ z, ‖trig c z‖^4 ∂Haar 3) = 1) :
    10 * E c ≤ 32 * D c + 60 * ∫ z, |‖trig (posPart c) z‖-1|^3 ∂Haar 3 := by
  let g := trig (posPart c)
  have hg : Continuous g := trig_cont _
  have h₁ := opp_moment_of_memLp (by norm_num : (0:ℝ)<5/2) (trig_mem (posPart c) _)
  have h₂ := opp_moment_of_memLp (by norm_num : (0:ℝ)<4/3) (trig_mem (posPart c) _)
  have h₃ : Integrable (fun z => ‖g z‖^2) (Haar 3) :=
    (hg.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₄ : Integrable (fun z => |‖g z‖-1|^3) (Haar 3) :=
    ((hg.norm.sub continuous_const).abs.pow 3).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hl := integral_mono
    ((h₁.const_mul 32).add (h₂.const_mul 45))
    (((integrable_const (7:ℝ)).add (h₃.const_mul 70)).add (h₄.const_mul 60))
    (fun z => scalar_majorant (norm_nonneg (g z)))
  simp only [Pi.add_apply] at hl
  rw [integral_add (h₁.const_mul _) (h₂.const_mul _),
    integral_add (f := fun z => 7+70*‖g z‖^2) ((integrable_const (7:ℝ)).add (h₃.const_mul 70)) (h₄.const_mul _),
    integral_add (integrable_const _) (h₃.const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hl
  have h := lower_four_thirds c hn
  unfold E D at *
  unfold g at hl
  linarith

theorem interpolate_moments (c : Coeff 3) {θ : ℝ} (ht : 0 < θ) (hu : θ < 1) :
    (∫ z, ‖trig (posPart c) z‖^((5/2:ℝ)*(1-θ)+4*θ) ∂Haar 3) ≤
      (1-θ) * (1-D c) + θ * ∫ z, ‖trig (posPart c) z‖^4 ∂Haar 3 := by
  let g := trig (posPart c)
  have h₁ := opp_moment_of_memLp (by norm_num : (0:ℝ)<5/2) (trig_mem (posPart c) _)
  have h₂ := opp_moment_of_memLp (by norm_num : (0:ℝ)<4) (trig_mem (posPart c) _)
  have h₃ := opp_moment_of_memLp (by nlinarith : 0 < (5/2:ℝ)*(1-θ)+4*θ) (trig_mem (posPart c) _)
  unfold D
  rw [sub_sub_cancel]
  simp_rw [← pow4]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h₁.const_mul _) (h₂.const_mul _)]
  refine integral_mono h₃ ((h₁.const_mul _).add (h₂.const_mul _)) (fun z => ?_)
  have ht' := sub_nonneg.mpr hu.le
  have h := norm_nonneg (g z)
  rw [Real.rpow_add_of_nonneg h (by positivity) (by positivity), Real.rpow_mul h, Real.rpow_mul h]
  exact Real.geom_mean_le_arith_mean2_weighted ht' ht.le (by positivity) (by positivity) (by ring)

end Riesz.Appendix
