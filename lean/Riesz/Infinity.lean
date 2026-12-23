import Riesz.Witness
import Riesz.Operator

/-! The input of the upper-bound example at infinity has uniformly
flat modulus up to order two in x = t². All frequencies are finite. -/
noncomputable section
namespace Riesz
open MeasureTheory Filter Topology
open scoped ENNReal
attribute [local instance] fourierCircleMeasure fourierCircleProb

variable {d : ℕ} {p : ℝ}

def InfinityContract (d : ℕ) (p : ℝ) : Prop :=
  ∀ f : Torus d → ℂ, MemLp f ∞ (Haar d) →
    eLpNorm (projection f) (ENNReal.ofReal p) (Haar d) ≤ eLpNorm f ∞ (Haar d)

namespace Witness

lemma flat_bound {x y c : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hy : |y| ≤ 2)
    (hc : x < c + 1/4) :
    (1+(-1/2)*x*(y^2-2)+(-1/8)*x^2*((y^2-2)^2-2))^2+x*y^2 ≤ (1+x+c*x^2)^2 := by
  have hy' := abs_le.mp hy
  have hz : |y^2-2| ≤ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hz' : |(y^2-2)^2-2| ≤ 2 := by
    rw [abs_le] at hz ⊢
    constructor <;> nlinarith [hz.1,hz.2]
  have hm := (le_abs_self ((y^2-2)*((y^2-2)^2-2))).trans
    (by rw [abs_mul]; exact mul_le_mul hz hz' (abs_nonneg _) (by norm_num) :
      |(y^2-2)*((y^2-2)^2-2)| ≤ 2*2)
  have hs : ((y^2-2)^2-2)^2 ≤ 4 := by
    rw [abs_le] at hz'
    nlinarith [hz'.1,hz'.2]
  have h1 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ x^3)
  have h2 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ x^4)
  have h3 := mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ x^3)
  have h4 := mul_le_mul_of_nonneg_left hc.le (by positivity : 0 ≤ x^2)
  have h5 := mul_le_mul_of_nonneg_left (by linarith : -(1/4) ≤ c) (by positivity : 0 ≤ x^3)
  linarith only [h1,h2,h3,h4,h5,sq_nonneg (c*x^2),pow_nonneg hx.le 3]

theorem flat_input (hd : 2 ≤ d) {x c : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (hc : x < c + 1/4) :
    (eLpNorm (input hd (Real.sqrt x) x (-1/2) (-1/8)) ∞ (Haar d)).toReal ≤ 1+x+c*x^2 := by
  have hz : 0 ≤ 1+x+c*x^2 := by
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : -(1/4) ≤ c) (sq_nonneg x)]
  have hm : ∀ z, ‖input hd (Real.sqrt x) x (-1/2) (-1/8) z‖ ≤ 1+x+c*x^2 := by
    intro z
    have hl := input_norm_sq hd (Real.sqrt x) x (-1/2) (-1/8) z
    rw [Real.sq_sqrt hx.le] at hl
    exact le_of_sq_le_sq (hl.le.trans (flat_bound hx hx' (Y_abs_le hd z) hc)) hz
  rw [eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hm))).trans_eq (ENNReal.toReal_ofReal hz)

theorem exclude_infinity (hd : 2 ≤ d) (hp : 3 < p)
    (hex : Tendsto (fun x : ℝ =>
      ((eLpNorm (output hd (Real.sqrt x)) (ENNReal.ofReal p) (Haar d)).toReal - 1 - x) / x^2)
        (𝓝[>] (0:ℝ)) (𝓝 ((p-4)/4))) : ¬ InfinityContract d p := by
  intro H
  obtain ⟨c,hc,hcp⟩ := exists_between (show -(1/4) < (p-4)/4 by linarith)
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), x < 1 :=
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), x < c + 1/4 :=
    (gt_mem_nhds (by linarith : 0 < c + 1/4)).filter_mono nhdsWithin_le_nhds
  have h0 : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,⟨⟨hx,hx1⟩,hx2⟩,hx3⟩ :=
    (((h0.and h1).and h2).and (hex.eventually (lt_mem_nhds hcp))).exists
  change 0 < x at hx
  have hi := (input_cont hd (Real.sqrt x) x (-1/2) (-1/8)).memLp_of_hasCompactSupport
    (p := ∞) (μ := Haar d) (HasCompactSupport.of_compactSpace _)
  have ho := (output_cont hd (Real.sqrt x)).memLp_of_hasCompactSupport
    (p := ENNReal.ofReal 2) (μ := Haar d) (HasCompactSupport.of_compactSpace _)
  have h := H _ hi
  rw [eLpNorm_congr_ae (projection_eq_of_projected (projected hd _ _ _ _) (by norm_num : (1:ℝ)<2) ho)] at h
  have h' := (ENNReal.toReal_mono hi.2.ne h).trans (flat_input hd hx hx1.le hx2)
  have h'' := (lt_div_iff₀ (by positivity : 0 < x^2)).mp hx3
  linarith

end Witness
end Riesz
