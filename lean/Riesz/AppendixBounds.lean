import Riesz.FourthLoss
import Riesz.Marginal
import Riesz.Duality
import Riesz.Pieces

/-! Direct argument on the three-torus. Two scalar comparisons replace
the two uses of Taylor remainders after taking third moments. -/
noncomputable section
namespace Riesz.Appendix
open MeasureTheory
open scoped ENNReal ComplexConjugate
attribute [local instance] fourierCircleMeasure fourierCircleProb

def E (c : Coeff 3) : ℝ := 1 - ∫ z, ‖trig (posPart c) z‖^2 ∂Haar 3
def D (c : Coeff 3) : ℝ := 1 - ∫ z, ‖trig (posPart c) z‖^(5/2:ℝ) ∂Haar 3

lemma pow3 (t : ℝ) : t ^ (3:ℝ) = t ^ (3:ℕ) := by exact_mod_cast Real.rpow_natCast t 3
lemma pow4 (t : ℝ) : t ^ (4:ℝ) = t ^ (4:ℕ) := by exact_mod_cast Real.rpow_natCast t 4

theorem coordinate_chain (c : Coeff 3) (j : Fin 3) :
    eLpNorm (trig (posPart c)) (ENNReal.ofReal (5/2)) (Haar 3) ≤
      eLpNorm (trig (coord j c)) (ENNReal.ofReal 3) (Haar 3) := by
  have hs : (Finset.univ.erase j).card = 2 := by simp
  obtain ⟨i,k,hi,he⟩ := Finset.card_eq_two.mp hs
  have h : posPart c = coord i (coord k (coord j c)) := by
    rw [← keep_univ, ← Finset.insert_erase (Finset.mem_univ j), keep_insert_left, he,
      keep_insert, show ({k} : Finset (Fin 3)) = insert k ∅ by simp, keep_insert, keep_empty]
  rw [h]
  have ha := coord_contraction_ne (by norm_num : (1:ℝ)<3) (by norm_num) (coord j c) k
  have hb := coord_contraction_ne (by norm_num : (1:ℝ)<8/3) (by norm_num) (coord k (coord j c)) i
  rw [show b 3 = 8/3 by norm_num [b]] at ha
  rw [show b (8/3) = 5/2 by norm_num [b]] at hb
  exact hb.trans ha

theorem deficits (c : Coeff 3) (j : Fin 3)
    (hn : (∫ z, ‖trig c z‖^4 ∂Haar 3) = 1) :
    0 ≤ D c ∧ 1 - (∫ z, ‖trig (coord j c) z‖^3 ∂Haar 3) ≤ 6/5 * D c := by
  have hn' : (∫ z, ‖trig c z‖^(4:ℝ) ∂Haar 3) = 1 := by simpa only [pow4] using hn
  have hx := marginal_deficit (by norm_num : (1:ℝ)<4) (by norm_num)
    (trig_cont _) (trig_cont _) (coord_analytic_orbits c j) hn'
  rw [show b 4 = 3 by norm_num [b], uniform_trig_norm _ (by norm_num : (0:ℝ)<3)] at hx
  let A := (eLpNorm (trig (coord j c)) (ENNReal.ofReal 3) (Haar 3)).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hg := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0:ℝ)≤5/6)
    (by norm_num : (0:ℝ)≤1/6) (Real.rpow_nonneg hA 3) zero_le_one (by norm_num)
  rw [← Real.rpow_mul hA, show (3:ℝ)*(5/6) = 5/2 by norm_num, Real.one_rpow, mul_one] at hg
  have h := Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono (trig_mem (coord j c) 3).2.ne (coordinate_chain c j))
    (by norm_num : (0:ℝ)≤5/2)
  unfold D
  rw [uniform_trig_norm _ (by norm_num : (0:ℝ)<5/2)]
  simp_rw [← pow3, uniform_trig_norm _ (by norm_num : (0:ℝ)<3)]
  unfold A at hg
  constructor <;> linarith

theorem lower_four_thirds (c : Coeff 3)
    (hn : (∫ z, ‖trig c z‖^4 ∂Haar 3) = 1) :
    1 - 4/3 * E c ≤ ∫ z, ‖trig (posPart c) z‖^(4/3:ℝ) ∂Haar 3 := by
  let g := trig (posPart c)
  have hi (a : Coeff 3) : Integrable (trig a) (Haar 3) :=
    (trig_cont a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : Projected g g := by
    intro k
    simp only [g, trig_coeff, posPart, Finsupp.filter_apply]
    split <;> simp
  have h1 := pair_projected c (hi _) (hi _) hp
  have h2 := pair_holder (by norm_num : (1:ℝ)<4/3) (trig_mem c _) (trig_mem (posPart c) _)
  rw [← h1, show dual (4/3) = 4 by norm_num [dual]] at h2
  have he : (∫ z, conj (g z) * g z ∂Haar 3) = ↑(∫ z, ‖g z‖^2 ∂Haar 3) := by
    rw [← integral_complex_ofReal]
    simp only [Complex.conj_mul', Complex.ofReal_pow]
  rw [he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))] at h2
  have hn' : (∫ z, ‖trig c z‖^(4:ℝ) ∂Haar 3) = 1 := by simpa only [pow4] using hn
  rw [uniform_trig_norm _ (by norm_num : (0:ℝ)<4)] at hn'
  have hy := Real.young_inequality_of_nonneg
    (show 0 ≤ (eLpNorm (trig c) (ENNReal.ofReal 4) (Haar 3)).toReal from ENNReal.toReal_nonneg)
    (show 0 ≤ (eLpNorm g (ENNReal.ofReal (4/3)) (Haar 3)).toReal from ENNReal.toReal_nonneg)
    (show Real.HolderConjugate 4 (4/3) by rw [Real.holderConjugate_iff]; norm_num)
  rw [hn'] at hy
  rw [uniform_trig_norm _ (by norm_num : (0:ℝ)<4/3)]
  unfold E
  unfold g at *
  linarith

end Riesz.Appendix
