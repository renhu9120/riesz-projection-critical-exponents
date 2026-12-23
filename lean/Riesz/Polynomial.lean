import Riesz.Fourier
import Riesz.Orbit

noncomputable section
namespace Riesz
open MeasureTheory UnitAddTorus Filter Topology
open scoped ENNReal ComplexConjugate
attribute [local instance] fourierCircleMeasure fourierCircleProb


abbrev Coeff (d : ℕ) := Freq d →₀ ℂ
variable {d : ℕ}

def trig (c : Coeff d) : Torus d → ℂ := fun x =>
  ∑ k ∈ c.support, c k * mFourier k x

theorem trig_cont (c : Coeff d) : Continuous (trig c) :=
  continuous_finset_sum _ (fun k _ => continuous_const.mul (mFourier k).continuous)

def synth (p : ℝ≥0∞) [Fact (1 ≤ p)] : Coeff d →ₗ[ℂ] Lp ℂ p (Haar d) :=
  Finsupp.linearCombination ℂ (mFourierLp p)

theorem synth_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : Coeff d) :
    ⇑(synth p c) =ᵐ[Haar d] trig c := by
  rw [synth, Finsupp.linearCombination_apply]
  unfold Finsupp.sum trig
  generalize c.support = s
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero ℂ p (Haar d)
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    filter_upwards [Lp.coeFn_add (c k • mFourierLp p k) (∑ i ∈ s, c i • mFourierLp p i),
      Lp.coeFn_smul (c k) (mFourierLp p k), coeFn_mFourierLp p k, ih] with x ha hb hc hd
    simp only [ha, Pi.add_apply, hb, Pi.smul_apply, hc, hd, smul_eq_mul, Finset.sum_insert hk]

theorem synth_coeff (c : Coeff d) (k : Freq d) :
    mFourierCoeff (synth 2 c) k = c k := by
  rw [← mFourierBasis_repr, synth, Finsupp.linearCombination_apply]
  have h (i : Freq d) : mFourierBasis.repr (mFourierLp 2 i) = lp.single 2 i 1 := by
    simpa only [coe_mFourierBasis] using (mFourierBasis (d := Fin d)).repr_self i
  simp only [Finsupp.sum, map_sum, map_smul, h,
    lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · intro hk
    simp [Finsupp.notMem_support_iff.mp hk]

theorem trig_coeff (c : Coeff d) (k : Freq d) :
    mFourierCoeff (trig c) k = c k := by
  rw [← coeff_congr (synth_ae 2 c), synth_coeff]

def posPart (c : Coeff d) := c.filter (fun k => ∀ j, 0 ≤ k j)
def coord (j : Fin d) (c : Coeff d) := c.filter (fun k => 0 ≤ k j)
def negCoord (j : Fin d) (c : Coeff d) := c.filter (fun k => k j < 0)

theorem posPart_sub (c e : Coeff d) :
    posPart (c-e) = posPart c - posPart e := Finsupp.filter_sub _ _ _

theorem trig_projected (c : Coeff d) : Projected (trig c) (trig (posPart c)) := by
  intro k
  simp only [trig_coeff, posPart, Finsupp.filter_apply]

theorem trig_split (j : Fin d) (c : Coeff d) (x : Torus d) :
    trig (coord j c) x + trig (negCoord j c) x = trig c x := by
  simp only [trig, coord, negCoord, Finsupp.support_filter, Finsupp.filter_apply,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases h : 0 ≤ k j
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

theorem trig_orbit (j : Fin d) (c : Coeff d) :
    HasAnalyticOrbits (Haar d) (fun x => star (trig (negCoord j c) x) * trig (coord j c) x) := by
  apply mFourier_product_analyticOrbits
  · intro k hk
    rw [negCoord, Finsupp.support_filter, Finset.mem_filter] at hk
    exact hk.2
  · intro k hk
    rw [coord, Finsupp.support_filter, Finset.mem_filter] at hk
    exact hk.2

theorem synth_dense (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (f : Lp ℂ p (Haar d)) :
    ∃ c : ℕ → Coeff d, Tendsto (fun n => synth p (c n)) atTop (𝓝 f) := by
  have h : f ∈ (Submodule.span ℂ (Set.range (mFourierLp (d := Fin d) p))).topologicalClosure := by
    rw [span_mFourierLp_closure_eq_top hp]
    trivial
  obtain ⟨a, ha, ht⟩ := mem_closure_iff_seq_limit.mp h
  choose c hc using (fun n => Finsupp.mem_span_range_iff_exists_finsupp.mp (ha n))
  refine ⟨c, ?_⟩
  simpa only [synth, Finsupp.linearCombination_apply, hc] using ht

end Riesz
