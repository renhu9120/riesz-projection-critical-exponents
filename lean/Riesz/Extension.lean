import Riesz.Polynomial

/-! Passage to all inputs, with no lower bound on the target exponent.
The operator bound and the contraction bound have separate roles. -/
noncomputable section
namespace Riesz
open MeasureTheory UnitAddTorus Filter Topology
open scoped ENNReal ComplexConjugate
attribute [local instance] fourierCircleMeasure fourierCircleProb

variable {d : ℕ} {Q : ℝ≥0∞} [Fact (1 ≤ Q)]

lemma trig_lp_norm (c : Coeff d) (Q : ℝ≥0∞) [Fact (1 ≤ Q)] :
    ‖synth Q c‖ = (eLpNorm (trig c) Q (Haar d)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (synth_ae _ _)]

lemma coeff_integrable {f : Torus d → ℂ} (hf : Integrable f (Haar d)) (k : Freq d) :
    Integrable (fun x => mFourier k x * f x) (Haar d) :=
  hf.bdd_mul (mFourier k).continuous.aestronglyMeasurable
    (Eventually.of_forall (fun x => (mFourier k).norm_coe_le_norm x))

theorem coeff_lipschitz (f g : Lp ℂ Q (Haar d)) (k : Freq d) :
    dist (mFourierCoeff f k) (mFourierCoeff g k) ≤ dist f g := by
  have hq := Fact.out (p := 1 ≤ Q)
  have hi := (Lp.memLp f).integrable hq
  have hj := (Lp.memLp g).integrable hq
  rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub f g)]
  unfold mFourierCoeff
  simp only [smul_eq_mul]
  rw [← integral_sub (coeff_integrable hi _) (coeff_integrable hj _)]
  simp_rw [← mul_sub]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one, one_mul]
  have hm := ((Lp.memLp f).sub (Lp.memLp g))
  change (∫ x, ‖(⇑f - ⇑g) x‖ ∂Haar d) ≤ _
  rw [integral_norm_eq_lintegral_enorm hm.1, ← eLpNorm_one_eq_lintegral_enorm]
  exact ENNReal.toReal_mono hm.2.ne (eLpNorm_le_eLpNorm_of_exponent_le hq hm.1)

theorem coeff_tendsto {f : ℕ → Lp ℂ Q (Haar d)} {g : Lp ℂ Q (Haar d)}
    (h : Tendsto f atTop (𝓝 g)) (k : Freq d) :
    Tendsto (fun n => mFourierCoeff (f n) k) atTop (𝓝 (mFourierCoeff g k)) := by
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => dist_nonneg) (fun _ => coeff_lipschitz _ _ k)

theorem projected_limit {c : ℕ → Coeff d} {f g : Lp ℂ Q (Haar d)}
    (hf : Tendsto (fun n => synth Q (c n)) atTop (𝓝 f))
    (hg : Tendsto (fun n => synth Q (posPart (c n))) atTop (𝓝 g)) : Projected f g := by
  intro k
  have h n : Projected (synth Q (c n)) (synth Q (posPart (c n))) := by
    intro i
    rw [coeff_congr (synth_ae _ _), coeff_congr (synth_ae _ _)]
    exact trig_projected _ _
  apply tendsto_nhds_unique (coeff_tendsto hg k)
  simp_rw [fun n => h n k]
  by_cases hk : ∀ j, 0 ≤ k j
  · simpa only [if_pos hk] using (coeff_tendsto hf k)
  · simp only [if_neg hk]
    exact tendsto_const_nhds

def PolyBound (d : ℕ) (q p K : ℝ) : Prop :=
  ∀ c : Coeff d, eLpNorm (trig (posPart c)) (ENNReal.ofReal p) (Haar d) ≤
    ENNReal.ofReal K * eLpNorm (trig c) (ENNReal.ofReal q) (Haar d)

def SameBound (d : ℕ) (q : ℝ) : Prop := ∃ K : ℝ, 0 < K ∧ PolyBound d q q K

variable {q p K : ℝ}

theorem synth_limit [Fact (1 ≤ ENNReal.ofReal q)]
    {c : ℕ → Coeff d} {f : Lp ℂ (ENNReal.ofReal q) (Haar d)}
    (hf : Tendsto (fun n => synth _ (c n)) atTop (𝓝 f)) (hs : SameBound d q) :
    ∃ g : Lp ℂ (ENNReal.ofReal q) (Haar d),
      Tendsto (fun n => synth _ (posPart (c n))) atTop (𝓝 g) := by
  obtain ⟨M,hM,hb⟩ := hs
  obtain ⟨b,_,hl,ht⟩ := cauchySeq_iff_le_tendsto_0.mp hf.cauchySeq
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_le_tendsto_0 (fun n => M * b n) ?_ (by simpa using ht.const_mul M)
  intro n m N hn hm
  apply le_trans _ (mul_le_mul_of_nonneg_left (hl n m N hn hm) hM.le)
  simp only [dist_eq_norm, ← map_sub, ← posPart_sub, trig_lp_norm]
  have hn' : eLpNorm (trig (c n - c m)) (ENNReal.ofReal q) (Haar d) ≠ ∞ := by
    rw [← eLpNorm_congr_ae (synth_ae (ENNReal.ofReal q) (c n - c m))]
    exact Lp.eLpNorm_ne_top _
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn') (hb (c n - c m))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM.le] at h

/-- The proof applies also when the output exponent is smaller than one. -/
theorem extend_bound (hq : 1 ≤ q) (hs : SameBound d q) (hc : PolyBound d q p K)
    (f : Torus d → ℂ) (hf : MemLp f (ENNReal.ofReal q) (Haar d)) :
    ∃ g : Torus d → ℂ, MemLp g (ENNReal.ofReal q) (Haar d) ∧ Projected f g ∧
      eLpNorm g (ENNReal.ofReal p) (Haar d) ≤
        ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal q) (Haar d) := by
  have hq' := ENNReal.one_le_ofReal.mpr hq
  letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨hq'⟩
  obtain ⟨c, ht⟩ := synth_dense _ ENNReal.ofReal_ne_top (hf.toLp f)
  obtain ⟨g,hg⟩ := synth_limit ht hs
  refine ⟨g,Lp.memLp _,?_,?_⟩
  · intro k
    rw [projected_limit ht hg k, coeff_congr hf.coeFn_toLp]
  let v := fun n => synth (ENNReal.ofReal q) (posPart (c n))
  have hz : ENNReal.ofReal q ≠ 0 := (zero_lt_one.trans_le hq').ne'
  have hv := tendstoInMeasure_of_tendsto_eLpNorm hz
    (fun n => (Lp.memLp (v n)).1) (Lp.memLp g).1
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' v g).mp hg)
  obtain ⟨a,ha,hlim⟩ := hv.exists_seq_tendsto_ae
  have hn : Tendsto (fun n => eLpNorm (trig (c (a n))) (ENNReal.ofReal q) (Haar d))
      atTop (𝓝 (eLpNorm f (ENNReal.ofReal q) (Haar d))) := by
    have h := ENNReal.tendsto_ofReal (ht.comp ha.tendsto_atTop).norm
    simp only [Function.comp_apply, ofReal_norm_eq_enorm, Lp.enorm_def,
      eLpNorm_congr_ae hf.coeFn_toLp] at h
    exact h.congr' (Eventually.of_forall fun n => eLpNorm_congr_ae (synth_ae (ENNReal.ofReal q) (c (a n))))
  have hkn := ENNReal.Tendsto.mul (tendsto_const_nhds (x := ENNReal.ofReal K))
    (Or.inr hf.2.ne) hn (Or.inr ENNReal.ofReal_ne_top)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun i => (Lp.memLp (v (a i))).1) g hlim).trans ?_
  rw [← hkn.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards with i
  dsimp only [v]
  rw [eLpNorm_congr_ae (synth_ae (ENNReal.ofReal q) _)]
  exact hc _

theorem extend_contract (hq : 1 ≤ q) (hs : SameBound d q) (hc : PolyBound d q p 1) :
    Contract d q p := by
  intro f hf
  simpa only [ENNReal.ofReal_one, one_mul] using extend_bound hq hs hc f hf

end Riesz
