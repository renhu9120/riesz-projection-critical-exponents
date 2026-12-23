import Riesz.Chain
import Riesz.Polynomial
import Riesz.Selection

/-! # Uniform input and output exponents on the lower side of two -/

noncomputable section
open Set MeasureTheory
namespace Riesz

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [T2Space Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type*} {d : ℕ} {r s K q C τ : ℝ}

/-- The normalized one-coordinate strong tail bound in Lemma 2.2. -/
def StrongTail (μ : Measure Ω) (q τ C : ℝ) (f u : Ω → ℂ) : Prop :=
  (∫ z in {z | τ < |‖f z‖ - 1| + ‖f z - u z‖},
    1 + ‖f z‖^q + ‖f z - u z‖^q ∂μ) ≤ C * (1 - (∫ z, ‖u z‖^(b q) ∂μ))

private theorem unif_int {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ := by
  simpa using (hf.continuousOn.integrableOn_compact (μ := μ)
    (isCompact_univ : IsCompact (Set.univ : Set Ω)))

private theorem strongTail_part {f u : Ω → ℂ} {x : Ω → ℝ}
    (hx : Continuous x) (hf : Continuous f) (hu : Continuous u)
    (hx0 : ∀ z, 0 ≤ x z)
    (hxZ : ∀ z, x z ≤ |‖f z‖ - 1| + ‖f z - u z‖)
    (hxc : ∀ z, x z ^ q ≤ 1 + ‖f z‖^q + ‖f z-u z‖^q)
    (hq : 0 < q) (ht : StrongTail μ q τ C f u) :
    (∫ z in {z | τ < x z}, x z ^ q ∂μ) ≤ C * (1 - (∫ z, ‖u z‖^(b q) ∂μ)) := by
  have hi : Integrable (fun z => x z ^ q) μ :=
    unif_int (hx.rpow_const (fun _ => Or.inr hq.le))
  have hZ : MeasurableSet {z | τ < |‖f z‖ - 1| + ‖f z - u z‖} :=
    measurableSet_lt measurable_const
      (((hf.norm.sub continuous_const).abs.add (hf.sub hu).norm).measurable)
  have hC : Integrable (fun z => 1 + ‖f z‖^q + ‖f z - u z‖^q) μ :=
    unif_int ((continuous_const.add (hf.norm.rpow_const fun _ => Or.inr hq.le)).add
      ((hf.sub hu).norm.rpow_const fun _ => Or.inr hq.le))
  apply le_trans _ ht
  have hsub : {z | τ < x z} ⊆ {z | τ < |‖f z‖ - 1| + ‖f z - u z‖} :=
    fun z hz => lt_of_lt_of_le hz (hxZ z)
  refine le_trans ?_ (setIntegral_mono_on hi.integrableOn hC.integrableOn hZ (fun z _ => hxc z))
  exact setIntegral_mono_set hi.integrableOn
    (ae_of_all _ (fun z => Real.rpow_nonneg (hx0 z) q)) (Filter.Eventually.of_forall hsub)

theorem StrongTail.input {f u : Ω → ℂ} (ht : StrongTail μ q τ C f u)
    (hf : Continuous f) (hu : Continuous u) (hq : 0 < q) :
    (∫ z in {z | τ < |‖f z‖ - 1|}, |‖f z‖ - 1|^q ∂μ) ≤
      C * (1 - (∫ z, ‖u z‖^(b q) ∂μ)) := by
  refine strongTail_part (x := fun z => |‖f z‖ - 1|)
    (hf.norm.sub continuous_const).abs hf hu (fun _ => abs_nonneg _)
    (fun _ => le_add_of_nonneg_right (norm_nonneg _)) ?_ hq ht
  intro z
  apply le_trans _ (le_add_of_nonneg_right (by positivity : 0 ≤ ‖f z - u z‖^q))
  rcases le_total ‖f z‖ 1 with h | h
  · have h1 : |‖f z‖ - 1| ≤ 1 := abs_le.mpr ⟨by linarith [norm_nonneg (f z)],by linarith⟩
    exact (Real.rpow_le_one (abs_nonneg _) h1 hq.le).trans
      (le_add_of_nonneg_right (by positivity))
  · have h1 : |‖f z‖ - 1| ≤ ‖f z‖ := abs_le.mpr ⟨by linarith,by linarith⟩
    exact (Real.rpow_le_rpow (abs_nonneg _) h1 hq.le).trans
      (le_add_of_nonneg_left (by norm_num))

theorem StrongTail.residual {f u : Ω → ℂ} (ht : StrongTail μ q τ C f u)
    (hf : Continuous f) (hu : Continuous u) (hq : 0 < q) :
    (∫ z in {z | τ < ‖f z - u z‖}, ‖f z - u z‖^q ∂μ) ≤
      C * (1 - (∫ z, ‖u z‖^(b q) ∂μ)) :=
  strongTail_part (x := fun z => ‖f z - u z‖) (hf.sub hu).norm hf hu
    (fun _ => norm_nonneg _) (fun _ => le_add_of_nonneg_left (abs_nonneg _))
    (fun _ => le_add_of_nonneg_left (by positivity)) hq ht

/-- The family index may be the coefficient vector of a trigonometric polynomial.
Only genuine one-coordinate data and a contraction in the remaining d coordinates
are included here. The upper endpoint s can satisfy a(d+1,s)=0. -/
structure UniformInputs (μ : Measure Ω) (r s K : ℝ) (f g : ι → Ω → ℂ)
    (u k : ι → Fin (d+1) → Ω → ℂ) : Prop where
  cf : ∀ c, Continuous (f c)
  cg : ∀ c, Continuous (g c)
  cu : ∀ c j, Continuous (u c j)
  ck : ∀ c j, Continuous (k c j)
  split : ∀ c z, f c z - g c z = ∑ j, k c j z
  analytic : ∀ c j, HasAnalyticOrbits μ (fun z => star (k c j z) * g c z)
  first : ∀ q ∈ Icc r s, ∀ c j,
    PowerTransport μ q K (fun z => f c z - g c z) (fun z => f c z - u c j z)
  rest : ∀ q ∈ Icc r s, ∀ c j,
    PowerTransport μ q K (fun z => f c z - u c j z) (k c j)
  deficit : ∀ q ∈ Icc r s, ∀ c, (∫ z, ‖f c z‖^q ∂μ) = 1 →
    ∀ j, 0 ≤ 1 - (∫ z, ‖u c j z‖^(b q) ∂μ)
  strong : ∀ τ : ℝ, 0 < τ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ q ∈ Icc r s, ∀ c, (∫ z, ‖f c z‖^q ∂μ) = 1 →
      ∀ j, StrongTail μ q τ C (f c) (u c j)
  remaining : ∀ t : ℝ, q₀ d < t → t < 2 → ∀ c j,
    eLpNorm (g c) (ENNReal.ofReal (a d t)) μ ≤ eLpNorm (u c j) (ENNReal.ofReal t) μ

variable {f g : ι → Ω → ℂ} {u k : ι → Fin (d+1) → Ω → ℂ}

omit [TopologicalSpace Ω] [T2Space Ω] [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
private theorem deficit_le_sum (v : Fin (d+1) → Ω → ℂ)
    (hn : ∀ j, 0 ≤ 1 - (∫ z, ‖v j z‖^(b q) ∂μ)) (j : Fin (d+1)) :
    1 - (∫ z, ‖v j z‖^(b q) ∂μ) ≤ chainDeficit μ q v :=
  Finset.single_le_sum (f := fun j => 1 - (∫ z, ‖v j z‖^(b q) ∂μ))
    (fun j _ => hn j) (Finset.mem_univ j)

theorem UniformInputs.data (h : UniformInputs μ r s K f g u k)
    {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hr : 0 < r) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ q ∈ Icc r s, ∀ c, (∫ z, ‖f c z‖^q ∂μ) = 1 →
      ChainData μ q K η σ C₁ C₂ (f c) (g c) (u c) (k c) := by
  obtain ⟨C₁,h₁,hf⟩ := h.strong η hη
  obtain ⟨C₂,h₂,hu⟩ := h.strong σ hσ
  refine ⟨C₁,C₂,h₁,h₂,?_⟩
  intro q hq c hn
  have hq0 := hr.trans_le hq.1
  have hd := deficit_le_sum (u c) (h.deficit q hq c hn)
  refine ⟨h.cf c,h.cg c,h.cu c,h.ck c,hn,h.split c,h.analytic c,h.first q hq c,
    h.rest q hq c,?_,?_⟩
  · exact ((hf q hq c hn 0).input (h.cf c) (h.cu c 0) hq0).trans
      (mul_le_mul_of_nonneg_left (hd 0) h₁)
  · intro j
    exact ((hu q hq c hn j).residual (h.cf c) (h.cu c j) hq0).trans
      (mul_le_mul_of_nonneg_left (hd j) h₂)


/-- Choosing a number ≤1 once controls both the linear and square errors. -/
private theorem uniform_small {a X : ℝ} (ha : 0 < a) (hX : 0 ≤ X) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ X*x ≤ a ∧ X*x^2 ≤ a := by
  let x := min 1 (a/(X+1))
  have hx : 0 < x := lt_min zero_lt_one (by positivity)
  have ht : x ≤ 1 := min_le_left _ _
  have hle := (le_div_iff₀ (show 0 < X+1 by positivity)).mp
    (min_le_right (1:ℝ) (a/(X+1)))
  have hl : X*x ≤ a := by change x*(X+1) ≤ a at hle; nlinarith
  exact ⟨x,hx,ht,hl,(mul_le_mul_of_nonneg_left (by nlinarith : x^2 ≤ x) hX).trans hl⟩

/-- Uniform normalized contraction, including the case a (d+1) s = 0.
Choose the quadratic margin first, then the good and exceptional cutoffs,
then obtain the tail constants, then choose q and t. -/
theorem UniformInputs.normalized (h : UniformInputs μ r s K f g u k)
    (hd : 3 ≤ d + 1) (hs : q₀ (d+1) ≤ s) (hs2 : s < 2)
    (hr : 4/3 < r) (hrs : r < s) (hK : 0 ≤ K) :
    ∃ q p : ℝ, r < q ∧ q < s ∧ a (d+1) s < p ∧ 0 < p ∧ p < q ∧
    ∀ c, (∫ z, ‖f c z‖^q ∂μ) = 1 → (∫ z, ‖g c z‖^p ∂μ) ≤ 1 := by
  obtain ⟨δ,γ,hδ,hγ,hchoice⟩ := parameter_choice hd hs hs2
  let n := d+1
  let τ := min (1/4) (quadRate γ / 144)
  have hτ : 0 < τ := lt_min (by norm_num) (div_pos (quadRate_pos hγ) (by norm_num))
  have hτ1 : τ ≤ 1/4 := min_le_left _ _
  have hτ2 : 144 * τ ≤ quadRate γ := by
    linarith only [show τ ≤ quadRate γ / 144 from min_le_right _ _]
  let η := τ / ((n:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  have hτη : ((n:ℝ)+1) * η ≤ τ :=
    le_of_eq (mul_div_cancel₀ _ (by positivity : (n:ℝ) + 1 ≠ 0))
  have hsplit : 0 ≤ chainSplit n K η := by
    have := transferGeom_pos n hη
    have := transferScale_pos η
    unfold chainSplit
    positivity
  obtain ⟨σ,hσ,hσ1,_,hsmall⟩ :=
    uniform_small (quadSigma_pos hγ (chainCross_nonneg n K)) hsplit
  obtain ⟨C₁,C₂,h₁,h₂,hdata⟩ := h.data hη hσ (by linarith : 0 < r)
  let U := chainLoss n K η C₁ C₂ γ
  let W := chainSlope δ K
  have hU : 0 ≤ U := chainLoss_nonneg hK hη h₁ h₂ hγ
  have hW : 0 ≤ W := by
    unfold W chainSlope
    have := oppConstant_pos hδ
    positivity
  obtain ⟨ε,hε,_,hε1,_⟩ := uniform_small (show 0 < quadC γ / 2 from
    div_pos (quadC_pos hγ) (by norm_num)) (show 0 ≤ U*(n*2)*W by positivity)
  obtain ⟨q,t,hq,hqs,hqr,_,ht,hbt,htb,ht0,hp,hpa,hpt,hgap⟩ :=
    hchoice (min (s-r) ε) (lt_min (by linarith) hε)
  have hrq : r < q := by linarith [lt_of_lt_of_le hqr (min_le_left _ _)]
  have hbt2 : b q ≤ 2 := by linarith
  have hgap' : U * (n * b q) * (W * (t - b q)) ≤ quadC γ / 2 := by
    rw [← mul_assoc]
    have hleft : U * (n * b q) * W ≤ U * (n * 2) * W :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbt2 (by positivity)) hU) hW
    exact (mul_le_mul hleft (htb.le.trans (min_le_right _ _))
      (sub_nonneg.mpr hbt.le) (by positivity)).trans hε1
  refine ⟨q,a d t,hrq,hqs,hpa,hp,by linarith,?_⟩
  intro c hn
  exact (hdata q ⟨hrq.le,hqs.le⟩ c hn).contraction (by omega) hγ hq.le
    (hqs.trans hs2).le hK hp hgap.le hτ1 hτ2 hη hτη hσ hσ1 hsmall h₁ h₂ hδ
    (b_gt_one hq).le hbt.le ht.le hpt.le hgap' (h.remaining t ht0 (by linarith) c)


section Polynomial
open UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem uniform_trig_smul (c : Coeff d) (a : ℝ) (ha : 0 < a) :
    trig (a • c) = a • trig c := by
  funext z
  simp only [trig, Pi.smul_apply,Finsupp.support_smul_eq ha.ne', Finsupp.smul_apply,
    Finset.smul_sum, smul_mul_assoc]

theorem uniform_trig_norm (c : Coeff d) {p : ℝ} (hp : 0 < p) :
    (∫ z, ‖trig c z‖ ^ p ∂Haar d) = (eLpNorm (trig c) (ENNReal.ofReal p) (Haar d)).toReal ^ p := by
  apply opp_moment_eq hp
  apply opp_memLp_of_moment hp (trig_cont c).measurable
  exact unif_int ((trig_cont c).norm.rpow_const fun _ => Or.inr hp.le)

theorem uniform_trig_positive {c : Coeff d} (hc : c ≠ 0) (hq : 0 < q) :
    0 < (eLpNorm (trig c) (ENNReal.ofReal q) (Haar d)).toReal := by
  have hi := opp_memLp_of_moment (μ := Haar d) hq (trig_cont c).measurable
    (unif_int ((trig_cont c).norm.rpow_const fun _ => Or.inr hq.le))
  apply ENNReal.toReal_pos _ hi.2.ne
  intro hz
  have he := (eLpNorm_eq_zero_iff hi.1 (ENNReal.ofReal_pos.mpr hq).ne').mp hz
  apply hc
  ext k
  rw [← trig_coeff c k, coeff_congr he]
  simp [mFourierCoeff]

theorem contraction_of_normalized_trig {p : ℝ} (hq : 0 < q) (hp : 0 < p)
    (hn : ∀ c : Coeff d, (∫ z, ‖trig c z‖^q ∂Haar d) = 1 →
      (∫ z, ‖trig (posPart c) z‖^p ∂Haar d) ≤ 1) (c : Coeff d) :
    eLpNorm (trig (posPart c)) (ENNReal.ofReal p) (Haar d) ≤
      eLpNorm (trig c) (ENNReal.ofReal q) (Haar d) := by
  by_cases hc : c = 0
  · subst c
    have hz : trig (0 : Coeff d) = 0 := by ext; simp [trig]
    have hz' : posPart (0 : Coeff d) = 0 := by
      ext k; simp [posPart,Finsupp.filter_apply]
    simp [hz',hz]
  let N := (eLpNorm (trig c) (ENNReal.ofReal q) (Haar d)).toReal
  have hN : 0 < N := uniform_trig_positive hc hq
  have ha := inv_pos.mpr hN
  have he : (ENNReal.ofReal ‖N⁻¹‖).toReal = N⁻¹ := by
    rw [ENNReal.toReal_ofReal (norm_nonneg _),Real.norm_eq_abs,abs_of_pos ha]
  have hh := uniform_trig_smul c _ ha
  have hq1 : (∫ z, ‖trig (N⁻¹ • c) z‖^q ∂Haar d) = 1 := by
    rw [uniform_trig_norm _ hq,hh,eLpNorm_const_smul,ENNReal.toReal_mul,← ofReal_norm_eq_enorm,
      he]
    change (N⁻¹ * N)^q = 1
    rw [inv_mul_cancel₀ hN.ne', Real.one_rpow]
  have h := hn _ hq1
  have heq : posPart (N⁻¹ • c) = N⁻¹ • posPart c := Finsupp.filter_smul
  rw [uniform_trig_norm _ hp, heq,uniform_trig_smul _ _ ha,eLpNorm_const_smul,
    ENNReal.toReal_mul,← ofReal_norm_eq_enorm,he] at h
  have hu := opp_memLp_of_moment (μ := Haar d) hp (trig_cont (posPart c)).measurable
    (unif_int ((trig_cont (posPart c)).norm.rpow_const fun _ => Or.inr hp.le))
  have hf := opp_memLp_of_moment (μ := Haar d) hq (trig_cont c).measurable
    (unif_int ((trig_cont c).norm.rpow_const fun _ => Or.inr hq.le))
  apply (ENNReal.toReal_le_toReal hu.2.ne hf.2.ne).mp
  have h1 : N⁻¹ * (eLpNorm (trig (posPart c)) (ENNReal.ofReal p) (Haar d)).toReal ≤ 1 := by
    apply (Real.rpow_le_rpow_iff (by positivity) zero_le_one hp).mp
    rw [Real.one_rpow]
    exact h
  exact (inv_mul_le_iff₀ hN).mp h1 |>.trans_eq (mul_one N)

/-- The actual finite Fourier contraction, with no normalization requirement. -/
theorem uniform_trig_contraction
    {u k : Coeff (d+1) → Fin (d+1) → Torus (d+1) → ℂ}
    (h : UniformInputs (Haar (d+1)) r s K trig (fun c => trig (posPart c)) u k)
    (hd : 3 ≤ d + 1) (hs : q₀ (d+1) ≤ s) (hs2 : s < 2)
    (hr : 4/3 < r) (hrs : r < s) (hK : 0 ≤ K) :
    ∃ q p : ℝ, r < q ∧ q < s ∧ a (d+1) s < p ∧ 0 < p ∧ p < q ∧
    ∀ c : Coeff (d+1), eLpNorm (trig (posPart c)) (ENNReal.ofReal p) (Haar (d+1)) ≤
      eLpNorm (trig c) (ENNReal.ofReal q) (Haar (d+1)) := by
  obtain ⟨q,p,hq,hqs,hpa,hp,hpq,hn⟩ := h.normalized hd hs hs2 hr hrs hK
  exact ⟨q,p,hq,hqs,hpa,hp,hpq,contraction_of_normalized_trig (by linarith : 0 < q) hp hn⟩

end Polynomial

end Riesz
