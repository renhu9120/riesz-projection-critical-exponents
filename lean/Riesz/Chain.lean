import Riesz.Transfer
import Riesz.Cancellation

/-!
# Assembly of the local contraction

The two transfer hypotheses use the same uniform norm bound K. The constants
in the final two smallness tests do not depend on the input functions.
-/

noncomputable section
open MeasureTheory Set
namespace Riesz

/-- Algebraic elimination of the coordinate deficit between the two estimates. -/
theorem combine_excess {I E D B c A C : ℝ}
    (hE : 0 ≤ E) (hB : 0 < B) (hC : 0 ≤ C) (hs : C * B * A ≤ c)
    (h1 : I ≤ -c * E + C * D) (h2 : I ≤ -D / B + A * E) : I ≤ 0 := by
  have h3 := (le_div_iff₀ hB).mp (show I - A * E ≤ -D / B by linarith)
  by_contra! h
  linarith only [mul_le_mul_of_nonneg_left h3 hC, h1,
    mul_le_mul_of_nonneg_right hs hE, h, mul_nonneg hC (mul_pos h hB).le]

def chainCross (d : ℕ) (K : ℝ) : ℝ :=
  (d : ℝ) * (2 * Real.sqrt (8 * (4*K)^2) + 8)

def chainBad (d : ℕ) (K η C₁ C₂ : ℝ) : ℝ :=
  transferGeom d η * (C₁ + d * (4*K*C₂))

def chainSplit (d : ℕ) (K η : ℝ) : ℝ :=
  transferGeom d η * d * transferScale η * 4 * K^2

def chainSlope (δ K : ℝ) : ℝ := oppConstant δ * (4*(1+4*K))

def chainLoss (d : ℕ) (K η C₁ C₂ γ : ℝ) : ℝ :=
  quadLoss γ (chainCross d K) * chainBad d K η C₁ C₂

theorem chainCross_nonneg (d : ℕ) (K : ℝ) : 0 ≤ chainCross d K := by
  unfold chainCross
  positivity

theorem chainLoss_nonneg {d : ℕ} {K η C₁ C₂ γ : ℝ} (hK : 0 ≤ K) (hη : 0 < η)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hγ : 0 < γ) :
    0 ≤ chainLoss d K η C₁ C₂ γ := by
  unfold chainLoss chainBad
  exact mul_nonneg (quadLoss_pos hγ (chainCross_nonneg d K)).le
    (mul_nonneg (transferGeom_pos d hη).le (by positivity))

theorem chain_cross_le (d : ℕ) (K : ℝ) {E M : ℝ} (hM : 0 ≤ M) :
    (d:ℝ) * (2 * Real.sqrt ((4 * ((4*K)^2 * E)) * (2*M)) + 4 * (2*M))
      ≤ chainCross d K * (Real.sqrt (E*M) + M) := by
  rw [show (4 * ((4*K)^2 * E)) * (2*M) = 8 * (4*K)^2 * (E*M) by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 8*(4*K)^2), chainCross, mul_assoc (d:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [mul_nonneg (Real.sqrt_nonneg (8*(4*K)^2)) hM,Real.sqrt_nonneg (E*M)]

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
variable {μ : Measure Ω} {f g : Ω → ℂ} {u k : Fin d → Ω → ℂ}
variable {q p t γ τ η K σ δ C₁ C₂ : ℝ}

def chainEnergy (μ : Measure Ω) (q : ℝ) (f g : Ω → ℂ) :=
  ∫ z, quadDensity q (f z) (g z) ∂μ

def chainDeficit (μ : Measure Ω) (q : ℝ) (u : Fin d → Ω → ℂ) :=
  ∑ j, (1 - (∫ z, ‖u j z‖ ^ (b q) ∂μ))

def chainSet (τ : ℝ) (f g : Ω → ℂ) (k : Fin d → Ω → ℂ) :=
  {z | transferGood τ (f z) (g z) (fun j => k j z)}

theorem chainEnergy_nonneg (μ : Measure Ω) (q : ℝ) (f g : Ω → ℂ) :
    0 ≤ chainEnergy μ q f g :=
  integral_nonneg (fun _ => quadDensity_nonneg q _ _)

theorem measurableSet_chainSet (τ : ℝ)
    (hf : Measurable f) (hg : Measurable g) (hk : ∀ j, Measurable (k j)) :
    MeasurableSet (chainSet τ f g k) := by
  have hm (v : Ω → ℂ) (hv : Measurable v) : MeasurableSet {z | |‖v z‖ - 1| ≤ τ} := by
    have h := (hv.norm.sub (show Measurable (fun _ : Ω => (1:ℝ)) from measurable_const)).norm
    simp only [Real.norm_eq_abs] at h
    exact measurableSet_le h measurable_const
  have hks : MeasurableSet {z | ∀ j, ‖k j z‖ ≤ τ} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hk j).norm measurable_const
  exact (hm f hf).inter ((hm g hg).inter
    ((measurableSet_le (hf.sub hg).norm measurable_const).inter hks))

section Compact
variable [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [T2Space Ω]
variable [IsProbabilityMeasure μ]

private theorem chain_int {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
    {v : Ω → F} (hv : Continuous v) : Integrable v μ := by
  simpa using (hv.continuousOn.integrableOn_compact (μ := μ)
    (isCompact_univ : IsCompact (Set.univ : Set Ω)))

private theorem chain_power {s : ℝ} (hf : Continuous f) (hs : 0 < s) :
    Integrable (fun z => ‖f z‖ ^ s) μ :=
  chain_int (hf.norm.rpow_const (fun _ => Or.inr hs.le))

private theorem chain_rho (hf : Continuous f) (hq : 0 < q) :
    Integrable (fun z => rho q |‖f z‖ - 1|) μ := by
  have h : Continuous (fun z => |‖f z‖ - 1|) := (hf.norm.sub continuous_const).abs
  exact chain_int ((h.pow 2).min (h.rpow_const (fun _ => Or.inr hq.le)))

private theorem chain_cost (hf : Continuous f) (hg : Continuous g)
    (hk : ∀ j, Continuous (k j)) (hq : 0 < q) :
    Integrable (fun z => transferCost q (f z) (g z) (fun j => k j z)) μ :=
  ((((integrable_const 1).add (chain_power hf hq)).add (chain_power hg hq)).add
    (chain_power (hf.sub hg) hq)).add
      (integrable_finset_sum _ (fun j _ => chain_power (hk j) hq))

/-- First-coordinate information and Lᵖ transports used by both estimates.
Here σ is the small-value cutoff and δ is the gap between t and q. -/
structure ChainData (μ : Measure Ω) (q K η σ C₁ C₂ : ℝ)
    (f g : Ω → ℂ) (u k : Fin d → Ω → ℂ) : Prop where
  cf : Continuous f
  cg : Continuous g
  cu : ∀ j, Continuous (u j)
  ck : ∀ j, Continuous (k j)
  norm : (∫ z, ‖f z‖^q ∂μ) = 1
  split : ∀ z, f z - g z = ∑ j, k j z
  analytic : ∀ j, HasAnalyticOrbits μ (fun z => star (k j z) * g z)
  first : ∀ j, PowerTransport μ q K (fun z => f z - g z) (fun z => f z - u j z)
  rest : ∀ j, PowerTransport μ q K (fun z => f z - u j z) (k j)
  tail_f : (∫ z in {z | η < |‖f z‖ - 1|}, |‖f z‖ - 1|^q ∂μ) ≤ C₁ * chainDeficit μ q u
  tail_u : ∀ j, (∫ z in {z | σ < ‖f z - u j z‖}, ‖f z - u j z‖^q ∂μ) ≤
      C₂ * chainDeficit μ q u

theorem ChainData.quadratic (h : ChainData μ q K η σ C₁ C₂ f g u k)
    (hd : 0 < d) (hγ : 0 < γ) (hq : 4/3 ≤ q) (hu : q ≤ 2) (hK : 0 ≤ K)
    (hp : 0 < p) (hgap : p + q/(q-1) ≤ 4-γ)
    (hτ : τ ≤ 1/4) (hloc : 144 * τ ≤ quadRate γ)
    (hη : 0 < η) (hτη : ((d:ℝ)+1)*η ≤ τ) (hσ : 0 < σ) (hs : σ ≤ 1)
    (hsmall : chainSplit d K η * σ^2 ≤ quadSigma γ (chainCross d K)) :
    (∫ z, J p ‖g z‖ ∂μ) ≤ -(quadC γ / 2) * chainEnergy μ q f g +
      chainLoss d K η C₁ C₂ γ * chainDeficit μ q u := by
  have hq0 : 0 < q := by linarith only [hq]
  let B := chainSet τ f g k
  let M := ∫ z in Bᶜ, transferCost q (f z) (g z) (fun j => k j z) ∂μ
  let E := chainEnergy μ q f g
  have hB : MeasurableSet B :=
    measurableSet_chainSet τ h.cf.measurable h.cg.measurable fun j => (h.ck j).measurable
  have hv : ∀ j, TransferData μ q (fun z => f z - u j z) := fun j =>
    TransferData.of_continuous hq0.le (h.cf.sub (h.cu j))
  have hk : ∀ j, TransferData μ q (k j) := fun j =>
    TransferData.of_continuous hq0.le (h.ck j)
  have hh : TransferData μ q (fun z => f z - g z) :=
    TransferData.of_continuous hq0.le (h.cf.sub h.cg)
  have hE : Integrable (fun z => quadDensity q (f z) (g z)) μ :=
    (chain_rho h.cf hq0).add hh.cost
  have hi := (chain_cost (μ := μ) h.cf h.cg h.ck hq0).integrableOn (s := Bᶜ)
  have ht : IntegrableOn (fun z => 1 + ‖g z‖^q) Bᶜ μ :=
    ((integrable_const 1).add (chain_power h.cg hq0)).integrableOn
  have hT (j : Fin d) : IntegrableOn (fun z => 2 + ‖k j z‖^q + ‖g z‖^q) Bᶜ μ :=
    (((integrable_const 2).add (hk j).iq).add (chain_power h.cg hq0)).integrableOn
  have hc := transfer_bad_controls (M := M) hq0 hB hi le_rfl hE ht hT
  obtain ⟨hM,hcost,htail,hbad⟩ := hc
  have hif : Integrable (fun z => |‖f z‖ - 1|^q) μ :=
    chain_int ((h.cf.norm.sub continuous_const).abs.rpow_const (fun _ => Or.inr hq0.le))
  have hm : M ≤ quadSigma γ (chainCross d K) * E +
      chainBad d K η C₁ C₂ * chainDeficit μ q u := by
    have hraw := transfer_bad_mass hd hq0 hu hK hη hτη hσ hs hB h.split
      (fun _ hz => hz) h.cf.measurable hif hi hE hh hv hk h.first h.rest h.tail_f h.tail_u
    exact hraw.trans (add_le_add (mul_le_mul_of_nonneg_right hsmall
      (chainEnergy_nonneg μ q f g)) le_rfl)
  have hgB (z : Ω) (hz : z ∈ B) : ‖g z‖ ≤ 2 := by
    have hx : |‖g z‖ - 1| ≤ τ := hz.2.1
    linarith [(abs_le.mp hx).2]
  have hgood (j : Fin d) :
      (∫ z in B, ‖star (k j z) * g z‖^2 ∂μ) ≤ 4 * ((4*K)^2 * E) := by
    have hkj (z : Ω) (hz : z ∈ B) : ‖k j z‖ ≤ 1 :=
      (hz.2.2.2 j).trans (by linarith)
    have hx := (chain_int (μ := μ) (((h.ck j).star.mul h.cg).norm.pow 2)).integrableOn
      (s := B)
    exact (transfer_good_product hu hB hkj hgB (hk j) hx).trans (mul_le_mul_of_nonneg_left
      (transfer_two_modular hq0 hu hK hE hh (hv j) (hk j) (h.first j) (h.rest j)).2
      (by norm_num))
  have hEn : 0 ≤ E := chainEnergy_nonneg μ q f g
  have hx := truncated_cancellation hB (by linarith : 1 ≤ q)
    (show 0 ≤ 4 * ((4*K)^2 * E) by positivity) (show 0 ≤ 2*M by positivity)
    h.ck h.cg h.split h.analytic hgood hbad
  have hgi : Integrable (fun z => J p ‖g z‖) μ :=
    ((chain_power h.cg hp).sub (integrable_const (1:ℝ))).div_const p
  have hiG : IntegrableOn (fun z => (‖g z‖-1)^2 + ‖f z-g z‖^2) B μ :=
    (chain_int (((h.cg.norm.sub continuous_const).pow 2).add ((h.cf.sub h.cg).norm.pow 2))).integrableOn
  have hiX : IntegrableOn (fun z => star (f z - g z) * g z) B μ :=
    (chain_int ((h.cf.sub h.cg).star.mul h.cg)).integrableOn
  exact quadratic_estimate hγ hq hu hp hgap hτ hloc hB (fun _ hz => hz.1) (fun _ hz => hz.2.1)
    (chain_power h.cf hq0) h.norm hgi hiG hiX ht hE hM (chainCross_nonneg d K)
    hcost htail (hx.trans (chain_cross_le d K hM)) hm


/-- Contraction on the complementary coordinates gives the opposite inequality. -/
theorem ChainData.opposite (h : ChainData μ q K η σ C₁ C₂ f g u k)
    (hd : 0 < d) (hq : 4/3 ≤ q) (hu : q ≤ 2) (hK : 0 ≤ K)
    (hδ : 0 < δ) (hb : 1 ≤ b q) (hbt : b q ≤ t) (ht : t ≤ q - δ)
    (hp : 0 < p) (hpt : p ≤ t)
    (hrest : ∀ j, eLpNorm g (ENNReal.ofReal p) μ ≤ eLpNorm (u j) (ENNReal.ofReal t) μ) :
    (∫ z, J p ‖g z‖ ∂μ) ≤ -chainDeficit μ q u / (d * b q) +
      chainSlope δ K * (t - b q) * chainEnergy μ q f g := by
  have hq0 : 0 < q := by linarith only [hq]
  have hh : TransferData μ q (fun z => f z - g z) :=
    TransferData.of_continuous hq0.le (h.cf.sub h.cg)
  have hE : Integrable (fun z => quadDensity q (f z) (g z)) μ :=
    (chain_rho h.cf hq0).add hh.cost
  have hcost (j : Fin d) := transfer_Xu hq0 hu hK hE hh
    (TransferData.of_continuous hq0.le (h.cf.sub (h.cu j))) (h.first j)
    (chain_rho (h.cu j) hq0) (chain_rho h.cf hq0)
  have ht0 := hp.trans_le hpt
  have hg := chain_power (μ := μ) h.cg hp
  have hi (j : Fin d) := chain_power (μ := μ) (h.cu j) ht0
  have hcont (j : Fin d) := opp_moment_le hp ht0
    (opp_memLp_of_moment hp h.cg.measurable hg)
    (opp_memLp_of_moment ht0 (h.cu j).measurable (hi j)) (hrest j)
  exact opposite_estimate hd u hu hδ hb hbt ht hp hpt hg hi
    (fun j => chain_power (h.cu j) (by linarith : 0 < b q))
    (fun j => chain_rho (h.cu j) hq0) hcost hcont

/-- Local improved contraction from first-coordinate tails, analytic orbits,
power transport, and complementary-coordinate eLpNorm contractions. -/
theorem ChainData.contraction (h : ChainData μ q K η σ C₁ C₂ f g u k)
    (hd : 0 < d) (hγ : 0 < γ) (hq : 4/3 ≤ q) (hu : q ≤ 2) (hK : 0 ≤ K)
    (hp : 0 < p) (hgap : p + q/(q-1) ≤ 4-γ)
    (hτ : τ ≤ 1/4) (hloc : 144 * τ ≤ quadRate γ)
    (hη : 0 < η) (hτη : ((d:ℝ)+1)*η ≤ τ) (hσ : 0 < σ) (hs : σ ≤ 1)
    (hsmall : chainSplit d K η * σ^2 ≤ quadSigma γ (chainCross d K))
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (hδ : 0 < δ) (hb : 1 ≤ b q) (hbt : b q ≤ t) (ht : t ≤ q - δ)
    (hpt : p ≤ t)
    (hslope : chainLoss d K η C₁ C₂ γ * (d * b q) *
      (chainSlope δ K * (t - b q)) ≤ quadC γ / 2)
    (hrest : ∀ j, eLpNorm g (ENNReal.ofReal p) μ ≤ eLpNorm (u j) (ENNReal.ofReal t) μ) :
    (∫ z, ‖g z‖^p ∂μ) ≤ 1 := by
  have hq' := h.quadratic hd hγ hq hu hK hp hgap hτ hloc hη hτη hσ hs hsmall
  have ho := h.opposite hd hq hu hK hδ hb hbt ht hp hpt hrest
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hb' : 0 < b q := by linarith
  have hi := combine_excess (chainEnergy_nonneg μ q f g) (mul_pos hd' hb')
    (chainLoss_nonneg hK hη h₁ h₂ hγ) hslope hq' ho
  unfold J at hi
  rw [integral_div,integral_sub (chain_power h.cg hp) (integrable_const (1:ℝ))] at hi
  simpa [sub_nonpos] using (div_le_iff₀ hp).mp hi

end Compact
end Riesz
