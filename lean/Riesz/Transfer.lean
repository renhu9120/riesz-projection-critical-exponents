import Riesz.Quadratic
import Riesz.Opposite
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Modular and exceptional-set estimates (Lemma 3.1) -/

noncomputable section
open MeasureTheory Set
namespace Riesz

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {q K δ η : ℝ} {u v : Ω → ℂ}

/-- Only the two parts of a split and their three norm estimates are needed. -/
def PowerTransport (μ : Measure Ω) (q K : ℝ) (u v : Ω → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
  ∃ a b : Ω → ℂ, (∀ᵐ z ∂μ, v z = a z + b z) ∧
    Integrable (fun z => ‖a z‖^2) μ ∧ Integrable (fun z => ‖a z‖^4) μ ∧
    Integrable (fun z => ‖b z‖^q) μ ∧
    (∫ z, ‖a z‖^2 ∂μ) ≤ K * (∫ z in {z | ‖u z‖ ≤ δ}, ‖u z‖^2 ∂μ) ∧
    (∫ z, ‖a z‖^4 ∂μ) ≤ K * (∫ z in {z | ‖u z‖ ≤ δ}, ‖u z‖^4 ∂μ) ∧
    (∫ z, ‖b z‖^q ∂μ) ≤ K * (∫ z in {z | δ < ‖u z‖}, ‖u z‖^q ∂μ)

/-- Abstract powers of a linear transfer operator, only on inputs where they exist. -/
def PowerControl (μ : Measure Ω) (p K : ℝ) (T : (Ω → ℂ) → Ω → ℂ) : Prop :=
  ∀ w : Ω → ℂ, Measurable w → Integrable (fun z => ‖w z‖^p) μ →
    Integrable (fun z => ‖T w z‖^p) μ ∧
    (∫ z, ‖T w z‖^p ∂μ) ≤ K * (∫ z, ‖w z‖^p ∂μ)


/-- A standard Lᵖ operator bound provides the power bound required in
'powerTransport_of_control'.  K may be chosen uniformly in p. -/
theorem powerControl_of_eLpNorm {T : (Ω → ℂ) → Ω → ℂ} {p L : ℝ}
    (hp : 0 < p) (hL : 0 ≤ L) (hK : L ^ p ≤ K)
    (hT : ∀ w : Ω → ℂ, Measurable w → MemLp w (ENNReal.ofReal p) μ →
      MemLp (T w) (ENNReal.ofReal p) μ ∧
      eLpNorm (T w) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal L * eLpNorm w (ENNReal.ofReal p) μ) :
    PowerControl μ p K T := by
  intro w hw hi
  have hmem := opp_memLp_of_moment hp hw hi
  obtain ⟨hv,hb⟩ := hT w hw hmem
  refine ⟨opp_moment_of_memLp hp hv, ?_⟩
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem.2.ne) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL] at h
  rw [opp_moment_eq hp hv, opp_moment_eq hp hmem]
  apply (Real.rpow_le_rpow ENNReal.toReal_nonneg h hp.le).trans
  rw [Real.mul_rpow hL ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_right hK (by positivity)

theorem powerTransport_of_control {T : (Ω → ℂ) → Ω → ℂ}
    (hq : 0 < q) (hu : Measurable u)
    (hi2 : Integrable (fun z => ‖u z‖^2) μ)
    (hi4 : Integrable (fun z => ‖u z‖^4) μ)
    (hiq : Integrable (fun z => ‖u z‖^q) μ)
    (hadd : ∀ S : Set Ω, MeasurableSet S →
      ∀ᵐ z ∂μ, v z = T (S.indicator u) z + T (Sᶜ.indicator u) z)
    (h2 : PowerControl μ 2 K T) (h4 : PowerControl μ 4 K T)
    (hqt : PowerControl μ q K T) : PowerTransport μ q K u v := by
  intro δ _ _
  let S := {z | ‖u z‖ ≤ δ}
  have hS : MeasurableSet S := measurableSet_le hu.norm measurable_const
  have he : Sᶜ = {z | δ < ‖u z‖} := by ext z; simp [S]
  have hz (s : Set Ω) (p : ℝ) (hp : p ≠ 0) :
      (fun z => ‖s.indicator u z‖ ^ p) = s.indicator (fun z => ‖u z‖ ^ p) := by
    ext z
    by_cases h : z ∈ s <;> simp [Set.indicator,h,Real.zero_rpow hp]
  have h2i : Integrable (fun z => ‖S.indicator u z‖ ^ (2:ℝ)) μ := by
    rw [hz S 2 (by norm_num)]
    simpa only [Real.rpow_two] using hi2.indicator hS
  have h4i : Integrable (fun z => ‖S.indicator u z‖ ^ (4:ℝ)) μ := by
    rw [hz S 4 (by norm_num)]
    simpa only [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast] using hi4.indicator hS
  have hqi : Integrable (fun z => ‖Sᶜ.indicator u z‖ ^ q) μ := by
    rw [hz Sᶜ q hq.ne']
    exact hiq.indicator hS.compl
  obtain ⟨a₂,m₂⟩ := h2 _ (hu.indicator hS) h2i
  obtain ⟨a₄,m₄⟩ := h4 _ (hu.indicator hS) h4i
  obtain ⟨bq,mq⟩ := hqt _ (hu.indicator hS.compl) hqi
  rw [hz S 2 (by norm_num), integral_indicator hS] at m₂
  rw [hz S 4 (by norm_num), integral_indicator hS] at m₄
  rw [hz Sᶜ q hq.ne', integral_indicator hS.compl] at mq

  have h4pow (x : ℝ) : x ^ (4:ℝ) = x ^ (4:ℕ) := by
    exact_mod_cast Real.rpow_natCast x 4
  simp only [Real.rpow_two] at a₂ m₂
  simp only [h4pow] at a₄ m₄
  refine ⟨_,_,hadd S hS,a₂,a₄,bq,m₂,m₄,?_⟩
  rw [← he]
  exact mq

theorem transfer_rho_nonneg (q : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rho q x :=
  le_min (sq_nonneg _) (Real.rpow_nonneg hx _)

theorem transfer_small (hq : q ≤ 2) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    rho q x = x^2 := by
  unfold rho
  apply min_eq_left
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge_of_imp hx hx1 hq (by intro _ h; norm_num at h)

theorem transfer_large (hq : q ≤ 2) {x : ℝ} (hx : 1 ≤ x) :
    rho q x = x^q := by
  unfold rho
  apply min_eq_right
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le hx hq

private theorem transfer_power_le {x y c : ℝ} (hq : 0 < q) (hu : q ≤ 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 1 ≤ c) (h : x ≤ c*y) :
    x^q ≤ c^2 * y^q := by
  apply (Real.rpow_le_rpow hx h hq.le).trans
  rw [Real.mul_rpow (by linarith : 0 ≤ c) hy, ← Real.rpow_two c]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hc hu)
    (Real.rpow_nonneg hy _)

theorem transfer_mod_point (hq : 0 < q) (hu : q ≤ 2) (a b : ℂ) :
    rho q ‖a+b‖ ≤ 4 * (‖a‖^2 + ‖b‖^q) := by
  have h := norm_add_le a b
  rcases le_total ‖a‖ ‖b‖ with ha | ha
  · have h1 := transfer_power_le hq hu (norm_nonneg (a+b)) (norm_nonneg b)
      (show (1:ℝ) ≤ 2 by norm_num) (by linarith)
    exact (min_le_right _ _).trans (by linarith only [h1, sq_nonneg ‖a‖])
  · have h1 : ‖a+b‖ ≤ 2*‖a‖ := by linarith
    exact (min_le_left _ _).trans (by
      nlinarith [norm_nonneg (a+b), Real.rpow_nonneg (norm_nonneg b) q])

theorem PowerTransport.modular (h : PowerTransport μ q K u v)
    (hq : 0 < q) (hu : q ≤ 2) (hK : 0 ≤ K)
    (hm : Measurable u) (h2 : Integrable (fun z => ‖u z‖^2) μ)
    (hbig : Integrable (fun z => ‖u z‖^q) μ)
    (hρu : Integrable (fun z => rho q ‖u z‖) μ)
    (hρv : Integrable (fun z => rho q ‖v z‖) μ) :
    (∫ z, rho q ‖v z‖ ∂μ) ≤ 4*K * (∫ z, rho q ‖u z‖ ∂μ) := by
  obtain ⟨a,b,hab,ha,_,hb,ha',_,hb'⟩ := h 1 zero_lt_one le_rfl
  have hs : MeasurableSet {z | ‖u z‖ ≤ 1} := measurableSet_le hm.norm measurable_const
  have hg : MeasurableSet {z | 1 < ‖u z‖} := measurableSet_lt measurable_const hm.norm
  have h1 := setIntegral_mono_on h2.integrableOn hρu.integrableOn hs
    (fun z hz => (transfer_small hu (norm_nonneg (u z)) hz).ge)
  have h2' := setIntegral_mono_on hbig.integrableOn hρu.integrableOn hg
    (fun z hz => (transfer_large hu (le_of_lt hz)).ge)
  have hs' : {z | 1 < ‖u z‖} = {z | ‖u z‖ ≤ 1}ᶜ := by ext; simp
  have h3 := add_le_add h1 h2'
  rw [hs', integral_add_compl hs hρu] at h3
  have hi : Integrable (fun z => ‖a z‖^2 + ‖b z‖^q) μ := ha.add hb
  have h4 := integral_mono_ae hρv (hi.const_mul 4)
    (hab.mono fun z hz => by
      change rho q ‖v z‖ ≤ 4 * (‖a z‖^2 + ‖b z‖^q)
      rw [hz]
      exact transfer_mod_point hq hu _ _)
  rw [integral_const_mul, integral_add ha hb] at h4
  rw [← hs'] at h3
  linarith only [h4,ha',hb',mul_le_mul_of_nonneg_left h3 hK]

def transferScale (η : ℝ) : ℝ := 16 * (1 + (η^4)⁻¹)

theorem transferScale_pos (η : ℝ) : 0 < transferScale η := by
  unfold transferScale
  positivity

theorem transfer_tail_point (hq : 0 < q) (hu : q ≤ 2) (hη : 0 < η) (a b : ℂ)
    (h : η < ‖a+b‖) :
    ‖a+b‖^q ≤ transferScale η * ‖a‖^4 + 4 * ‖b‖^q := by
  have hn := norm_add_le a b
  rcases le_total ‖a‖ ‖b‖ with hh | hh
  · have hc := transfer_power_le hq hu (norm_nonneg (a+b)) (norm_nonneg b)
      (show (1:ℝ) ≤ 2 by norm_num) (by linarith)
    linarith only [hc,mul_nonneg (transferScale_pos η).le (show 0 ≤ ‖a‖^4 by positivity)]
  have h1 : ‖a+b‖ ≤ 2 * ‖a‖ := by linarith
  have h2 : ‖a+b‖^4 ≤ 16 * ‖a‖^4 := by
    have hc := pow_le_pow_left₀ (norm_nonneg _) h1 4
    rw [mul_pow] at hc
    norm_num at hc
    exact hc
  have ha : ‖a+b‖^q ≤ transferScale η * ‖a‖^4 := by
    unfold transferScale
    rcases le_total ‖a+b‖ 1 with h0 | h0
    · have hz := pow_le_pow_left₀ hη.le h.le 4
      have hc := mul_le_mul_of_nonneg_left (hz.trans h2) (inv_nonneg.mpr
        (show 0 ≤ η^4 by positivity))
      rw [inv_mul_cancel₀ (by positivity : η^4 ≠ 0)] at hc
      linarith only [hc, Real.rpow_le_one (norm_nonneg _) h0 hq.le,
        show 0 ≤ ‖a‖^4 by positivity]
    · have hx := Real.rpow_le_rpow_of_exponent_le h0 hu
      rw [Real.rpow_two] at hx
      have h4 : ‖a+b‖^2 ≤ ‖a+b‖^4 := pow_le_pow_right₀ h0 (by norm_num)
      linarith only [hx,h4,h2,
        show 0 ≤ (η^4)⁻¹ * ‖a‖^4 by positivity]
  exact ha.trans (le_add_of_nonneg_right (by positivity))

theorem PowerTransport.tail (h : PowerTransport μ q K u v)
    (hq : 0 < q) (hu : q ≤ 2) (hK : 0 ≤ K) (hη : 0 < η)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hm : Measurable u) (hmv : Measurable v)
    (h4 : Integrable (fun z => ‖u z‖^4) μ)
    (hρ : Integrable (fun z => rho q ‖u z‖) μ)
    (hv : Integrable (fun z => ‖v z‖^q) μ) :
    (∫ z in {z | η < ‖v z‖}, ‖v z‖^q ∂μ) ≤
      transferScale η * K * δ^2 * (∫ z, rho q ‖u z‖ ∂μ) +
      4*K * (∫ z in {z | δ < ‖u z‖}, ‖u z‖^q ∂μ) := by
  obtain ⟨a,b,hab,_,ha,hb,_,ha',hb'⟩ := h δ hδ hd
  have hs : MeasurableSet {z | ‖u z‖ ≤ δ} := measurableSet_le hm.norm measurable_const
  have hs' : MeasurableSet {z | η < ‖v z‖} := measurableSet_lt measurable_const hmv.norm
  have h1 := setIntegral_mono_on h4.integrableOn (hρ.const_mul (δ^2)).integrableOn hs
    (fun z hz => by
      change ‖u z‖ ≤ δ at hz
      rw [transfer_small hu (norm_nonneg _) (hz.trans hd)]
      nlinarith only [mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg ‖u z‖)])
  have h2 := setIntegral_le_integral (hρ.const_mul (δ^2))
    (s := {z | ‖u z‖ ≤ δ}) (ae_of_all _ (fun z =>
      mul_nonneg (sq_nonneg _) (transfer_rho_nonneg q (norm_nonneg (u z)))))
  conv_rhs at h2 => rw [integral_const_mul]
  have h3 := ha'.trans (mul_le_mul_of_nonneg_left (h1.trans h2) hK)
  have ht : Integrable (fun z => transferScale η * ‖a z‖^4 + 4 * ‖b z‖^q) μ :=
    (ha.const_mul _).add (hb.const_mul _)
  have h4' := setIntegral_mono_on_ae hv.integrableOn ht.integrableOn hs'
    (hab.mono fun z hz hzz => by
      change η < ‖v z‖ at hzz
      rw [hz] at hzz ⊢
      exact transfer_tail_point hq hu hη _ _ hzz)
  have h5 := setIntegral_le_integral ht (s := {z | η < ‖v z‖})
    (ae_of_all _ fun z => add_nonneg
      (mul_nonneg (transferScale_pos η).le (by positivity)) (by positivity))
  have h6 := h4'.trans h5
  rw [integral_add (ha.const_mul _) (hb.const_mul _), integral_const_mul,
    integral_const_mul] at h6
  linarith only [h6, hb', mul_le_mul_of_nonneg_left h3 (transferScale_pos η).le]

section Geometry
variable {d : ℕ} {τ : ℝ}

/-- The manuscript's integrand on the exceptional set. -/
def transferCost (q : ℝ) (f g : ℂ) (k : Fin d → ℂ) : ℝ :=
  1 + ‖f‖^q + ‖g‖^q + ‖f-g‖^q + ∑ j, ‖k j‖^q

def transferGood (τ : ℝ) (f g : ℂ) (k : Fin d → ℂ) : Prop :=
  |‖f‖ - 1| ≤ τ ∧ |‖g‖ - 1| ≤ τ ∧ ‖f-g‖ ≤ τ ∧ ∀ j, ‖k j‖ ≤ τ

def transferGeom (d : ℕ) (η : ℝ) : ℝ :=
  ((d:ℝ) + 4) * ((d:ℝ) + 1 + η⁻¹)^2

theorem transferGeom_pos (d : ℕ) (hη : 0 < η) : 0 < transferGeom d η := by
  unfold transferGeom
  positivity

private theorem transfer_max {f g : ℂ} {k : Fin d → ℂ} (hd : 0 < d)
    (hτη : ((d:ℝ) + 1)*η ≤ τ)
    (hs : f-g = ∑ j, k j) (hb : ¬ transferGood τ f g k) :
    ∃ Y : ℝ, η < Y ∧ (Y = |‖f‖ - 1| ∨ ∃ j, Y = ‖k j‖) ∧
      |‖f‖ - 1| ≤ Y ∧ (∀ j, ‖k j‖ ≤ Y) ∧ ‖f-g‖ ≤ d * Y := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖k j‖)
    ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  let Y := max |‖f‖ - 1| ‖k j‖
  have hf : |‖f‖ - 1| ≤ Y := le_max_left _ _
  have hn := (abs_nonneg _).trans hf
  have hk (l : Fin d) : ‖k l‖ ≤ Y := (hj l (Finset.mem_univ _)).trans (le_max_right _ _)
  have hx : ‖f-g‖ ≤ d*Y := by
    rw [hs]
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hk i
  refine ⟨Y,?_,?_,hf,hk,hx⟩
  · by_contra! h
    have ht : (d:ℝ) * Y + Y ≤ τ := by
      nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) d)]
    have hgt : |‖g‖ - 1| ≤ ‖f-g‖ + |‖f‖ - 1| := by
      have h1 := abs_norm_sub_norm_le g f
      rw [norm_sub_rev] at h1
      exact (abs_sub_le _ ‖f‖ _).trans (add_le_add h1 le_rfl)
    have hdY : 0 ≤ (d:ℝ)*Y := by positivity
    exact hb ⟨by linarith,by linarith,by linarith, fun l => (hk l).trans (by linarith)⟩
  · rcases le_total |‖f‖-1| ‖k j‖ with h | h
    · exact Or.inr ⟨j,max_eq_right h⟩
    · exact Or.inl (max_eq_left h)

private theorem transfer_geom_point {f g : ℂ} {k : Fin d → ℂ} (hd : 0 < d)
    (hq : 0 < q) (hu : q ≤ 2) (hη : 0 < η) (hτη : ((d:ℝ)+1)*η ≤ τ)
    (hs : f-g = ∑ j, k j) (hb : ¬ transferGood τ f g k) :
    transferCost q f g k ≤ transferGeom d η *
      ((if η < |‖f‖ - 1| then |‖f‖ - 1|^q else 0) +
        ∑ j, if η < ‖k j‖ then ‖k j‖ ^ q else 0) := by
  obtain ⟨Y,hY,he,hf,hk,hx⟩ := transfer_max hd hτη hs hb
  have hy := hη.trans hY
  have hs0 (j : Fin d) : 0 ≤ if η < ‖k j‖ then ‖k j‖ ^ q else 0 := by
    split <;> positivity
  have hmax : Y^q ≤ (if η < |‖f‖ - 1| then |‖f‖ - 1|^q else 0) +
      ∑ j, if η < ‖k j‖ then ‖k j‖ ^ q else 0 := by
    rcases he with h | ⟨j,h⟩
    · rw [h] at hY ⊢
      rw [if_pos hY]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hs0 i)
    · have h1 := Finset.single_le_sum (s := Finset.univ)
        (f := fun i => if η < ‖k i‖ then ‖k i‖ ^ q else 0)
        (fun i _ => hs0 i) (Finset.mem_univ j)
      rw [h] at hY ⊢
      simp only [if_pos hY] at h1
      exact h1.trans (le_add_of_nonneg_left (by split <;> positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left hmax (transferGeom_pos d hη).le)
  let c := (d:ℝ) + 1 + η⁻¹
  have hc : 1 ≤ c := by unfold c; linarith [Nat.cast_nonneg (α:=ℝ) d, inv_pos.mpr hη]
  have hdY := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hy.le
  have hcy : 1 + Y + d*Y ≤ c*Y := by
    have h1 := mul_le_mul_of_nonneg_left hY.le (inv_nonneg.mpr hη.le)
    rw [inv_mul_cancel₀ hη.ne'] at h1
    unfold c
    linarith
  have hconst : 1 ≤ c^2 * Y^q := by
    simpa using transfer_power_le hq hu (show (0:ℝ) ≤ 1 by norm_num) hy.le hc (by linarith)
  have hff := transfer_power_le hq hu (norm_nonneg f) hy.le hc
    (by linarith [(abs_le.mp hf).2])
  have hgg := transfer_power_le hq hu (norm_nonneg g) hy.le hc
    (by linarith [(abs_le.mp hf).2, (abs_le.mp (abs_norm_sub_norm_le f g)).1])
  have hhh := transfer_power_le hq hu (norm_nonneg (f-g)) hy.le hc (by linarith)
  have hsum : (∑ j, ‖k j‖^q) ≤ d * (c^2 * Y^q) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      transfer_power_le hq hu (norm_nonneg (k i)) hy.le hc (by linarith [hk i])
  change 1 + ‖f‖^q + ‖g‖^q + ‖f-g‖^q + ∑ j, ‖k j‖^q ≤ ((d:ℝ)+4)*c^2*Y^q
  linarith only [hconst,hff,hgg,hhh,hsum]

/-- The pointwise modular reduction does not need a smallness assumption. -/
theorem transfer_density_bound (q : ℝ) (hq : 0 < q) (f g : ℂ) (k : Fin d → ℂ) :
    quadDensity q f g ≤ transferCost q f g k ∧
    1 + ‖g‖^q ≤ transferCost q f g k := by
  have hf : |‖f‖ - 1|^q ≤ 1 + ‖f‖^q := by
    rcases le_total ‖f‖ 1 with h | h
    · have h1 : |‖f‖ - 1| ≤ 1 := abs_le.mpr ⟨by linarith [norm_nonneg f],by linarith⟩
      exact (Real.rpow_le_one (abs_nonneg _) h1 hq.le).trans
        (le_add_of_nonneg_right (by positivity))
    · have h1 : |‖f‖ - 1| ≤ ‖f‖ := abs_le.mpr ⟨by linarith,by linarith⟩
      exact (Real.rpow_le_rpow (abs_nonneg _) h1 hq.le).trans
        (le_add_of_nonneg_left (by norm_num))
  have hn : 0 ≤ ∑ j, ‖k j‖^q := Finset.sum_nonneg fun _ _ => by positivity
  unfold transferCost quadDensity rho
  constructor
  · refine (add_le_add (min_le_right _ _) (min_le_right _ _)).trans ?_
    linarith [Real.rpow_nonneg (norm_nonneg g) q]
  · linarith [Real.rpow_nonneg (norm_nonneg f) q,Real.rpow_nonneg (norm_nonneg (f-g)) q]

end Geometry

section Global
variable {d : ℕ} {τ : ℝ} {B : Set Ω}
  {f g : Ω → ℂ} {k : Fin d → Ω → ℂ}

theorem transfer_bad_reduce (hd : 0 < d)
    (hq : 0 < q) (hu : q ≤ 2) (hη : 0 < η) (hτη : ((d:ℝ)+1)*η ≤ τ)
    (hB : MeasurableSet B)
    (hs : ∀ z, f z - g z = ∑ j, k j z)
    (hb : ∀ z, transferGood τ (f z) (g z) (fun j => k j z) → z ∈ B)
    (hf : Measurable f) (hk : ∀ j, Measurable (k j))
    (hif : Integrable (fun z => |‖f z‖ - 1|^q) μ)
    (hik : ∀ j, Integrable (fun z => ‖k j z‖^q) μ)
    (hi : IntegrableOn (fun z => transferCost q (f z) (g z) (fun j => k j z)) Bᶜ μ) :
    (∫ z in Bᶜ, transferCost q (f z) (g z) (fun j => k j z) ∂μ) ≤
    transferGeom d η * ((∫ z in {z | η < |‖f z‖ - 1|}, |‖f z‖ - 1|^q ∂μ) +
      ∑ j, ∫ z in {z | η < ‖k j z‖}, ‖k j z‖^q ∂μ) := by
  let A := {z | η < |‖f z‖ - 1|}
  let S := fun j => {z | η < ‖k j z‖}
  let U := A.indicator (fun z => |‖f z‖ - 1|^q)
  let V := fun j => (S j).indicator (fun z => ‖k j z‖^q)
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (by
      simpa only [Real.norm_eq_abs] using (hf.norm.sub (show Measurable (fun _ : Ω => (1:ℝ)) from measurable_const)).norm)
  have hS (j) : MeasurableSet (S j) := measurableSet_lt measurable_const (hk j).norm
  have hU : Integrable U μ := hif.indicator hA
  have hV (j) : Integrable (V j) μ := (hik j).indicator (hS j)
  have hsum : Integrable (fun z => ∑ j, V j z) μ :=
    integrable_finset_sum _ (fun j _ => hV j)
  have htotal : Integrable (fun z => transferGeom d η * (U z + ∑ j, V j z)) μ :=
    (hU.add hsum).const_mul _
  have hm := setIntegral_mono_on hi htotal.integrableOn hB.compl (fun z hz => by
    have h := transfer_geom_point (k := fun j => k j z) hd hq hu hη hτη (hs z)
      (fun h => hz (hb z h))
    simpa only [U,V,A,S,Set.indicator,mem_setOf_eq] using h)
  have hnn (z : Ω) : 0 ≤ transferGeom d η * (U z + ∑ j, V j z) := by
    apply mul_nonneg (transferGeom_pos _ hη).le
    refine add_nonneg ?_ (Finset.sum_nonneg fun j _ => ?_)
    · unfold U Set.indicator
      split <;> positivity
    · unfold V Set.indicator
      split <;> positivity
  have h := hm.trans (setIntegral_le_integral htotal (ae_of_all _ hnn))
  rw [integral_const_mul,integral_add hU hsum,integral_finset_sum _ (fun j _ => hV j)] at h
  have he (j) : (∫ z, V j z ∂μ) = ∫ z in S j, ‖k j z‖^q ∂μ := integral_indicator (hS j)
  simp_rw [he] at h
  unfold U at h
  rw [integral_indicator hA] at h
  exact h

/-- Integrability hypotheses are separate from the operator's power estimates. -/
structure TransferData (μ : Measure Ω) (q : ℝ) (v : Ω → ℂ) : Prop where
  meas : Measurable v
  i2 : Integrable (fun z => ‖v z‖^2) μ
  i4 : Integrable (fun z => ‖v z‖^4) μ
  iq : Integrable (fun z => ‖v z‖^q) μ
  cost : Integrable (fun z => rho q ‖v z‖) μ

theorem transfer_energy_first (hE : Integrable (fun z => quadDensity q (f z) (g z)) μ)
    (hρ : Integrable (fun z => rho q ‖f z - g z‖) μ) :
    (∫ z, rho q ‖f z - g z‖ ∂μ) ≤ ∫ z, quadDensity q (f z) (g z) ∂μ :=
  integral_mono hρ hE (fun _ => le_add_of_nonneg_left (transfer_rho_nonneg _ (abs_nonneg _)))

theorem transfer_two_modular {v u : Ω → ℂ}
    (hq : 0 < q) (hu : q ≤ 2) (hK : 0 ≤ K)
    (hE : Integrable (fun z => quadDensity q (f z) (g z)) μ)
    (hh : TransferData μ q (fun z => f z - g z))
    (hv : TransferData μ q v) (hw : TransferData μ q u)
    (h₁ : PowerTransport μ q K (fun z => f z - g z) v)
    (h₂ : PowerTransport μ q K v u) :
    (∫ z, rho q ‖v z‖ ∂μ) ≤ 4*K * (∫ z, quadDensity q (f z) (g z) ∂μ) ∧
    (∫ z, rho q ‖u z‖ ∂μ) ≤ (4*K)^2 * (∫ z, quadDensity q (f z) (g z) ∂μ) := by
  have h1 := (h₁.modular hq hu hK hh.meas hh.i2 hh.iq hh.cost hv.cost).trans
    (mul_le_mul_of_nonneg_left (transfer_energy_first hE hh.cost) (by positivity))
  refine ⟨h1,?_⟩
  rw [sq,mul_assoc]
  exact (h₂.modular hq hu hK hv.meas hv.i2 hv.iq hv.cost hw.cost).trans
    (mul_le_mul_of_nonneg_left h1 (by positivity))

/-- Quantitative form of the tail reduction. The displayed coefficient of the
energy is proportional to δ² for fixed d, K and η. -/
theorem transfer_bad_mass {v : Fin d → Ω → ℂ} {C₁ C₂ D : ℝ}
    (hd : 0 < d) (hq : 0 < q) (hu : q ≤ 2) (hK : 0 ≤ K)
    (hη : 0 < η) (hτη : ((d:ℝ)+1)*η ≤ τ) (hδ : 0 < δ) (hd' : δ ≤ 1)
    (hB : MeasurableSet B)
    (hs : ∀ z, f z - g z = ∑ j, k j z)
    (hb : ∀ z, transferGood τ (f z) (g z) (fun j => k j z) → z ∈ B)
    (hf : Measurable f) (hif : Integrable (fun z => |‖f z‖ - 1|^q) μ)
    (hi : IntegrableOn (fun z => transferCost q (f z) (g z) (fun j => k j z)) Bᶜ μ)
    (hE : Integrable (fun z => quadDensity q (f z) (g z)) μ)
    (hh : TransferData μ q (fun z => f z - g z))
    (hv : ∀ j, TransferData μ q (v j)) (hk : ∀ j, TransferData μ q (k j))
    (h₁ : ∀ j, PowerTransport μ q K (fun z => f z - g z) (v j))
    (h₂ : ∀ j, PowerTransport μ q K (v j) (k j))
    (htf : (∫ z in {z | η < |‖f z‖ - 1|}, |‖f z‖ - 1|^q ∂μ) ≤ C₁ * D)
    (htv : ∀ j, (∫ z in {z | δ < ‖v j z‖}, ‖v j z‖^q ∂μ) ≤ C₂ * D) :
    (∫ z in Bᶜ, transferCost q (f z) (g z) (fun j => k j z) ∂μ) ≤
    (transferGeom d η * d * transferScale η * 4 * K^2) * δ^2 *
      (∫ z, quadDensity q (f z) (g z) ∂μ) +
    (transferGeom d η * (C₁ + d * (4*K*C₂))) * D := by
  let E := ∫ z, quadDensity q (f z) (g z) ∂μ
  have hj (j : Fin d) : (∫ z in {z | η < ‖k j z‖}, ‖k j z‖^q ∂μ) ≤
      transferScale η * K * δ^2 * (4*K*E) + 4*K * (C₂*D) := by
    have h3 := (transfer_two_modular hq hu hK hE hh (hv j) (hk j) (h₁ j) (h₂ j)).1
    apply ((h₂ j).tail hq hu hK hη hδ hd' (hv j).meas (hk j).meas (hv j).i4
      (hv j).cost (hk j).iq).trans
    have := transferScale_pos η
    exact add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity))
      (mul_le_mul_of_nonneg_left (htv j) (by positivity))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  apply (transfer_bad_reduce hd hq hu hη hτη hB hs hb hf (fun j => (hk j).meas)
    hif (fun j => (hk j).iq) hi).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add htf hsum) (transferGeom_pos d hη).le).trans
    (by unfold E; exact le_of_eq (by ring))


private theorem transfer_rho_dilation {x y : ℝ} (hq : 0 < q) (hu : q ≤ 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ 2*y) : rho q x ≤ 4 * rho q y := by
  unfold rho
  rcases le_total (y^2) (y^q) with h' | h'
  · rw [min_eq_left h']
    exact (min_le_left _ _).trans (by nlinarith)
  · rw [min_eq_right h']
    exact (min_le_right _ _).trans (by
      simpa only [show (2:ℝ)^2 = 4 by norm_num] using transfer_power_le hq hu hx hy (show (1:ℝ) ≤ 2 by norm_num) h)

theorem transfer_rho_deviation (hq : 0 < q) (hu : q ≤ 2) (x y : ℂ) :
    rho q |‖y‖ - 1| ≤ 4 * (rho q |‖x‖ - 1| + rho q ‖x-y‖) := by
  have h1 := abs_norm_sub_norm_le y x
  rw [norm_sub_rev] at h1
  have h2 := abs_sub_le ‖y‖ ‖x‖ 1
  rcases le_total |‖x‖-1| ‖x-y‖ with h | h
  · apply (transfer_rho_dilation hq hu (abs_nonneg (‖y‖ - 1))
      (norm_nonneg (x-y)) (by linarith)).trans
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (transfer_rho_nonneg q (abs_nonneg _))) (by norm_num)
  · apply (transfer_rho_dilation hq hu (abs_nonneg (‖y‖ - 1))
      (abs_nonneg (‖x‖ - 1)) (by linarith)).trans
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (transfer_rho_nonneg q (norm_nonneg _))) (by norm_num)

theorem transfer_Xg (hq : 0 < q) (hu : q ≤ 2)
    (hE : Integrable (fun z => quadDensity q (f z) (g z)) μ)
    (hg : Integrable (fun z => rho q |‖g z‖-1|) μ) :
    (∫ z, rho q |‖g z‖-1| ∂μ) ≤ 4 * (∫ z, quadDensity q (f z) (g z) ∂μ) := by
  rw [← integral_const_mul]
  exact integral_mono hg (hE.const_mul _) (fun z => transfer_rho_deviation hq hu _ _)

theorem transfer_Xu (hq : 0 < q) (hu : q ≤ 2) (hK : 0 ≤ K)
    (hE : Integrable (fun z => quadDensity q (f z) (g z)) μ)
    (hh : TransferData μ q (fun z => f z - g z))
    (hv : TransferData μ q (fun z => f z - u z))
    (h₁ : PowerTransport μ q K (fun z => f z - g z) (fun z => f z - u z))
    (hxu : Integrable (fun z => rho q |‖u z‖ - 1|) μ)
    (hxf : Integrable (fun z => rho q |‖f z‖ - 1|) μ) :
    (∫ z, rho q |‖u z‖ - 1| ∂μ) ≤
      (4 * (1 + 4*K)) * (∫ z, quadDensity q (f z) (g z) ∂μ) := by
  have h1 := (h₁.modular hq hu hK hh.meas hh.i2 hh.iq hh.cost hv.cost).trans
    (mul_le_mul_of_nonneg_left (transfer_energy_first hE hh.cost) (by positivity))
  have h2 := integral_mono hxf hE
    (fun z => le_add_of_nonneg_right (transfer_rho_nonneg q (norm_nonneg (f z-g z))))
  have hi : Integrable (fun z => quadDensity q (f z) (u z)) μ := hxf.add hv.cost
  have h3 := transfer_Xg hq hu hi hxu
  unfold quadDensity at h3
  rw [integral_add hxf hv.cost] at h3
  linarith only [h1,h2,h3]

/-- The cost on the exceptional set dominates all scalar and product tails
needed for the integrated local estimate and the cross-term estimate. -/
theorem transfer_bad_controls {M : ℝ} (hq : 0 < q)
    (hB : MeasurableSet B)
    (hi : IntegrableOn (fun z => transferCost q (f z) (g z) (fun j => k j z)) Bᶜ μ)
    (hM : (∫ z in Bᶜ, transferCost q (f z) (g z) (fun j => k j z) ∂μ) ≤ M)
    (hE : Integrable (fun z => quadDensity q (f z) (g z)) μ)
    (hT : IntegrableOn (fun z => 1 + ‖g z‖^q) Bᶜ μ)
    (hS : ∀ j, IntegrableOn (fun z => 2 + ‖k j z‖^q + ‖g z‖^q) Bᶜ μ) :
    0 ≤ M ∧ (∫ z in Bᶜ, 1 + ‖g z‖^q ∂μ) ≤ M ∧
    (∫ z in Bᶜ, quadDensity q (f z) (g z) ∂μ) ≤ M ∧
    ∀ j, (∫ z in Bᶜ, 2 + ‖k j z‖^q + ‖g z‖^q ∂μ) ≤ 2*M := by
  have ht := (setIntegral_mono_on hT hi hB.compl fun z _ =>
    (transfer_density_bound q hq (f z) (g z) (fun j => k j z)).2).trans hM
  refine ⟨le_trans (integral_nonneg (fun _ => by positivity)) ht, ht, ?_, ?_⟩
  · exact (setIntegral_mono_on hE.integrableOn hi hB.compl fun z _ =>
      (transfer_density_bound q hq (f z) (g z) (fun j => k j z)).1).trans hM
  intro j
  apply le_trans _ (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 2))
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hS j) (hi.const_mul _) hB.compl
  intro z _
  have h := Finset.single_le_sum (f := fun i => ‖k i z‖^q)
    (s := Finset.univ) (fun i _ => by positivity) (Finset.mem_univ j)
  change 2 + ‖k j z‖^q + ‖g z‖^q ≤ 2 * (1 + ‖f z‖^q + ‖g z‖^q +
    ‖f z - g z‖^q + ∑ i, ‖k i z‖^q)
  linarith only [h,Real.rpow_nonneg (norm_nonneg (f z)) q,Real.rpow_nonneg (norm_nonneg (g z)) q,
    Real.rpow_nonneg (norm_nonneg (f z-g z)) q,Real.rpow_nonneg (norm_nonneg (k j z)) q]

theorem transfer_local_square (hq : q ≤ 2) (hB : MeasurableSet B)
    (hv : ∀ z ∈ B, ‖v z‖ ≤ 1) (h2 : Integrable (fun z => ‖v z‖^2) μ)
    (hρ : Integrable (fun z => rho q ‖v z‖) μ) :
    (∫ z in B, ‖v z‖^2 ∂μ) ≤ ∫ z, rho q ‖v z‖ ∂μ := by
  exact (setIntegral_mono_on h2.integrableOn hρ.integrableOn hB (fun z hz =>
    (transfer_small hq (norm_nonneg _) (hv z hz)).ge)).trans
    (setIntegral_le_integral hρ (ae_of_all _ (fun z => transfer_rho_nonneg _ (norm_nonneg _))))

theorem transfer_good_product {v : Ω → ℂ} (hq : q ≤ 2)
    (hB : MeasurableSet B) (hv : ∀ z ∈ B, ‖v z‖ ≤ 1) (hg : ∀ z ∈ B, ‖g z‖ ≤ 2)
    (hi : TransferData μ q v)
    (hx : IntegrableOn (fun z => ‖star (v z) * g z‖^2) B μ) :
    (∫ z in B, ‖star (v z) * g z‖^2 ∂μ) ≤ 4 * (∫ z, rho q ‖v z‖ ∂μ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (transfer_local_square hq hB hv hi.i2 hi.cost)
    (by norm_num : (0:ℝ) ≤ 4))
  rw [← integral_const_mul]
  apply setIntegral_mono_on hx (hi.i2.const_mul _).integrableOn hB
  intro z hz
  rw [norm_mul,norm_star,mul_pow]
  have h := pow_le_pow_left₀ (norm_nonneg _) (hg z hz) 2
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ‖v z‖)]


theorem transfer_good_squares (hq : 0 < q) (hu : q ≤ 2) (hB : MeasurableSet B)
    (hg : ∀ z ∈ B, |‖g z‖ - 1| ≤ 1)
    (hh : ∀ z ∈ B, ‖f z - g z‖ ≤ 1)
    (hE : Integrable (fun z => quadDensity q (f z) (g z)) μ)
    (hi : IntegrableOn (fun z => (‖g z‖-1)^2 + ‖f z-g z‖^2) B μ) :
    (∫ z in B, (‖g z‖-1)^2 + ‖f z-g z‖^2 ∂μ) ≤
      5 * (∫ z, quadDensity q (f z) (g z) ∂μ) := by
  rw [← integral_const_mul]
  apply le_trans _ (setIntegral_le_integral (hE.const_mul (5:ℝ)) (s := B)
    (ae_of_all _ (fun z => mul_nonneg (by norm_num) (quadDensity_nonneg q _ _))))
  apply setIntegral_mono_on hi (hE.const_mul _).integrableOn hB
  intro z hz
  have h := transfer_rho_deviation hq hu (f z) (g z)
  rw [transfer_small hu (abs_nonneg _) (hg z hz), sq_abs] at h
  have h2 := (transfer_small hu (norm_nonneg _) (hh z hz)).ge
  unfold quadDensity
  linarith only [h,h2,transfer_rho_nonneg q (abs_nonneg (‖f z‖-1))]

theorem transfer_energy_bound {M : ℝ} (hB : MeasurableSet B)
    (hE : Integrable (fun z => quadDensity q (f z) (g z)) μ)
    (hi : IntegrableOn (fun z => (‖g z‖-1)^2 + ‖f z-g z‖^2) B μ)
    (hm : (∫ z in Bᶜ, quadDensity q (f z) (g z) ∂μ) ≤ M) :
    (∫ z, quadDensity q (f z) (g z) ∂μ) ≤
      3 * (∫ z in B, (‖g z‖-1)^2 + ‖f z-g z‖^2 ∂μ) + M := by
  rw [← integral_add_compl hB hE, ← integral_const_mul]
  exact add_le_add (setIntegral_mono_on hE.integrableOn (hi.const_mul _) hB
    (fun z _ => quadDensity_bound q _ _)) hm

section Compact
variable [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [T2Space Ω] [IsFiniteMeasure μ]

private theorem transfer_int {v : Ω → ℝ} (hv : Continuous v) : Integrable v μ := by
  simpa using (hv.continuousOn.integrableOn_compact (μ := μ)
    (isCompact_univ : IsCompact (Set.univ : Set Ω)))

theorem TransferData.of_continuous (hq : 0 ≤ q) (hv : Continuous v) : TransferData μ q v where
  meas := hv.measurable
  i2 := transfer_int (hv.norm.pow 2)
  i4 := transfer_int (hv.norm.pow 4)
  iq := transfer_int (hv.norm.rpow_const (fun _ => Or.inr hq))
  cost := transfer_int ((hv.norm.pow 2).min (hv.norm.rpow_const (fun _ => Or.inr hq)))

end Compact

end Global
end Riesz
