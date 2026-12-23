import Riesz.Marginal

/-! # Weak one-coordinate tails at exponent four -/
noncomputable section
namespace Riesz
open MeasureTheory Set Envelope
namespace WeakFour

private theorem q4 : (1:ℝ) < 4 := by norm_num
private theorem ne4 : (4:ℝ) ≠ 2 := by norm_num

private def coeff (z : ℂ) : ℝ :=
  4 * A (alpha 4) (beta 4) (Envelope.arg (4,z)) z.re z.im ^ 2 * (alpha 4 * beta 4) /
    Ftt (alpha 4) (beta 4) (Envelope.arg (4,z)) z.re z.im

private theorem coeff_spec (z : ℂ) : 0 < coeff z ∧
    planeLap (H 4) z = coeff z * ‖z‖^2 := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters q4 ne4
  have hB : 0 < B (Envelope.arg (4,z)) z.re z.im := min_B ha hab hb hc _ _
  have htt := radial_pos ha hab hc hB
  have hA := A_pos (b := beta 4) ha hB
  constructor
  · unfold coeff
    exact div_pos (mul_pos (mul_pos (by norm_num) (pow_pos hA _))
      (mul_pos ha (ha.trans hab))) htt
  · rw [planeLap,H_laplacian q4 ne4,schur_eq (a := alpha 4) (b := beta 4) ha hab hc hB]
    unfold coeff
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring

private theorem continuous_coeff : Continuous coeff := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨ha,hb,hab,hc⟩ := parameters q4 ne4
  have hB : 0 < B (Envelope.arg (4,z)) z.re z.im := min_B ha hab hb hc _ _
  have htt := radial_pos ha hab hc hB
  have hA : ContinuousAt (fun w : ℂ => Envelope.arg (4,w)) z :=
    (arg_smooth q4 ne4 z).continuousAt.comp (f := fun w : ℂ => (4,w)) (by fun_prop)
  have hBc : ContinuousAt (fun w : ℂ => B (Envelope.arg (4,w)) w.re w.im) z := by
    unfold B
    fun_prop
  have hAc : ContinuousAt
      (fun w : ℂ => A (alpha 4) (beta 4) (Envelope.arg (4,w)) w.re w.im) z := by
    unfold A
    exact (continuousAt_const.mul (continuousAt_const.mul hA).rexp).mul
      (hBc.rpow_const (Or.inl hB.ne'))
  have hDc : ContinuousAt (fun w : ℂ => D (Envelope.arg (4,w)) w.re w.im) z := by
    unfold D
    fun_prop
  have hKc : ContinuousAt (fun w : ℂ => K (beta 4) (Envelope.arg (4,w)) w.re w.im) z :=
    (continuousAt_const.mul hDc).div hBc hB.ne'
  have htc : ContinuousAt
      (fun w : ℂ => Ftt (alpha 4) (beta 4) (Envelope.arg (4,w)) w.re w.im) z := by
    unfold Ftt
    apply hAc.mul
    exact ((continuousAt_const.mul (hA.rexp.pow 2)).sub (continuousAt_const.mul hDc)).add
      (hKc.mul hDc)
  exact ((continuousAt_const.mul (hAc.pow 2)).mul continuousAt_const).div htc htt.ne'

private theorem B_lap_far (z : ℂ) (hz : 2 ≤ ‖z‖) : planeLap (Radial.B 0) z ≤ 0 := by
  rw [Radial.B_lap]
  let t := ‖z‖^2
  have ht : 2 ≤ t := by unfold t; nlinarith
  have hr : 2/3 ≤ t/(1+t) := (le_div_iff₀ (by linarith : 0 < 1+t)).mpr (by linarith)
  have hr' : t/(1+t) ≤ 1 := (div_le_iff₀ (by linarith : 0 < 1+t)).mpr (by linarith)
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  change 4 + 5*((0:ℝ)/2-2)*(t/(1+t)) + (0/2-2)*(0/2-2-1)*(t/(1+t))^2 ≤ 0
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr) (sub_nonpos.mpr hr')]

theorem laplacian : ∃ c : ℝ, 0 < c ∧
    ∀ z : ℂ, c * planeLap (Radial.B 0) z ≤ planeLap (H 4) z := by
  have hn : (Metric.closedBall (0:ℂ) 2).Nonempty :=
    ⟨0,Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨z,hz,hmin⟩ := (isCompact_closedBall (0:ℂ) 2).exists_isMinOn hn
    continuous_coeff.continuousOn
  have hc := (coeff_spec z).1
  refine ⟨coeff z / 16,by positivity,?_⟩
  intro w
  rcases le_total 2 ‖w‖ with hw | hw
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (B_lap_far w hw)).trans
      (H_laplacian_nonneg q4 ne4 w)
  have hk : coeff z ≤ coeff w := hmin (show w ∈ Metric.closedBall (0:ℂ) 2 by simpa using hw)
  have h1 := Radial.B_lap_le (le_refl 0) (by norm_num : (0:ℝ) ≤ 1) w
  have h2 : (1+‖w‖^2)^(((0:ℝ)-4)/2) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ 1 + ‖w‖^2 by linarith [sq_nonneg ‖w‖]) (show ((0:ℝ)-4)/2 ≤ 0 by norm_num)
  have h3 := h1.trans (mul_le_of_le_one_right (by positivity) h2)
  rw [(coeff_spec w).2]
  linarith only [mul_le_mul_of_nonneg_left h3 hc.le,
    mul_le_mul_of_nonneg_right hk (sq_nonneg ‖w‖)]


private def cost (u v : ℂ) := L 4 u v + Radial.B 0 (u*v)

private theorem cost_pos {u v : ℂ} (h : 0 < |‖u + star v‖ - 1| + ‖v‖) :
    0 < cost u v := by
  unfold cost
  by_cases hu : u = 0
  · subst u
    exact add_pos_of_pos_of_nonneg (L_left_zero q4 ne4 v) (Radial.B_nonneg _ _)
  by_cases hv : v = 0
  · subst v
    rcases (L_nonneg q4 ne4 u 0).eq_or_lt with he|hl
    · have := L_right_zero_eq q4 ne4 he.symm
      simp [this] at h
    exact add_pos_of_pos_of_nonneg hl (Radial.B_nonneg _ _)
  apply add_pos_of_nonneg_of_pos (L_nonneg q4 ne4 _ _)
  rw [Radial.B_eq]
  have hx := norm_pos_iff.mpr (mul_ne_zero hu hv)
  positivity

private theorem compact_cost {τ : ℝ} (hτ : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ u v : ℂ, ‖u‖ ≤ 18 → ‖v‖ ≤ 18 →
      τ ≤ |‖u + star v‖ - 1| + ‖v‖ → c ≤ cost u v := by
  let Z := fun p : ℂ × ℂ => |‖p.1 + star p.2‖ - 1| + ‖p.2‖
  let X := ((Metric.closedBall (0:ℂ) 18) ×ˢ (Metric.closedBall (0:ℂ) 18)) ∩ {p | τ ≤ Z p}
  have hx : IsCompact X :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_le continuous_const (by unfold Z; fun_prop))
  have hc : Continuous (fun p : ℂ × ℂ => cost p.1 p.2) :=
    (L_continuous q4 ne4).add ((Radial.B_contDiff 0).continuous.comp
      (continuous_fst.mul continuous_snd))
  have hm (u v : ℂ) (hu : ‖u‖ ≤ 18) (hv : ‖v‖ ≤ 18)
      (hz : τ ≤ |‖u + star v‖ - 1| + ‖v‖) : (u,v) ∈ X :=
    ⟨⟨by simpa using hu, by simpa using hv⟩,hz⟩
  by_cases hX : X.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hx.exists_isMinOn hX hc.continuousOn
    exact ⟨cost p.1 p.2,cost_pos (u := p.1) (v := p.2) (hτ.trans_le hp.2),
      fun u v hu hv hz => @hmin (u,v) (hm u v hu hv hz)⟩
  exact ⟨1,zero_lt_one,fun u v hu hv hz => (hX ⟨_,hm u v hu hv hz⟩).elim⟩

private theorem hbound {z : ℂ} (hz : ‖z‖ ≤ 1) : H 4 z ≤ 12 := by
  have h := H_minorant q4 ne4 1 z
  have h1 : ‖1 + star z‖ ≤ 2 := (norm_add_le _ _).trans (by simpa using (by linarith : 1+‖z‖ ≤ 2))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 4
  have hp (x : ℝ) : x^(4:ℝ) = x^(4:ℕ) := by exact_mod_cast Real.rpow_natCast x 4
  rw [one_mul,norm_one,Real.one_rpow,hp] at h
  rw [Complex.star_def] at h2
  unfold alpha beta at h
  linarith only [h,h2]

private theorem large_cost {u v : ℂ} (hz : ‖u*v‖ ≤ 1)
    (h : 16 ≤ ‖u + star v‖) (hu : ‖u‖ ≤ ‖u+star v‖ + 1) : 1 ≤ cost u v := by
  let r := ‖u + star v‖
  have hr : 16 ≤ r := h
  have hu' : ‖u‖ ≤ 2*r := by unfold r; linarith
  have h1 := pow_le_pow_left₀ (norm_nonneg u) hu' 3
  have h2 := mul_le_mul_of_nonneg_right hr (show 0 ≤ r^3 by unfold r; positivity)
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hr 3
  have hp (x : ℝ) : x^(4:ℝ) = x^(4:ℕ) := by exact_mod_cast Real.rpow_natCast x 4
  have hp' (x : ℝ) : x^(3:ℝ) = x^(3:ℕ) := by exact_mod_cast Real.rpow_natCast x 3
  unfold cost L alpha beta
  rw [hp, show 4*(1-1/(4:ℝ)) = 3 by norm_num,hp']
  unfold r at h1 h2 h3
  linarith only [hbound hz,h1,h2,h3,Radial.B_nonneg 0 (u*v)]

theorem cost_bound {τ : ℝ} (hτ : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ u v : ℂ, τ < |‖u + star v‖ - 1| + ‖v‖ → c ≤ cost u v := by
  obtain ⟨c,hc,hm⟩ := compact_cost hτ
  refine ⟨min c (1/4),lt_min hc (by norm_num),?_⟩
  intro u v hz
  rcases le_total 1 ‖u*v‖ with h | h
  · apply le_trans (min_le_right _ _)
    have h1 := Radial.B_threshold (β := 0) (le_refl _) zero_le_one h
    norm_num at h1
    unfold cost
    linarith [L_nonneg q4 ne4 u v]
  have ha : ‖u‖ ≤ ‖u+star v‖ + ‖v‖ := by
    simpa using norm_sub_le (u+star v) (star v)
  have hb : ‖v‖ ≤ ‖u+star v‖ + ‖u‖ := by
    simpa using norm_sub_le (u+star v) u
  have h' := h
  rw [norm_mul] at h'
  have he : ‖u‖ ≤ 1 ∨ ‖v‖ ≤ 1 := by
    by_contra! hn
    nlinarith [hn.1,hn.2]
  have hu : ‖u‖ ≤ ‖u+star v‖ + 1 := by
    rcases he with h | h <;> linarith [norm_nonneg (u+star v)]
  have hv : ‖v‖ ≤ ‖u+star v‖ + 1 := by
    rcases he with h | h <;> linarith [norm_nonneg (u+star v)]
  rcases le_total 16 ‖u+star v‖ with h1 | h1
  · exact (min_le_right _ _).trans (le_trans (by norm_num : (1:ℝ)/4 ≤ 1)
      (large_cost h h1 hu))
  exact (min_le_left _ _).trans (hm u v (by linarith) (by linarith) hz.le)


section Integral
variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] [T2Space Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f u : Ω → ℂ}

private lemma contInt {v : Ω → ℝ} (hv : Continuous v) : Integrable v μ := by
  simpa using (hv.continuousOn.integrableOn_compact (μ := μ)
    (isCompact_univ : IsCompact (Set.univ : Set Ω)))


private theorem int_identity (hf : Continuous f) (hu : Continuous u)
    (hn : (∫ z, ‖f z‖^4 ∂μ) = 1) :
    (∫ z, L 4 (u z) (star (f z - u z)) ∂μ) +
      (∫ z, H 4 (u z * star (f z - u z)) ∂μ) =
    1 - (∫ z, ‖u z‖^3 ∂μ) := by
  have hp4 (x : ℝ) : x^(4:ℝ) = x^(4:ℕ) := by exact_mod_cast Real.rpow_natCast x 4
  have hp3 (x : ℝ) : x^(3:ℝ) = x^(3:ℕ) := by exact_mod_cast Real.rpow_natCast x 3
  have hn' : (∫ z, ‖f z‖^(4:ℝ) ∂μ) = 1 := by simpa only [hp4] using hn
  have hdef := marginal_identity q4 ne4 hf hu hn'
  simpa only [show b 4 = 3 by unfold b; norm_num,hp3] using hdef

private theorem int_radial {W : Ω → ℂ} (hW : Continuous W)
    (ha : HasAnalyticOrbits μ W)
    {c : ℝ} (hl : ∀ w : ℂ, c * planeLap (Radial.B 0) w ≤ planeLap (H 4) w) :
    c * (∫ z, Radial.B 0 (W z) ∂μ) ≤ ∫ z, H 4 (W z) ∂μ := by
  have hH : ContDiff ℝ 2 (H 4) := contDiff_infty.mp (H_smooth q4 ne4) _
  have hB := Radial.B_contDiff 0
  have hh : ContDiff ℝ 2 (fun w => H 4 w - c * Radial.B 0 w) :=
    hH.sub (contDiff_const.mul hB)
  have hh' (w : ℂ) : 0 ≤ planeLap (fun w => H 4 w - c * Radial.B 0 w) w := by
    rw [Radial.planeLap_sub_mul hH hB,sub_nonneg]
    exact hl w
  have hHi : Integrable (fun z => H 4 (W z)) μ := contInt (hH.continuous.comp hW)
  have hBi : Integrable (fun z => Radial.B 0 (W z)) μ := contInt (hB.continuous.comp hW)
  have h := ha.submean hW hh hh'
  rw [H_zero q4 ne4,Radial.B_zero,mul_zero,sub_zero,integral_sub hHi (hBi.const_mul _),
    integral_const_mul,sub_nonneg] at h
  exact h

private theorem int_alg {c L H B D : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hl : c * B ≤ H) (hd : L + H = D) : L + B ≤ (1 + 1/c)*D := by
  apply le_of_mul_le_mul_left _ hc
  field_simp
  rw [← hd]
  linarith only [hl,mul_nonneg hc.le ((mul_nonneg hc.le hB).trans hl),hL]

private theorem int_comp₂ {V : ℂ × ℂ → ℝ} {x y : Ω → ℂ}
    (hV : Continuous V) (hx : Continuous x) (hy : Continuous y) :
    Integrable (fun z => V (x z, y z)) μ :=
  contInt (hV.comp (hx.prodMk hy))

private theorem int_comp₁ {V : ℂ → ℝ} {x : Ω → ℂ} (hV : Continuous V) (hx : Continuous x) :
    Integrable (fun z => V (x z)) μ := contInt (hV.comp hx)

private theorem int_cost_eq (hf : Continuous f) (hu : Continuous u) :
    (∫ z, cost (u z) (star (f z - u z)) ∂μ) =
    (∫ z, L 4 (u z) (star (f z - u z)) ∂μ) +
    (∫ z, Radial.B 0 (u z * star (f z - u z)) ∂μ) := by
  have hBi := int_comp₁ (μ := μ) (Radial.B_contDiff 0).continuous (hu.mul (hf.sub hu).star)
  have hLi := int_comp₂ (μ := μ) (L_continuous q4 ne4) hu (hf.sub hu).star
  exact integral_add hLi hBi

private theorem integrated (hf : Continuous f) (hu : Continuous u)
    (ha : HasAnalyticOrbits μ (fun z => u z * star (f z - u z)))
    (hn : (∫ z, ‖f z‖^4 ∂μ) = 1)
    {c : ℝ} (hc : 0 < c)
    (hl : ∀ w : ℂ, c * planeLap (Radial.B 0) w ≤ planeLap (H 4) w) :
    (∫ z, cost (u z) (star (f z - u z)) ∂μ) ≤
      (1 + 1/c) * (1 - (∫ z, ‖u z‖^3 ∂μ)) := by
  have hW : Continuous (fun z => u z * star (f z - u z)) := hu.mul (hf.sub hu).star
  have h := int_radial (W := fun z => u z * star (f z - u z)) hW ha hl
  have hLi0 : 0 ≤ ∫ z, L 4 (u z) (star (f z - u z)) ∂μ :=
    integral_nonneg fun z => L_nonneg q4 ne4 (u z) (star (f z - u z))
  have hBi0 : 0 ≤ ∫ z, Radial.B 0 (u z * star (f z - u z)) ∂μ := integral_nonneg (fun z => Radial.B_nonneg 0 (u z * star (f z - u z)))
  have hdef := int_identity hf hu hn
  exact (int_cost_eq hf hu).trans_le (int_alg hc hLi0 hBi0 h hdef)

theorem weak (τ : ℝ) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f u : Ω → ℂ, Continuous f → Continuous u →
    HasAnalyticOrbits μ (fun z => u z * star (f z - u z)) →
    (∫ z, ‖f z‖^4 ∂μ) = 1 →
    μ.real {z | τ < |‖f z‖ - 1| + ‖f z - u z‖} ≤
      C * (1 - (∫ z, ‖u z‖^3 ∂μ)) := by
  obtain ⟨c,hc,hl⟩ := laplacian
  obtain ⟨m,hm,hp⟩ := cost_bound hτ
  refine ⟨(1+1/c)/m,by positivity,?_⟩
  intro f u hf hu ha hn
  let S := {z | τ < |‖f z‖ - 1| + ‖f z - u z‖}
  let V := fun z => star (f z - u z)
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (((hf.norm.sub continuous_const).abs.add (hf.sub hu).norm).measurable)
  have hVi : Continuous V := (hf.sub hu).star
  have hi : Integrable (fun z => cost (u z) (V z)) μ :=
    contInt (((L_continuous q4 ne4).comp (hu.prodMk hVi)).add
      ((Radial.B_contDiff 0).continuous.comp (hu.mul hVi)))
  have h1 := setIntegral_mono_on (integrable_const m).integrableOn hi.integrableOn hS
    (fun z hz => by
      apply hp
      have h1 : u z + star (V z) = f z := by
        unfold V
        rw [star_star,add_comm,sub_add_cancel]
      rw [h1,show ‖V z‖ = ‖f z-u z‖ from norm_star _]
      exact hz)
  have h2 : ∀ z, 0 ≤ cost (u z) (V z) :=
    fun z => add_nonneg (L_nonneg q4 ne4 _ _) (Radial.B_nonneg _ _)
  have h3 := (h1.trans (setIntegral_le_integral hi (ae_of_all _ h2))).trans
    (integrated hf hu ha hn hc hl)
  rw [setIntegral_const,smul_eq_mul] at h3
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  exact h3

end Integral

end WeakFour

open UnitAddTorus
attribute [local instance] fourierCircleMeasure fourierCircleProb

theorem weak_four (τ : ℝ) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : Coeff 3, (∫ z, ‖trig c z‖^4 ∂Haar 3) = 1 →
    ∀ j, (Haar 3).real {z | τ < |‖trig c z‖ - 1| + ‖trig (negCoord j c) z‖} ≤
      C * (1 - (∫ z, ‖trig (coord j c) z‖^3 ∂Haar 3)) := by
  obtain ⟨C,hC,h⟩ := WeakFour.weak (μ := Haar 3) τ hτ
  refine ⟨C,hC,?_⟩
  intro c hn j
  have he (z) : trig c z - trig (coord j c) z = trig (negCoord j c) z :=
    sub_eq_of_eq_add' (trig_split j c z).symm
  simpa only [he] using h _ _ (trig_cont c) (trig_cont (coord j c)) (coord_analytic_orbits c j) hn

end Riesz
