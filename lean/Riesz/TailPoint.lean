import Riesz.Envelope
import Riesz.Radial

/-!
# Pointwise coercivity for the strong marginal tail estimate

The loss is jointly continuous in q and the two complex arguments. Away from
its common zero set with the radial barrier, compactness yields a positive gap.
A separate estimate at infinity makes the gap control the full q-moment.
-/

noncomputable section

namespace Riesz
namespace Envelope

open Real Set Filter Topology

def L (q : ℝ) (u v : ℂ) : ℝ :=
  (alpha q / beta q) * ‖u + star v‖ ^ q + 1 - alpha q / beta q -
    ‖u‖ ^ (4*(1-1/q)) - H q (u*v)

variable {l r q τ : ℝ} {u v : ℂ}

theorem L_nonneg (hq : 1 < q) (hne : q ≠ 2) (u v : ℂ) : 0 ≤ L q u v :=
  sub_nonneg.mpr (H_minorant hq hne u v)

theorem L_joint_continuous (hq : 1 < q) (hne : q ≠ 2) (u v : ℂ) :
    ContinuousAt (fun p : ℝ × ℂ × ℂ => L p.1 p.2.1 p.2.2) (q,u,v) := by
  have hU : ContinuousAt (fun p : ℝ × ℂ × ℂ => (p.1,p.2.1 * p.2.2)) (q,u,v) := by fun_prop
  have hH := ContinuousAt.comp_of_eq
    (g := fun p : ℝ × ℂ => H p.1 p.2)
    (f := fun p : ℝ × ℂ × ℂ => (p.1,p.2.1 * p.2.2))
    (H_joint_smooth hq hne (u*v)).continuousAt hU rfl
  have hp : 0 < 4*(1-1/q) := by
    have := (parameters hq hne).1
    linarith
  have h0 : 0 < q := by linarith
  unfold L alpha beta
  apply ContinuousAt.sub _ hH
  apply ContinuousAt.sub
  · apply ContinuousAt.sub
    · apply ContinuousAt.add
      · apply ContinuousAt.mul
        · fun_prop (disch := dsimp; positivity)
        · apply ContinuousAt.rpow
          · fun_prop
          · fun_prop
          · exact Or.inr h0
      · exact continuousAt_const
    · fun_prop (disch := dsimp; positivity)
  · apply ContinuousAt.rpow
    · fun_prop
    · fun_prop (disch := dsimp; positivity)
    · exact Or.inr hp

theorem L_continuous (hq : 1 < q) (hne : q ≠ 2) :
    Continuous (fun p : ℂ × ℂ => L q p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact (L_joint_continuous hq hne p.1 p.2).comp
    (show ContinuousAt (fun z : ℂ × ℂ => (q,z)) p by fun_prop)

theorem L_left_zero (hq : 1 < q) (hne : q ≠ 2) (v : ℂ) : 0 < L q 0 v := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hne
  change 0 < alpha q at ha
  change alpha q < beta q at hab
  have hb0 := ha.trans hab
  unfold L
  rw [zero_mul,H_zero hq hne,norm_zero,Real.zero_rpow
    (show 4*(1-1/q) ≠ 0 by unfold alpha at ha; linarith)]
  linarith only [(div_lt_one hb0).mpr hab,
    show 0 ≤ alpha q / beta q * ‖(0:ℂ) + star v‖ ^ q by positivity]

theorem L_right_zero_eq (hq : 1 < q) (hne : q ≠ 2)
    (hL : L q u 0 = 0) : ‖u‖ = 1 := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hne
  have hu : u ≠ 0 := by
    rintro rfl
    exact (L_left_zero hq hne 0).ne' hL
  unfold L at hL
  rw [star_zero,add_zero,mul_zero,H_zero hq hne,sub_zero] at hL
  let t := log (‖u‖^2)
  have ht : exp t = ‖u‖^2 := exp_log (by positivity)
  have hF : F (alpha q) (beta q) t 0 0 = 0 := by
    have he : exp (alpha q*t) = ‖u‖^(4*(1-1/q)) := by
      rw [show 4*(1-1/q) = 2 * alpha q by unfold alpha; ring,
        Real.rpow_mul (norm_nonneg _), Real.rpow_two,
        Real.rpow_def_of_pos (pow_pos (norm_pos_iff.mpr hu) 2), mul_comm]
    have he' : exp (-beta q*t) * B t 0 0 ^ beta q = ‖u‖^q := by
      rw [show B t 0 0 = exp t ^ 2 by simp [B], ← Real.rpow_two,
        ← Real.rpow_mul (exp_pos t).le,
        Real.rpow_def_of_pos (exp_pos t), log_exp, ← exp_add,
        show -beta q*t + t*(2*beta q) = t * beta q by ring,
        show ‖u‖^q = (‖u‖^2)^beta q by
          rw [← Real.rpow_two,← Real.rpow_mul (norm_nonneg u)]
          rw [show 2*beta q = q by unfold beta; ring],
        Real.rpow_def_of_pos (pow_pos (norm_pos_iff.mpr hu) 2)]
    unfold F
    rw [he,mul_assoc _ (exp _) _,he']
    exact hL
  have h0 : ∀ s : ℝ, 0 ≤ F (alpha q) (beta q) s 0 0 := by
    intro s
    have hms := min_spec ha hab hb hc 0 0 s
    exact (value_zero ha hab hb hc).symm.trans_le hms
  have ht0 : t = 0 := by
    have ht' : ∀ s, F (alpha q) (beta q) t 0 0 ≤ F (alpha q) (beta q) s 0 0 :=
      fun s => hF.trans_le (h0 s)
    have hz : ∀ s, F (alpha q) (beta q) 0 0 0 ≤ F (alpha q) (beta q) s 0 0 := by
      intro s
      calc
        _ = 0 := by simp [F,B]
        _ ≤ _ := h0 s
    exact (min_unique ha hab hb hc ht').trans (min_unique ha hab hb hc hz).symm
  rw [ht0,exp_zero] at ht
  nlinarith [norm_nonneg u]

private def energy (q : ℝ) (u v : ℂ) := L q u v + Radial.B (q/2) (u*v)

private theorem energy_pos (hq : 1 < q) (hne : q ≠ 2)
    (hZ : 0 < |‖u + star v‖ - 1| + ‖v‖) : 0 < energy q u v := by
  unfold energy
  by_cases hu : u = 0
  · subst u
    exact add_pos_of_pos_of_nonneg (L_left_zero hq hne v) (Radial.B_nonneg _ _)
  by_cases hv : v = 0
  · subst v
    have hLe : 0 < L q u 0 := by
      rcases (L_nonneg hq hne u 0).eq_or_lt with h|h
      · have hm := L_right_zero_eq hq hne h.symm
        simp [hm] at hZ
      · exact h
    exact add_pos_of_pos_of_nonneg hLe (Radial.B_nonneg _ _)
  apply add_pos_of_nonneg_of_pos (L_nonneg hq hne u v)
  rw [Radial.B_eq]
  have hp := norm_pos_iff.mpr (mul_ne_zero hu hv)
  positivity

private theorem energy_lower_compact (hl : 1 < l) (hr : r < 2) (hτ : 0 < τ)
    (M : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ q ∈ Icc l r, ∀ u v : ℂ,
      ‖u‖ ≤ M → ‖v‖ ≤ M → τ ≤ |‖u + star v‖ - 1| + ‖v‖ → c ≤ energy q u v := by
  let W := (Icc l r) ×ˢ ((Metric.closedBall (0:ℂ) M) ×ˢ (Metric.closedBall (0:ℂ) M))
  let Z : ℝ × ℂ × ℂ → ℝ := fun p => |‖p.2.1 + star p.2.2‖ - 1| + ‖p.2.2‖
  let X := W ∩ {p | τ ≤ Z p}
  have hset : IsCompact X := by
    have hw : IsCompact W :=
      isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    exact hw.inter_right (isClosed_le continuous_const (by unfold Z; fun_prop))
  let E : ℝ × ℂ × ℂ → ℝ := fun p => energy p.1 p.2.1 p.2.2
  have he : ContinuousOn E X := by
    intro p hp
    have hq := hl.trans_le hp.1.1.1
    have hq' := hp.1.1.2.trans_lt hr
    apply ContinuousAt.continuousWithinAt
    unfold E energy
    apply (L_joint_continuous hq hq'.ne p.2.1 p.2.2).add
    simp only [Radial.B_eq]
    apply ContinuousAt.mul
    · fun_prop
    apply ContinuousAt.rpow
    · fun_prop
    · fun_prop
    · left; exact ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
  have hpos (p : ℝ × ℂ × ℂ) (hp : p ∈ X) : 0 < E p :=
    energy_pos (hl.trans_le hp.1.1.1) (hp.1.1.2.trans_lt hr).ne (hτ.trans_le hp.2)
  have hbound : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ X, c ≤ E p := by
    by_cases hX : X.Nonempty
    · obtain ⟨x,hx,hm⟩ := hset.exists_isMinOn hX he
      exact ⟨E x,hpos x hx,fun _ hp => hm hp⟩
    · exact ⟨1,one_pos,fun p hp => (hX ⟨p,hp⟩).elim⟩
  obtain ⟨c,hc,hm⟩ := hbound
  refine ⟨c,hc,?_⟩
  intro q hq u v hu hv ht
  exact hm (q,u,v) ⟨⟨hq,by simpa using hu,by simpa using hv⟩,ht⟩

private theorem split_norm {u v f : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hf : 0 ≤ f)
    (ht : u ≤ f + v) (hq : 0 < q) (hq' : q ≤ 2) :
    u^q ≤ 4 * (f^q + (u*v)^(q/2)) := by
  have h2 : (2:ℝ)^q ≤ 4 := by
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hq'
  rcases le_or_gt u (2*f) with h|h
  · apply (Real.rpow_le_rpow hu h hq.le).trans
    rw [Real.mul_rpow (by norm_num) hf]
    exact mul_le_mul h2 (le_add_of_nonneg_right (by positivity)) (by positivity) (by norm_num)
  · have hs : u^2 ≤ 2*(u*v) := by nlinarith [mul_nonneg hu (show 0 ≤ 2*v-u by linarith)]
    rw [show u^q = (u^2)^(q/2) by
      rw [← Real.rpow_two,← Real.rpow_mul hu,show 2*(q/2) = q by ring]]
    apply (Real.rpow_le_rpow (sq_nonneg u) hs (by positivity : 0 ≤ q/2)).trans
    rw [Real.mul_rpow (by norm_num) (mul_nonneg hu hv)]
    have h2' := (Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ 2 by norm_num) (show q/2 ≤ q by linarith)).trans h2
    exact mul_le_mul h2' (le_add_of_nonneg_left (by positivity)) (by positivity) (by norm_num)

private theorem product_control (hq : 0 < q) (z : ℂ) :
    ‖z‖^(q/2) ≤ 1 + 4 * Radial.B (q/2) z := by
  rcases le_total 1 ‖z‖ with h|h
  · exact (Radial.B_growth (by positivity : 0 ≤ q/2) h).trans (le_add_of_nonneg_left one_pos.le)
  · exact (Real.rpow_le_one (norm_nonneg z) h (by positivity : 0 ≤ q/2)).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Radial.B_nonneg _ _)))


private theorem absorb {δ c K U : ℝ} (hq : 1 < q) (hq' : q < 2)
    (hU : 0 ≤ U) (hc : 0 < c) (hδ : 0 < δ)
    (hgap : δ ≤ q - 4*(1-1/q)) (hK : 1 ≤ K) (hKδ : 8/c ≤ K^δ) :
    U ^ (4*(1-1/q)) ≤ K^2 + c/8 * U^q := by
  have hp : 0 < 4*(1-1/q) := by
    have := (parameters hq hq'.ne).1
    linarith
  rcases le_total U K with h|h
  · apply (Real.rpow_le_rpow hU h hp.le).trans
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  · have hu := hK.trans h
    have hmul : 8/c ≤ U^(q - 4*(1-1/q)) :=
      hKδ.trans ((Real.rpow_le_rpow (by linarith) h hδ.le).trans
        (Real.rpow_le_rpow_of_exponent_le hu hgap))
    rw [Real.rpow_sub (show 0 < U by linarith)] at hmul
    have he := (div_le_div_iff₀ hc (by positivity)).mp hmul
    linarith only [he,sq_nonneg K]

private theorem coercive_real {c K f u v w A G L₀ H₀ lam : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1) (hcf : c ≤ lam) (hlam : lam ≤ 1)
    (hw : 0 ≤ w) (hL : 0 ≤ L₀) (hG : 0 ≤ G) (hf : 0 ≤ f)
    (hu : u ≤ 4*(f+w)) (hv : v ≤ 4*(f+w))
    (ht : w ≤ 1 + 4*G) (hA : A ≤ K^2 + c/8*u)
    (hH : H₀ ≤ 4*(1+w)) (hE : L₀ = lam*f + 1 - lam - A - H₀) :
    1+f+u+v ≤ ((400+18*K^2)/c) * (1+(L₀+G)) := by
  have hcw := mul_le_of_le_one_left hw hc'
  have hF : c*f ≤ 2*L₀ + 2*K^2 + 8 + 9*w := by
    linarith only [hE,hH,hlam,hA,hcw,mul_le_mul_of_nonneg_left hu hc.le,
      mul_le_mul_of_nonneg_right hcf hf]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have hg' : 0 ≤ K^2 * (L₀+G) := mul_nonneg (sq_nonneg _) (add_nonneg hL hG)
  linarith only [hF,ht,hcw,hc',hg',hL,hG,
    mul_le_mul_of_nonneg_left hu hc.le,mul_le_mul_of_nonneg_left hv hc.le]

private theorem coercive (hl : 1 < l) (hr : r < 2) :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ Icc l r, ∀ u v : ℂ,
      1 + ‖u + star v‖^q + ‖u‖^q + ‖v‖^q ≤ M * (1 + energy q u v) := by
  let c := alpha l
  let δ := (2-r)^2/2
  have hc : 0 < c := by
    unfold c alpha
    have := (div_lt_one (show 0 < l by linarith)).mpr hl
    linarith
  have hδ : 0 < δ := div_pos (sq_pos_of_pos (sub_pos.mpr hr)) (by norm_num)
  let K := max 1 ((8/c)^(1/δ))
  have hK : 1 ≤ K := le_max_left _ _
  have hKδ : 8/c ≤ K^δ := by
    have hpos : (0:ℝ) ≤ 8/c := by positivity
    have hle := Real.rpow_le_rpow (Real.rpow_nonneg hpos (1/δ))
      (show (8/c)^(1/δ) ≤ K by exact le_max_right _ _) hδ.le
    rwa [← Real.rpow_mul hpos, div_mul_cancel₀ _ hδ.ne', Real.rpow_one] at hle
  refine ⟨(400+18*K^2)/c,by positivity,?_⟩
  intro q hq u v
  have hq0 := hl.trans_le hq.1
  have hq1 := hq.2.trans_lt hr
  have hp : 0 < q := by linarith
  obtain ⟨ha,hb,hab,_⟩ := parameters hq0 hq1.ne
  change 0 < alpha q at ha
  change alpha q < beta q at hab
  have hb0 := ha.trans hab
  have hlam := (div_lt_one hb0).mpr hab
  have hcl : c ≤ alpha q / beta q := by
    rw [le_div_iff₀ hb0]
    apply (mul_le_of_le_one_right hc.le (show beta q ≤ 1 by unfold beta; linarith)).trans
    have ht := one_div_le_one_div_of_le (show 0 < l by linarith) hq.1
    unfold c alpha
    linarith
  have hgap : δ ≤ q - 4*(1-1/q) := by
    unfold δ
    rw [show q - 4*(1-1/q) = (2-q)^2 / q by field_simp; ring]
    rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 2) hp]
    exact mul_le_mul (pow_le_pow_left₀ (sub_pos.mpr hr).le (by linarith [hq.2]) 2)
      hq1.le hp.le (sq_nonneg _)
  have hu : ‖u‖ ≤ ‖u+star v‖ + ‖v‖ := by
    simpa using norm_sub_le (u+star v) (star v)
  have hv : ‖v‖ ≤ ‖u+star v‖ + ‖u‖ := by
    simpa using norm_sub_le (u+star v) u
  have hu' := split_norm (norm_nonneg u) (norm_nonneg v) (norm_nonneg _) hu hp hq1.le
  have hv' := split_norm (norm_nonneg v) (norm_nonneg u) (norm_nonneg _) hv hp hq1.le
  rw [← norm_mul] at hu'
  rw [mul_comm ‖v‖ ‖u‖,← norm_mul] at hv'
  exact coercive_real hc (hcl.trans hlam.le) hcl hlam.le
    (by positivity) (L_nonneg hq0 hq1.ne u v) (Radial.B_nonneg _ _) (by positivity)
    hu' hv' (product_control hp (u*v))
    (absorb hq0 hq1 (norm_nonneg u) hc hδ hgap hK hKδ)
    (H_upper hq0 hq1 (u*v)) rfl

private theorem norm_bound {t M : ℝ} (h : t^q ≤ M) (hM : 0 ≤ M)
    (hq : 1 < q) : t ≤ 1 + M := by
  rcases le_total t 1 with h1|h1
  · linarith
  · have hk := Real.rpow_le_rpow_of_exponent_le h1 hq.le
    rw [Real.rpow_one] at hk
    linarith

/-- One constant works on the entire exponent interval. -/
theorem tailPoint (hl : 1 < l) (hr : r < 2) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Icc l r, ∀ u v : ℂ,
      τ < |‖u + star v‖ - 1| + ‖v‖ →
      1 + ‖u + star v‖^q + ‖v‖^q ≤ C * (L q u v + Radial.B (q/2) (u*v)) := by
  obtain ⟨M,hM,hm⟩ := coercive hl hr
  obtain ⟨c,hc,hc'⟩ := energy_lower_compact hl hr hτ (1 + M*2)
  refine ⟨M * (1 + 1 / min c 1), by positivity, ?_⟩
  intro q hq u v hZ
  have hq0 := hl.trans_le hq.1
  have hmin : min c 1 ≤ energy q u v := by
    rcases le_total 1 (energy q u v) with he|he
    · exact (min_le_right _ _).trans he
    have hbound := (hm q hq u v).trans (mul_le_mul_of_nonneg_left
      (show 1+energy q u v ≤ 2 by linarith) hM.le)
    have hsum : 0 ≤ 1 + ‖u+star v‖^q := by positivity
    have hu : ‖u‖^q ≤ M*2 := by linarith only [hbound,hsum,Real.rpow_nonneg (norm_nonneg v) q]
    have hv : ‖v‖^q ≤ M*2 := by linarith only [hbound,hsum,Real.rpow_nonneg (norm_nonneg u) q]
    exact (min_le_left _ _).trans (hc' q hq u v
      (norm_bound hu (by positivity) hq0)
      (norm_bound hv (by positivity) hq0) hZ.le)
  have hfinal : 1 ≤ 1 / min c 1 * energy q u v := by
    rw [div_mul_eq_mul_div, one_mul,le_div_iff₀ (by positivity),one_mul]
    exact hmin
  have he : 1 + energy q u v ≤ (1 + 1 / min c 1) * energy q u v := by
    rw [add_mul,one_mul]
    linarith only [hfinal]
  rw [mul_assoc M]
  apply le_trans _ (mul_le_mul_of_nonneg_left he hM.le)
  linarith only [hm q hq u v,Real.rpow_nonneg (norm_nonneg u) q]


end Envelope
end Riesz

