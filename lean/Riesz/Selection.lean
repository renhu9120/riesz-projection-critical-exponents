import Riesz.DualParameters

/-! Parameter selection for the strict improvement. This is valid at output zero. -/
open Filter Topology
noncomputable section
namespace Riesz

theorem b_cont {q : ℝ} (h : 0 < q) : ContinuousAt b q := by
  unfold b
  fun_prop (disch := positivity)

theorem a_cont {d : ℕ} {q : ℝ} (h : q₀ d ≤ q) : ContinuousAt (a d) q := by
  have den := denom_pos h
  unfold a
  fun_prop (disch := positivity)

theorem dual_cont {q : ℝ} (h : 1 < q) : ContinuousAt dual q := by
  have hq : 0 < q - 1 := by linarith
  unfold dual
  fun_prop (disch := positivity)

theorem b_gt_one {s : ℝ} (hs : 4 / 3 < s) : 1 < b s := by
  unfold b
  have h : 0 < s := by linarith
  field_simp
  linarith

theorem lower_b (d : ℕ) (hd : 1 ≤ d) {s : ℝ} (hs : q₀ (d+1) ≤ s) : q₀ d ≤ b s := by
  have pos : 0 < q₀ (d+1) := by unfold q₀; positivity
  rw [← b_threshold hd]
  exact b_mono.monotoneOn pos (pos.trans_le hs) hs

/-- Simultaneously choose an input below s and an intermediate exponent above b(s).
The constants δ and γ are chosen *before* the allowed smallness η. -/
theorem parameter_choice {d : ℕ} {s : ℝ}
    (hd : 3 ≤ d + 1) (hs : q₀ (d+1) ≤ s) (h2 : s < 2) :
    ∃ δ γ : ℝ, 0 < δ ∧ 0 < γ ∧
      ∀ η : ℝ, 0 < η → ∃ q t : ℝ,
      4/3 < q ∧ q < s ∧ s-q < η ∧
      b s < t ∧ t < q - δ ∧ b q < t ∧ t - b q < η ∧
      q₀ d < t ∧ 0 < a d t ∧ a (d+1) s < a d t ∧
      a d t < t ∧ a d t + dual q < 4 - γ := by
  have hd1 : 1 ≤ d := by omega
  have h43 := (q₀_bounds hd).1.trans_le hs
  have h1 : 1 < s := by linarith
  have hbs := b_strict (by linarith : 0 < s) h2.ne
  have hs' := lower_b d hd1 hs
  have hgap := strict_slack hd hs h2.ne
  rw [a_succ hd1 hs] at hgap
  let δ := (s - b s) / 2
  let γ := (4 - dual s - a d (b s)) / 2
  refine ⟨δ,γ,by unfold δ; linarith,by unfold γ; linarith,?_⟩
  intro η hη
  have hc : ContinuousAt (fun r : ℝ => s-r) 0 := by fun_prop
  have ht : ContinuousAt (fun r : ℝ => b s+r) 0 := by fun_prop
  have hbc : ContinuousAt (fun r : ℝ => b (s-r)) 0 :=
    (b_cont (by linarith : 0 < s - 0)).comp hc
  have hac : ContinuousAt (fun r : ℝ => a d (b s+r)) 0 :=
    (a_cont (d := d) (by simpa using hs' : q₀ d ≤ b s+0)).comp ht
  have hdc : ContinuousAt (fun r : ℝ => dual (s-r)) 0 :=
    (dual_cont (by linarith : 1 < s - 0)).comp hc
  have e1 : ∀ᶠ r : ℝ in 𝓝 0, 4/3 < s-r :=
    hc.eventually (lt_mem_nhds (by simpa using h43))
  have e2 : ∀ᶠ r : ℝ in 𝓝 0, b s+r - (s-r) < -δ :=
    (ht.sub hc).eventually (gt_mem_nhds (by simp; unfold δ; linarith))
  have e3 : ∀ᶠ r : ℝ in 𝓝 0, b s+r - b (s-r) < η :=
    (ht.sub hbc).eventually (gt_mem_nhds (by simpa using hη))
  have e4 : ∀ᶠ r : ℝ in 𝓝 0, a d (b s+r) + dual (s-r) < 4 - γ :=
    (hac.add hdc).eventually (gt_mem_nhds (by simp; unfold γ; linarith))
  have e5 : ∀ᶠ r : ℝ in 𝓝 0, r < η := gt_mem_nhds hη
  have e := ((((e1.and e2).and e3).and e4).and e5).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨r,⟨⟨⟨⟨hA,hB⟩,hC⟩,hD⟩,hr⟩,hp⟩ := (e.and self_mem_nhdsWithin).exists
  change 0 < r at hp
  have hbt : b s < b s+r := by linarith
  have hq : s-r < s := by linarith
  have hbot := hs'.trans_lt hbt
  have htop : b s + r < 2 := by unfold δ at hB; linarith
  have ha := a_mono hs' hbot.le hbt
  refine ⟨s-r,b s+r,hA,hq,by linarith,hbt,by linarith,
    (b_mono (by change 0 < s-r; linarith) (by change 0 < s; linarith) hq).trans hbt,
    hC,hbot,(a_nonneg hs').trans_lt ha,?_,a_lt_input hd1 hbot.le htop.ne,hD⟩
  rw [a_succ hd1 hs]
  exact ha

end Riesz
