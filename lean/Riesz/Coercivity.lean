import Riesz.Main

/-! The stronger local estimate of Section 4 with one fixed output exponent
and a single positive constant throughout a neighborhood of the input. -/
noncomputable section
namespace Riesz
open MeasureTheory Filter Topology
attribute [local instance] fourierCircleMeasure fourierCircleProb

private lemma absorb_deficit {I E D B U M A c : ℝ}
    (hE : 0 ≤ E) (hB : 0 < B) (hU : 0 ≤ U) (hc : 0 < c)
    (hM : B ≤ M) (hs : U * B * A ≤ c / 4)
    (h1 : I ≤ -(c / 2) * E + U * D) (h2 : I ≤ -D / B + A * E) :
    c / 4 / (1 + U * M) * E ≤ -I := by
  have h3 := (le_div_iff₀ hB).mp (show I - A * E ≤ -D / B by linarith)
  have h4 : (1 + U*B) * I ≤ -(c/4)*E := by
    linarith only [h1, mul_le_mul_of_nonneg_left h3 hU, mul_le_mul_of_nonneg_right hs hE]
  have hi : I ≤ 0 := nonpos_of_mul_nonpos_right
    (h4.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hE)) (by positivity)
  have hm := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hM hU) hi
  rw [div_mul_eq_mul_div, div_le_iff₀ (by have := hB.trans_le hM; positivity)]
  linarith only [hm,h4]

private theorem choose_cutoff {a X : ℝ} (ha : 0 < a) (hX : 0 ≤ X) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ X*x ≤ a ∧ X*x^2 ≤ a := by
  let x := min 1 (a/(X+1))
  have hx : 0 < x := lt_min zero_lt_one (by positivity)
  have ht : x ≤ 1 := min_le_left _ _
  have hle := (le_div_iff₀ (show 0 < X+1 by positivity)).mp
    (min_le_right (1:ℝ) (a/(X+1)))
  have hl : X*x ≤ a := by change x*(X+1) ≤ a at hle; nlinarith
  exact ⟨x,hx,ht,hl,(mul_le_mul_of_nonneg_left (by nlinarith : x^2 ≤ x) hX).trans hl⟩

theorem local_coercivity {d : ℕ} {s : ℝ}
    (hd : 3 ≤ d+1) (hs : q₀ (d+1) ≤ s) (hs2 : s < 2) :
    ∃ p κ : ℝ, a (d+1) s < p ∧ 0 < p ∧ 0 < κ ∧
      ∀ᶠ q : ℝ in 𝓝 s, 1 < q ∧ p < q ∧ Contract (d+1) q p ∧
        ∀ c : Coeff (d+1), (∫ z, ‖trig c z‖^q ∂Haar (d+1)) = 1 →
          κ * chainEnergy (Haar (d+1)) q (trig c) (trig (posPart c)) ≤
            (1 - ∫ z, ‖trig (posPart c) z‖^p ∂Haar (d+1)) / p := by
  obtain ⟨r,hr,hrs⟩ := exists_between ((q₀_bounds hd).1.trans_le hs)
  obtain ⟨w,hsw,hw⟩ := exists_between hs2
  obtain ⟨K,hK,h⟩ := torus_inputs hd (show 1 < r by linarith) hw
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
    choose_cutoff (quadSigma_pos hγ (chainCross_nonneg n K)) hsplit
  obtain ⟨C₁,C₂,h₁,h₂,hdata⟩ := h.data hη hσ (by linarith : 0 < r)
  let U := chainLoss n K η C₁ C₂ γ
  let W := chainSlope δ K
  have hU : 0 ≤ U := chainLoss_nonneg hK hη h₁ h₂ hγ
  have hW : 0 ≤ W := by
    unfold W chainSlope
    have := oppConstant_pos hδ
    positivity
  obtain ⟨ε,hε,_,hε1,_⟩ := choose_cutoff (show 0 < quadC γ / 4 from
    div_pos (quadC_pos hγ) (by norm_num)) (show 0 ≤ U*(n*2)*W by positivity)
  obtain ⟨q',t,hq',hqs,hqr,hst,ht,hbt,htb,ht0,hp,hpa,hpt,hgap⟩ :=
    hchoice (min (s-r) ε) (lt_min (by linarith) hε)
  have hrq : r < q' := by linarith [lt_of_lt_of_le hqr (min_le_left _ _)]
  have hs0 : 0 < s := by linarith
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  refine ⟨a d t,quadC γ / 4 / (1+U*(n*2)),hpa,hp,by have := quadC_pos hγ; positivity,?_⟩
  filter_upwards [lt_mem_nhds hqs,gt_mem_nhds hsw,
    (b_cont hs0).eventually (gt_mem_nhds hst)] with q hq'1 hqw hb
  have hq : 4/3 < q := hq'.trans hq'1
  have hq2 := hqw.trans hw
  have hq0 : 1 < q := by linarith
  have hb' := b_gt_one hq
  have hgap' : a d t + dual q < 4-γ := by linarith [dual_strict (by linarith : 1 < q') hq'1]
  have hbt2 : b q ≤ 2 := by linarith
  have htb' : t - b q ≤ ε := by
    have hmo : b q' < b q := b_mono (by change 0 < q'; linarith) (by change 0 < q; linarith) hq'1
    linarith [htb.le.trans (min_le_right _ _)]
  have hloss : U * (n * b q) * (W * (t - b q)) ≤ quadC γ / 4 := by
    rw [← mul_assoc]
    have hleft : U*(n*b q)*W ≤ U*(n*2)*W :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbt2 hn.le) hU) hW
    exact (mul_le_mul hleft htb' (sub_nonneg.mpr hb.le) (by positivity)).trans hε1
  have hest (c : Coeff (d+1)) (hnorm : (∫ z, ‖trig c z‖^q ∂Haar (d+1)) = 1) :
      quadC γ / 4 / (1+U*(n*2)) * chainEnergy (Haar (d+1)) q (trig c) (trig (posPart c)) ≤
      (1 - ∫ z, ‖trig (posPart c) z‖^(a d t) ∂Haar (d+1)) / (a d t) := by
    have hv := hdata q ⟨(hrq.trans hq'1).le,hqw.le⟩ c hnorm
    have h1 := hv.quadratic (by omega) hγ hq.le hq2.le hK hp hgap'.le hτ1 hτ2 hη
      hτη hσ hσ1 hsmall
    have h2 := hv.opposite (by omega) hq.le hq2.le hK hδ hb'.le hb.le
      (show t ≤ q-δ by linarith) hp hpt.le (h.remaining t ht0 (by linarith) c)
    have he := absorb_deficit (chainEnergy_nonneg _ _ _ _) (mul_pos hn (by linarith : 0 < b q))
      hU (quadC_pos hγ) (mul_le_mul_of_nonneg_left hbt2 hn.le) hloss h1 h2
    unfold J at he
    rw [integral_div, integral_sub (opp_moment_of_memLp hp (trig_mem _ _)) (integrable_const _),
      integral_const, probReal_univ, one_smul, ← neg_div, neg_sub] at he
    exact he
  refine ⟨hq0,by linarith,?_,hest⟩
  apply extend_contract hq0.le (bounded_low _ _ hq0 hq2)
  simp only [PolyBound, ENNReal.ofReal_one,one_mul]
  apply contraction_of_normalized_trig (by linarith) hp
  intro c hnorm
  have he := hest c hnorm
  have hnn := chainEnergy_nonneg (Haar (d+1)) q (trig c) (trig (posPart c))
  have h0 := quadC_pos hγ
  have hx := (le_div_iff₀ hp).mp (le_trans (b := quadC γ / 4 / (1+U*(n*2)) *
    chainEnergy (Haar (d+1)) q (trig c) (trig (posPart c))) (by positivity) he)
  linarith

end Riesz
