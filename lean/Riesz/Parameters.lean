import Riesz.Basic

/-! Algebra of the conjectured boundary. All finite exponents are real numbers. -/
noncomputable section
namespace Riesz

theorem q₀_bounds {d : ℕ} (hd : 3 ≤ d) : 4 / 3 < q₀ d ∧ q₀ d < 2 := by
  have hd' : 3 ≤ (d : ℝ) := by exact_mod_cast hd
  unfold q₀
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

theorem denom_pos {d : ℕ} {q : ℝ} (hq : q₀ d ≤ q) :
    0 < 2 + (d : ℝ) * (q - 2) := by
  unfold q₀ at hq
  rw [div_le_iff₀ (by positivity)] at hq
  by_cases h : 2 ≤ q
  · have h' : 0 ≤ (d : ℝ) * (q - 2) := mul_nonneg (by positivity) (by linarith)
    linarith
  · linarith

theorem a_eq_zero (d : ℕ) : a d (q₀ d) = 0 := by
  have hd := denom_pos (le_refl (q₀ d))
  unfold a
  suffices h : 2 * (q₀ d - 2) / (2 + (d : ℝ) * (q₀ d - 2)) = -2 by linarith
  rw [div_eq_iff hd.ne']
  unfold q₀
  field_simp
  ring

theorem a_two (d : ℕ) : a d 2 = 2 := by simp [a]

theorem a_mono {d : ℕ} : StrictMonoOn (a d) (Set.Ici (q₀ d)) := by
  intro x hx y hy hxy
  have dx := denom_pos (show q₀ d ≤ x from hx)
  have dy := denom_pos (show q₀ d ≤ y from hy)
  unfold a
  apply add_lt_add_right
  rw [div_lt_div_iff₀ dx dy]
  linarith

theorem a_nonneg {d : ℕ} {q : ℝ} (hq : q₀ d ≤ q) : 0 ≤ a d q := by
  rw [← a_eq_zero d]
  exact a_mono.monotoneOn Set.self_mem_Ici hq hq

theorem a_lt_input {d : ℕ} {q : ℝ} (hd : 0 < d) (hq : q₀ d ≤ q) (hne : q ≠ 2) :
    a d q < q := by
  have den := denom_pos hq
  have h : 0 < (d : ℝ) * (q - 2)^2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  unfold a
  apply (lt_sub_iff_add_lt').mp
  rw [div_lt_iff₀ den]
  linarith

theorem strict_slack {d : ℕ} {q : ℝ} (hd : 3 ≤ d) (hq : q₀ d ≤ q) (hne : q ≠ 2) :
    a d q < 4 - dual q := by
  have d3 : 3 ≤ (d : ℝ) := by exact_mod_cast hd
  have den := denom_pos hq
  have q1 : 0 < q - 1 := by linarith [(q₀_bounds hd).1]
  have pos : 0 < ((d : ℝ) - 2) * (q - 2)^2 :=
    mul_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  unfold a dual
  have hcross : 2 * (q - 2) / (2 + (d : ℝ) * (q - 2)) <
      (2 * (q - 1) - q) / (q - 1) := by
    rw [div_lt_div_iff₀ den q1]
    linarith
  rw [sub_div, mul_div_cancel_right₀ _ q1.ne'] at hcross
  linarith

theorem b_strict {s : ℝ} (hs : 0 < s) (hne : s ≠ 2) : b s < s := by
  unfold b
  field_simp
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

theorem b_threshold {d : ℕ} (hd : 1 ≤ d) : b (q₀ (d+1)) = q₀ d := by
  have d1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  unfold b q₀
  push_cast
  field_simp
  ring

theorem b_mono : StrictMonoOn b (Set.Ioi 0) := by
  intro x hx y hy hxy
  have h1 : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx hxy
  unfold b
  linarith

theorem a_succ {d : ℕ} {q : ℝ} (hd : 1 ≤ d) (hq : q₀ (d + 1) ≤ q) :
    a (d+1) q = a d (b q) := by
  have z : 0 < q₀ (d+1) := by unfold q₀; positivity
  have hq' := lt_of_lt_of_le z hq
  have hb : q₀ d ≤ b q := by
    rw [← b_threshold hd]
    exact b_mono.monotoneOn z hq' hq
  have hden := denom_pos hq
  have hbden := denom_pos hb
  unfold a
  congr 1
  apply (div_eq_div_iff hden.ne' hbden.ne').2
  unfold b
  push_cast
  field_simp
  ring

theorem a3_four : a 3 4 = 5 / 2 := by norm_num [a]
theorem a3_inf : aInf 3 = 8 / 3 := by norm_num [aInf]
theorem q₀_three : q₀ 3 = 3 / 2 := by norm_num [q₀]
theorem a3_low : a 3 (5 / 3) = 4 / 3 := by norm_num [a]
end Riesz
