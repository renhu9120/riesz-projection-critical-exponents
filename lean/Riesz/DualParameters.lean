import Riesz.Parameters
import Riesz.Statement

noncomputable section
namespace Riesz
open Filter Topology

theorem dual_gt_one {x : ℝ} (h : 1 < x) : 1 < dual x := by
  unfold dual
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem dual_lt_two {x : ℝ} (h : 2 < x) : dual x < 2 := by
  unfold dual
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem dual_strict {s t : ℝ} (hs : 1 < s) (hst : s < t) : dual t < dual s := by
  unfold dual
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem dual_invol {s : ℝ} (hs : 1 < s) : dual (dual s) = s := by
  rw [dual, div_eq_iff (by linarith [dual_gt_one hs])]
  unfold dual
  have h : 0 < s - 1 := by linarith
  field_simp
  ring

theorem a_high {d : ℕ} {s : ℝ} (hd : 3 ≤ d) (hs : 2 < s) :
    2 < a d s ∧ a d s < aInf d := by
  have h : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have den := denom_pos (lt_trans (q₀_bounds hd).2 hs).le
  have h' : 0 < s - 2 := by linarith
  unfold a aInf
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  apply add_lt_add_right
  rw [div_lt_div_iff₀ den h]
  linarith

theorem aInf_high {d : ℕ} (hd : 3 ≤ d) : 2 < aInf d := by
  have h : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  unfold aInf
  exact lt_add_of_pos_right _ (by positivity)

theorem dual_aInf {d : ℕ} (hd : 3 ≤ d) :
    q₀ d < dual (aInf d) ∧ a d (dual (aInf d)) = 1 := by
  have h : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have eq : dual (aInf d) = 2 * ((d : ℝ)+1) / ((d : ℝ)+2) := by
    have h' : 0 < aInf d - 1 := by linarith [aInf_high hd]
    rw [dual, div_eq_div_iff h'.ne' (by positivity)]
    unfold aInf
    field_simp
    ring
  rw [eq]
  have h₁ : q₀ d < 2 * ((d : ℝ)+1) / ((d : ℝ)+2) := by
    unfold q₀
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨h₁,?_⟩
  have den := denom_pos h₁.le
  unfold a
  have hx : 2 * (2 * ((d : ℝ)+1) / ((d : ℝ)+2) - 2) /
      (2 + (d : ℝ)*(2 * ((d : ℝ)+1) / ((d : ℝ)+2)-2)) = -1 := by
    rw [div_eq_iff den.ne']
    field_simp
    ring
  linarith

theorem dual_a {d : ℕ} {q : ℝ} (hd : 3 ≤ d) (hq : 2 < q) :
    q₀ d < dual (a d q) ∧ a d (dual (a d q)) = dual q := by
  obtain ⟨ha,hb⟩ := a_high hd hq
  have ha' : 1 < a d q := by linarith
  have hl := lt_trans (dual_aInf hd).1 (dual_strict ha' hb)
  refine ⟨hl,?_⟩
  have hx : 0 < q - 1 := by linarith
  have hden := denom_pos hl.le
  have hden' := denom_pos (lt_trans (q₀_bounds hd).2 hq).le
  rw [a, add_comm, ← eq_sub_iff_add_eq, div_eq_iff hden.ne']
  have ha'' : 0 < a d q - 1 := by linarith
  have base : (a d q - 2) * (2 + (d : ℝ) * (q - 2)) = 2 * (q - 2) := by
    rw [a, add_sub_cancel_left, div_mul_cancel₀ _ hden'.ne']
  unfold dual
  field_simp
  linarith only [base]

end Riesz
