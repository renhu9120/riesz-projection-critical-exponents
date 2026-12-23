import Riesz.Masks
import Riesz.Parameters

noncomputable section
namespace Riesz
open MeasureTheory UnitAddTorus
open scoped ENNReal
attribute [local instance] fourierCircleMeasure fourierCircleProb

variable {d : ℕ}

def piece (c : Coeff d) (j : Fin d) :=
  keep (Finset.univ.filter (· < j)) (negCoord j c)

lemma piece_apply (c : Coeff d) (j : Fin d) (k : Freq d) :
    piece c j k = if (∀ i, i < j → 0 ≤ k i) ∧ k j < 0 then c k else 0 := by
  simp [piece, keep_apply, negCoord, Finsupp.filter_apply, ite_and]

theorem sum_pieces (c : Coeff d) : ∑ j, piece c j = c - posPart c := by
  ext k
  rw [Finsupp.finset_sum_apply, Finsupp.sub_apply, posPart, Finsupp.filter_apply]
  by_cases hk : ∀ i, 0 ≤ k i
  · simp [piece_apply, hk, fun i => not_lt.mpr (hk i)]
  rw [if_neg hk, sub_zero]
  push Not at hk
  let S := Finset.univ.filter (fun i => k i < 0)
  have hs : S.Nonempty := by obtain ⟨i,hi⟩ := hk; exact ⟨i,by simp [S,hi]⟩
  let j := S.min' hs
  have hj : k j < 0 := (Finset.mem_filter.mp (S.min'_mem hs)).2
  have hmin : ∀ i, k i < 0 → j ≤ i :=
    fun i hi => S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · apply (piece_apply c j k).trans
    exact if_pos ⟨fun i hi => le_of_not_gt (fun hn => (hmin i hn).not_gt hi),hj⟩
  · intro i _ hi
    rw [piece_apply, if_neg]
    exact fun h => hj.not_ge (h.1 j ((hmin i h.2).lt_of_ne (Ne.symm hi)))

def evalAt (x : Torus d) := Finsupp.linearCombination ℂ (fun i : Freq d => mFourier i x)

lemma evalAt_eq (x : Torus d) (c : Coeff d) : evalAt x c = trig c x := by
  simp [evalAt, Finsupp.linearCombination_apply, Finsupp.sum, trig]

theorem split_pieces (c : Coeff d) (x : Torus d) :
    trig c x - trig (posPart c) x = ∑ j, trig (piece c j) x := by
  simp only [← evalAt_eq, ← map_sum, sum_pieces, map_sub]

theorem piece_orbit (c : Coeff d) (j : Fin d) :
    HasAnalyticOrbits (Haar d) (fun z => star (trig (piece c j) z) * trig (posPart c) z) := by
  apply mFourier_product_analyticOrbits
  · intro k hk
    by_contra! h
    have hp := Finsupp.mem_support_iff.mp hk
    rw [piece_apply, if_neg (fun a => h.not_gt a.2)] at hp
    contradiction
  · intro k hk
    rw [posPart, Finsupp.support_filter, Finset.mem_filter] at hk
    exact hk.2 j

theorem dropAt_diff (c : Coeff d) (j : Fin d) : dropAt j (c - posPart c) = negCoord j c := by
  ext k
  simp only [dropAt_eq, negCoord, Finsupp.filter_apply, Finsupp.sub_apply, posPart]
  by_cases h : k j < 0
  · simp [h, show ¬ (∀ i, 0 ≤ k i) from (fun hk => h.not_ge (hk j))]
  · simp [h]

theorem trig_diff (c : Coeff d) : trig (c - posPart c) =
    fun x => trig c x - trig (posPart c) x := by
  ext x
  simp only [← evalAt_eq, map_sub]

theorem trig_negCoord (c : Coeff d) (j : Fin d) : trig (negCoord j c) =
    fun x => trig c x - trig (coord j c) x := by
  funext x
  exact eq_sub_of_add_eq (by rw [add_comm, trig_split])

theorem keep_insert_left (s : Finset (Fin d)) (j : Fin d) (c : Coeff d) :
    keep (insert j s) c = keep s (coord j c) := by
  ext k
  by_cases h : 0 ≤ k j <;> simp [keep_apply, coord, h]

def CoordinateEstimate (d : ℕ) : Prop :=
  ∀ q : ℝ, 1 < q → q < 2 → ∀ (c : Coeff d) (j : Fin d),
    eLpNorm (trig (coord j c)) (ENNReal.ofReal (b q)) (Haar d) ≤
      eLpNorm (trig c) (ENNReal.ofReal q) (Haar d)

theorem keep_contraction (hc : CoordinateEstimate d) (s : Finset (Fin d))
    (hs : 1 ≤ s.card) {q : ℝ} (hl : q₀ s.card < q) (hu : q < 2) (c : Coeff d) :
    eLpNorm (trig (keep s c)) (ENNReal.ofReal (a s.card q)) (Haar d) ≤
      eLpNorm (trig c) (ENNReal.ofReal q) (Haar d) := by
  induction s using Finset.induction_on generalizing q c with
  | empty => simp at hs
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj] at hl ⊢
    have hs' : 1 ≤ q₀ (s.card+1) := by
      rw [q₀, le_div_iff₀ (by positivity)]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) s.card]
    have hq := hs'.trans_lt hl
    by_cases hz : s.card = 0
    · rw [Finset.card_eq_zero.mp hz, keep_insert, keep_empty]
      simp only [Finset.card_empty, zero_add]
      have he : a 1 q = b q := by
        have : 0 < q := by linarith
        unfold a b
        push_cast
        rw [show 2 + 1*(q-2) = q by ring]
        field_simp
        ring
      rw [he]
      exact hc q hq hu c j
    have hp : 1 ≤ s.card := by omega
    have h0 : 0 < q₀ (s.card+1) := by linarith
    have hb := b_mono h0 (h0.trans hl) hl
    rw [b_threshold hp] at hb
    rw [a_succ hp hl.le, keep_insert_left]
    exact (ih hp hb ((b_strict (h0.trans hl) hu.ne).trans hu) _).trans (hc q hq hu c j)

theorem remaining_contraction {n : ℕ} (hc : CoordinateEstimate (n+1)) (hn : 1 ≤ n)
    (t : ℝ) (ht : q₀ n < t) (hu : t < 2) (c : Coeff (n+1)) (j : Fin (n+1)) :
    eLpNorm (trig (posPart c)) (ENNReal.ofReal (a n t)) (Haar (n+1)) ≤
      eLpNorm (trig (coord j c)) (ENNReal.ofReal t) (Haar (n+1)) := by
  have he : (Finset.univ.erase j).card = n := by simp
  have h := keep_contraction hc (Finset.univ.erase j) (by omega) (by rwa [he]) hu (coord j c)
  rw [he, ← keep_insert_left, Finset.insert_erase (Finset.mem_univ _), keep_univ] at h
  exact h

end Riesz
