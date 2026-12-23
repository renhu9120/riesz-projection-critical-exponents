import Riesz.Counterexample
import Riesz.Infinity
import Riesz.Equality

/-! The critical exponent as an actual supremum, with the empty-set
convention of the manuscript, and the corresponding input threshold. -/
noncomputable section
namespace Riesz
open MeasureTheory Set
open scoped ENNReal
attribute [local instance] fourierCircleMeasure fourierCircleProb

def outputs (d : ℕ) (q : ℝ) : Set ℝ :=
  {p | (p = 0 ∧ GeometricContract d q) ∨ (0 < p ∧ Contract d q p)}

def outputsInf (d : ℕ) : Set ℝ :=
  {p | (p = 0 ∧ ∀ f : Torus d → ℂ, MemLp f ∞ (Haar d) →
          geometricMean (Haar d) (projection f) ≤ (eLpNorm f ∞ (Haar d)).toReal) ∨
    (0 < p ∧ InfinityContract d p)}

open Classical in
def cutoff (S : Set ℝ) := if S.Nonempty then sSup S else (-1 : ℝ)

def critical (d : ℕ) (q : ℝ) := cutoff (outputs d q)
def criticalInf (d : ℕ) := cutoff (outputsInf d)

variable {d : ℕ} {q p : ℝ}

theorem not_infinity_upper (hd : 2 ≤ d) (hp : 3 < p) : ¬ InfinityContract d p :=
  Witness.exclude_infinity hd hp (Witness.output_expansion hd (by linarith))

theorem upper_finite (hd : 2 ≤ d) (hq : 4/3 ≤ q) :
    4 - dual q ∈ upperBounds (outputs d q) := by
  intro p hp
  rcases hp with ⟨rfl,_⟩|⟨hp,hc⟩
  · have h : 0 < q - 1 := by linarith
    rw [sub_nonneg, dual, div_le_iff₀ h]
    linarith
  · exact le_of_not_gt fun hgt => not_contract_upper hd (by linarith) hp hgt hc

theorem upper_infinity (hd : 2 ≤ d) : 3 ∈ upperBounds (outputsInf d) := by
  intro p h
  rcases h with ⟨rfl,_⟩|⟨_,hc⟩
  · norm_num
  · exact le_of_not_gt (fun hp => not_infinity_upper hd hp hc)

theorem no_outputs (hd : 2 ≤ d) (hq : 1 ≤ q) (hl : q < 4/3) : outputs d q = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro p (⟨_,hg⟩|⟨hp,hc⟩)
  · exact not_geometric_lower hd hq hl hg
  · exact not_contract_lower hd hq hl hp hc

theorem cutoff_range {S : Set ℝ} {p l u : ℝ} (hm : p ∈ S) (hl : l < p)
    (hu : u ∈ upperBounds S) : l < cutoff S ∧ cutoff S ≤ u := by
  have hn : S.Nonempty := ⟨_,hm⟩
  rw [cutoff, if_pos hn]
  exact ⟨hl.trans_le (le_csSup ⟨_,hu⟩ hm), csSup_le hn (fun _ h => hu h)⟩

theorem critical_range (hd : 3 ≤ d) (hq : q₀ d ≤ q) (hne : q ≠ 2) :
    a d q < critical d q ∧ critical d q ≤ 4 - dual q := by
  obtain ⟨u,v,hu,huq,hv,h0,_,hc⟩ := (strict_rectangles d hd).1 q hq hne
  exact cutoff_range (Or.inr ⟨h0,hc.raise hu huq.le⟩ : v ∈ outputs d q) hv
    (upper_finite (by omega) ((q₀_bounds hd).1.le.trans hq))

theorem critical_two (hd : 2 ≤ d) : critical d 2 = 2 := by
  have hm : (2:ℝ) ∈ outputs d 2 := Or.inr ⟨by norm_num,contract_two d⟩
  have hu : (2:ℝ) ∈ upperBounds (outputs d 2) := by
    simpa only [show 4-dual 2 = 2 by norm_num [dual]] using
      upper_finite hd (by norm_num : (4:ℝ)/3 ≤ 2)
  rw [critical,cutoff,if_pos (show (outputs d 2).Nonempty from ⟨_,hm⟩)]
  exact le_antisymm (csSup_le ⟨_,hm⟩ (fun _ h => hu h)) (le_csSup ⟨_,hu⟩ hm)

theorem critical_infinity_range (hd : 3 ≤ d) :
    aInf d < criticalInf d ∧ criticalInf d ≤ 3 := by
  obtain ⟨v,hv,hc⟩ := strict_infinity hd
  have h0 : 0 < v := by linarith [aInf_high hd]
  exact cutoff_range (Or.inr ⟨h0,hc⟩ : v ∈ outputsInf d) hv (upper_infinity (by omega))

theorem minimum_input_eq (hd : 2 ≤ d) :
    qMin d = sInf {q | 1 ≤ q ∧ 0 ≤ critical d q} := by
  unfold qMin
  congr 1
  rw [admissibleInputs_eq]
  ext q
  by_cases hq : 1 ≤ q
  · by_cases hl : q < 4/3
    · have h := no_outputs hd hq hl
      have h0 : ¬ GeometricContract d q := not_geometric_lower hd hq hl
      have h1 : ¬ ∃ p, 0 < p ∧ Contract d q p := fun ⟨_,hp,hc⟩ => not_contract_lower hd hq hl hp hc
      simp [h0,h1,critical,cutoff,h]
    have hq' : 1 < q := by linarith
    simp only [mem_setOf_eq, hq', hq, and_false, or_false, true_and,critical]
    have hu := upper_finite hd (le_of_not_gt hl)
    constructor
    · intro h
      obtain ⟨p,hp⟩ : (outputs d q).Nonempty := by
        rcases h with hg|⟨p,hp,hc⟩
        · exact ⟨0,Or.inl ⟨rfl,hg⟩⟩
        · exact ⟨p,Or.inr ⟨hp,hc⟩⟩
      have hp' : 0 ≤ p := hp.elim (fun h => h.1.ge) (fun h => h.1.le)
      rw [cutoff,if_pos (show (outputs d q).Nonempty from ⟨_,hp⟩)]
      exact hp'.trans (le_csSup ⟨_,hu⟩ hp)
    · intro h
      by_cases hn : (outputs d q).Nonempty
      · obtain ⟨p,⟨_,hg⟩|⟨hp,hc⟩⟩ := hn
        · exact Or.inl hg
        · exact Or.inr ⟨p,hp,hc⟩
      · rw [cutoff,if_neg hn] at h
        linarith
  · simp [hq,not_lt.mpr (le_of_not_ge hq)]

theorem minimum_input_range (hd : 3 ≤ d) :
    4/3 ≤ qMin d ∧ qMin d < q₀ d := by
  refine ⟨?_,strict_rectangles.qMin_lt hd⟩
  obtain ⟨u,v,hu,_,_,_,_,hg⟩ := strict_rectangles.geometric_below hd
  apply le_csInf (show (admissibleInputs d False).Nonempty from ⟨u,Or.inl ⟨hu,hg⟩⟩)
  rintro q (⟨hq,hqg⟩|⟨_,h⟩)
  · exact le_of_not_gt (fun hl => not_geometric_lower (by omega) hq.le hl hqg)
  · contradiction

theorem three_ranges :
    (5/2 < critical 3 4 ∧ critical 3 4 ≤ 8/3) ∧
    (8/3 < criticalInf 3 ∧ criticalInf 3 ≤ 3) ∧ (4/3 ≤ qMin 3 ∧ qMin 3 < 3/2) := by
  have hd : 3 ≤ 3 := le_rfl
  have h := critical_range hd (by rw [q₀_three]; norm_num : q₀ 3 ≤ 4) (by norm_num)
  rw [a3_four,show 4-dual 4 = 8/3 by norm_num [dual]] at h
  exact ⟨h,by simpa only [a3_inf] using critical_infinity_range hd,
    by simpa only [q₀_three] using minimum_input_range hd⟩

end Riesz
