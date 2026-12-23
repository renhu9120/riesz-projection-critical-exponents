import Riesz.Pieces
import Riesz.Products
import Riesz.Duality
import Riesz.Marginal

/-! Assembly on the actual probability torus. -/
noncomputable section
namespace Riesz
open MeasureTheory Set
open scoped ENNReal
attribute [local instance] fourierCircleMeasure fourierCircleProb

theorem bounded_low (d : ℕ) : LowerBounded d := by
  intro q hq hq2
  obtain ⟨C,hC,h⟩ := coord_strong (d := d) hq hq2 1 zero_lt_one
  exact products_sameBound hq.le hq2.le hC (h q ⟨le_rfl,le_rfl⟩)

theorem torus_inputs {d : ℕ} (hd : 3 ≤ d+1) {r s : ℝ} (hr1 : 1 < r) (hs2 : s < 2) :
    ∃ K : ℝ, 0 ≤ K ∧ UniformInputs (Haar (d+1)) r s K
      trig (fun c => trig (posPart c)) (fun c j => trig (coord j c))
      (fun c j => trig (piece c j)) := by
  obtain ⟨C,hC,ht⟩ := coord_strong (d := d+1) hr1 hs2 1 zero_lt_one
  have hp (q : ℝ) (hq : q ∈ Icc r s) :=
    products_transport (hr1.le.trans hq.1) (hq.2.trans hs2.le) hC (ht q hq)
  have hK : 0 ≤ productK (d+1) C := zero_le_one.trans (productK_ge_one _ hC)
  have hdata : UniformInputs (Haar (d+1)) r s (productK (d+1) C)
      trig (fun c => trig (posPart c)) (fun c j => trig (coord j c))
      (fun c j => trig (piece c j)) := by
    refine ⟨trig_cont, fun _ => trig_cont _, fun _ _ => trig_cont _, fun _ _ => trig_cont _,
      split_pieces, piece_orbit, ?_, ?_, ?_, coord_strong hr1 hs2, ?_⟩
    · intro q hq c j
      have h := (hp q hq).2 j (c - posPart c)
      rw [dropAt_diff, trig_diff, trig_negCoord] at h
      exact h
    · intro q hq c j
      have h := (hp q hq).1 (Finset.univ.filter (· < j)) (negCoord j c)
      rw [trig_negCoord] at h
      exact h
    · intro q hq c hn j
      exact coord_deficit (hr1.trans_le hq.1) (hq.2.trans_lt hs2) c hn j
    · exact remaining_contraction (fun _ => coord_contraction) (by omega)
  exact ⟨_,hK,hdata⟩

theorem low_polynomials {d : ℕ} (hd : 3 ≤ d+1) : PolyLow (d+1) := by
  intro s hs hs2
  obtain ⟨r,hr,hrs⟩ := exists_between ((q₀_bounds hd).1.trans_le hs)
  have hr1 : 1 < r := by linarith
  obtain ⟨K,hK,hdata⟩ := torus_inputs hd hr1 hs2
  obtain ⟨q,p,hq,hqs,hpa,hp0,hpq,hc⟩ := uniform_trig_contraction hdata hd hs hs2 hr hrs hK
  refine ⟨q,p,hr1.trans hq,hqs,hpa,hp0,hpq,?_⟩
  simpa only [PolyBound, ENNReal.ofReal_one, one_mul] using hc

/-- The strict rectangles, including the lower endpoint and the infinite input. -/
theorem strict_rectangles : ManuscriptTheorem := by
  intro d hd
  cases d with
  | zero => omega
  | succ d => exact full_of_low hd (bounded_low _) (low_polynomials hd)

/-- In particular the conjectured exponent 5/2 is strictly exceeded. -/
theorem three_four : ThreeFour :=
  three_four_of_low (bounded_low 3) (low_polynomials (d := 2) le_rfl)

end Riesz
