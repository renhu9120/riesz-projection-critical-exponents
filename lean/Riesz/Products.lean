import Riesz.TransportLimit
import Riesz.Power
import Riesz.Masks

/-!
# Uniform bounds for the coordinate masks

The threshold-one strong tail estimate controls the q moment. Orthogonality
controls the second and fourth moments. Iteration costs at most d factors.
-/

noncomputable section
namespace Riesz
open MeasureTheory UnitAddTorus
open scoped ENNReal
attribute [local instance] fourierCircleMeasure fourierCircleProb

variable {d : ℕ} {q C : ℝ}

def productK (d : ℕ) (C : ℝ) := (9 + 5*C)^(d+1)

theorem productK_ge_one (d : ℕ) (hc : 0 ≤ C) : 1 ≤ productK d C :=
  one_le_pow₀ (by linarith : 1 ≤ 9 + 5*C)

private theorem products_q_pair (hq : 1 ≤ q) (hu : q ≤ 2) (hc : 0 ≤ C)
    (ht : ∀ c : Coeff d, (∫ z, ‖trig c z‖^q ∂Haar d) = 1 → ∀ j,
      StrongTail (Haar d) q 1 C (trig c) (trig (coord j c))) (c : Coeff d) (j : Fin d) :
    (∫ z, ‖trig (coord j c) z‖^q ∂Haar d) + (∫ z, ‖trig (negCoord j c) z‖^q ∂Haar d) ≤
    (9 + 5*C) * (∫ z, ‖trig c z‖^q ∂Haar d) := by
  have hs : ∀ z, trig c z - trig (coord j c) z = trig (negCoord j c) z :=
    fun z => sub_eq_of_eq_add' (trig_split j c z).symm
  have H := power_q_bound (trig_cont (coord j c)) (trig_cont (negCoord j c))
    (trig_orbit j c) (by linarith : 0 < q) hu (C := C)
  simp_rw [trig_split] at H
  apply H
  intro a ha hn
  have ha1 := uniform_trig_smul c a ha
  have ha2 : coord j (a • c) = a • coord j c := Finsupp.filter_smul
  have h := ht (a • c) (by simpa only [ha1, Pi.smul_apply] using hn) j
  unfold StrongTail at h
  simp only [ha1,ha2,uniform_trig_smul _ _ ha,Pi.smul_apply, ← smul_sub,hs] at h
  have h2 : 0 ≤ ∫ z, ‖a • trig (coord j c) z‖ ^ (b q) ∂Haar d :=
    integral_nonneg fun _ => by positivity
  exact h.trans (by nlinarith only [mul_nonneg hc h2])

private theorem products_keep_iter {L : ℝ} (p : ℝ)
    (hL : 1 ≤ L)
    (hcoord : ∀ (c : Coeff d) (j : Fin d),
      (∫ z, ‖trig (coord j c) z‖^p ∂Haar d) ≤ L * (∫ z, ‖trig c z‖^p ∂Haar d))
    (s : Finset (Fin d)) (c : Coeff d) :
    (∫ z, ‖trig (keep s c) z‖^p ∂Haar d) ≤ L^(s.card) * (∫ z, ‖trig c z‖^p ∂Haar d) := by
  induction s using Finset.induction_on with
  | empty => simp [keep_empty]
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj, keep_insert, pow_succ', mul_assoc]
    exact (hcoord _ j).trans (mul_le_mul_of_nonneg_left ih (by linarith))

private def ProductsMoment (p : ℝ) (C : ℝ) (T : Coeff d →ₗ[ℂ] Coeff d) : Prop :=
  ∀ c, (∫ z, ‖trig (T c) z‖^p ∂Haar d) ≤ productK d C * (∫ z, ‖trig c z‖^p ∂Haar d)

private theorem products_of_pair (p : ℝ) (hc : 0 ≤ C)
    (hpair : ∀ (c : Coeff d) (j : Fin d),
      (∫ z, ‖trig (coord j c) z‖^p ∂Haar d) + (∫ z, ‖trig (negCoord j c) z‖^p ∂Haar d) ≤
        (9 + 5*C) * (∫ z, ‖trig c z‖^p ∂Haar d)) :
    (∀ s : Finset (Fin d), ProductsMoment p C (keep s)) ∧
    (∀ j : Fin d, ProductsMoment p C (dropAt j)) := by
  have hL : 1 ≤ 9 + 5*C := by linarith
  have hpos (c : Coeff d) : 0 ≤ ∫ z, ‖trig c z‖^p ∂Haar d :=
    integral_nonneg fun _ => by positivity
  have hcoord (c : Coeff d) (j : Fin d) :
      (∫ z, ‖trig (coord j c) z‖^p ∂Haar d) ≤ (9+5*C) * (∫ z, ‖trig c z‖^p ∂Haar d) :=
    (le_add_of_nonneg_right (hpos _)).trans (hpair c j)
  constructor
  · intro s c
    have hs : s.card ≤ d+1 := by
      exact (Finset.card_le_univ s).trans (by simp)
    exact (products_keep_iter p hL hcoord s c).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hs) (hpos c))
  · intro j c
    rw [dropAt_eq]
    exact ((le_add_of_nonneg_left (hpos _)).trans (hpair c j)).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hL (by omega : d+1 ≠ 0)) (hpos c))

private theorem products_moments (hq : 1 ≤ q) (hu : q ≤ 2) (hc : 0 ≤ C)
    (ht : ∀ c : Coeff d, (∫ z, ‖trig c z‖^q ∂Haar d) = 1 → ∀ j,
      StrongTail (Haar d) q 1 C (trig c) (trig (coord j c))) :
    ∀ p ∈ ({2,4,q} : Set ℝ),
    (∀ s : Finset (Fin d), ProductsMoment p C (keep s)) ∧
    (∀ j : Fin d, ProductsMoment p C (dropAt j)) := by
  intro p hp
  apply products_of_pair p hc
  intro c j
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · have h := power_two_identity (trig_cont _) (trig_cont _) (trig_orbit j c)
    simp only [Real.rpow_two, trig_split] at *
    exact h.le.trans (le_mul_of_one_le_left (integral_nonneg fun _ => by positivity) (by linarith))
  · have h := power_four_bound (trig_cont _) (trig_cont _) (trig_orbit j c)
    have h4 (a : ℝ) : a ^ (4:ℝ) = a ^ (4:ℕ) := by exact_mod_cast Real.rpow_natCast a 4
    simp only [h4,trig_split] at *
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ => by positivity))
  · exact products_q_pair hq hu hc ht c j

/-- Same K for any prefix and any negative coordinate. -/
theorem products_transport (hq : 1 ≤ q) (hu : q ≤ 2) (hc : 0 ≤ C)
    (ht : ∀ c : Coeff d, (∫ z, ‖trig c z‖^q ∂Haar d) = 1 → ∀ j,
      StrongTail (Haar d) q 1 C (trig c) (trig (coord j c))) :
    (∀ (s : Finset (Fin d)) (c : Coeff d),
      PowerTransport (Haar d) q (productK d C) (trig c) (trig (keep s c))) ∧
    (∀ (j : Fin d) (c : Coeff d),
      PowerTransport (Haar d) q (productK d C) (trig c) (trig (dropAt j c))) := by
  have hi := products_moments hq hu hc ht
  have h2 := hi 2 (by simp)
  have h4 := hi 4 (by simp)
  have hq' := hi q (by simp)
  have hK : 0 ≤ productK d C := zero_le_one.trans (productK_ge_one d hc)
  have heq (z : ℝ) : z ^ (4:ℝ) = z ^ (4:ℕ) := by exact_mod_cast Real.rpow_natCast z 4
  constructor
  · intro s
    exact powerTransport_trig (keep s) hq hu hK
      (by simpa only [ProductsMoment,Real.rpow_two] using h2.1 s)
      (by simpa only [ProductsMoment,heq] using h4.1 s) (hq'.1 s)
  · intro j
    exact powerTransport_trig (dropAt j) hq hu hK
      (by simpa only [ProductsMoment,Real.rpow_two] using h2.2 j)
      (by simpa only [ProductsMoment,heq] using h4.2 j) (hq'.2 j)

theorem products_sameBound (hq : 1 ≤ q) (hu : q ≤ 2) (hc : 0 ≤ C)
    (ht : ∀ c : Coeff d, (∫ z, ‖trig c z‖^q ∂Haar d) = 1 → ∀ j,
      StrongTail (Haar d) q 1 C (trig c) (trig (coord j c))) :
    SameBound d q := by
  have hK := productK_ge_one d hc
  have hK0 := zero_lt_one.trans_le hK
  have hq0 := zero_lt_one.trans_le hq
  refine ⟨productK d C,hK0,?_⟩
  intro c
  have h := (products_moments hq hu hc ht q (by simp)).1 Finset.univ c
  rw [keep_univ, uniform_trig_norm _ hq0,uniform_trig_norm _ hq0] at h
  haveI : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  have hfin (c : Coeff d) : eLpNorm (trig c) (ENNReal.ofReal q) (Haar d) ≠ ∞ := by
    rw [← eLpNorm_congr_ae (synth_ae (ENNReal.ofReal q) c)]
    exact Lp.eLpNorm_ne_top _
  apply (ENNReal.toReal_le_toReal (hfin _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _))).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0.le]
  apply (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg (by positivity) hq0).mp
  rw [Real.mul_rpow hK0.le ENNReal.toReal_nonneg]
  exact h.trans (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hK hq) (by positivity))

end Riesz
