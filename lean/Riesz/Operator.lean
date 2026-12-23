import Riesz.Main
import Riesz.Uniqueness

/-! An exponent-independent version of the projection on the union of
all finite Lᵠ for q > 1. Its value outside this union is irrelevant. -/
noncomputable section
namespace Riesz
open MeasureTheory UnitAddTorus
open scoped ENNReal
attribute [local instance] fourierCircleMeasure fourierCircleProb

variable {d : ℕ} {f g : Torus d → ℂ} {q p : ℝ}

lemma bounded_above_two (d : ℕ) (hq : 2 < q) : SameBound d q := by
  have hu := dual_gt_one (by linarith : 1 < q)
  have hu2 := dual_lt_two hq
  have h := dual_same hu hu2.le (bounded_low d _ hu hu2)
  rwa [dual_invol (by linarith : 1 < q)] at h

theorem projection_exists (hq : 1 < q) (hf : MemLp f (ENNReal.ofReal q) (Haar d)) :
    ∃ g, MemLp g (ENNReal.ofReal q) (Haar d) ∧ Projected f g := by
  by_cases he : q = 2
  · subst q
    obtain ⟨g,hg,hp,-⟩ := contract_two d f hf
    exact ⟨g,hg,hp⟩
  have hs : SameBound d q := (lt_or_gt_of_ne he).elim
    (bounded_low d q hq) (bounded_above_two d)
  obtain ⟨K,hK,hb⟩ := hs
  obtain ⟨g,hg,hp,-⟩ := extend_bound hq.le ⟨K,hK,hb⟩ hb f hf
  exact ⟨g,hg,hp⟩

def Realizes (f g : Torus d → ℂ) : Prop :=
  Projected f g ∧ ∃ q : ℝ, 1 < q ∧ MemLp g (ENNReal.ofReal q) (Haar d)

def projection (f : Torus d → ℂ) : Torus d → ℂ := by
  classical
  exact if h : ∃ g, Realizes f g then h.choose else 0

theorem projection_eq_of_projected (hp : Projected f g) (hq : 1 < q)
    (hg : MemLp g (ENNReal.ofReal q) (Haar d)) : projection f =ᵐ[Haar d] g := by
  have h : ∃ g, Realizes f g := ⟨g,hp,q,hq,hg⟩
  rw [projection, dif_pos h]
  obtain ⟨hs,t,ht,hm⟩ := h.choose_spec
  exact hs.unique hp (lt_min ht hq) (hm.mono_exponent (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    (hg.mono_exponent (ENNReal.ofReal_le_ofReal (min_le_right _ _)))

theorem projection_spec (hq : 1 < q) (hf : MemLp f (ENNReal.ofReal q) (Haar d)) :
    MemLp (projection f) (ENNReal.ofReal q) (Haar d) ∧ Projected f (projection f) := by
  obtain ⟨g,hg,hp⟩ := projection_exists hq hf
  have h := projection_eq_of_projected hp hq hg
  exact ⟨hg.ae_eq h.symm,fun k => (coeff_congr h k).trans (hp k)⟩

theorem projection_trig (c : Coeff d) :
    projection (trig c) =ᵐ[Haar d] trig (posPart c) :=
  projection_eq_of_projected (trig_projected c) (by norm_num : (1 : ℝ) < 2) (trig_mem _ _)

theorem projection_two (hf : MemLp f 2 (Haar d)) :
    projection f =ᵐ[Haar d] ⇑(P₂ (hf.toLp f)) := by
  have hp : Projected f (P₂ (hf.toLp f)) := by
    intro k
    rw [P₂_spec, coeff_congr hf.coeFn_toLp]
  exact projection_eq_of_projected hp (by norm_num : (1 : ℝ) < 2) (by
    rw [ENNReal.ofReal_ofNat]; exact Lp.memLp _)

theorem projection_idem (hq : 1 < q) (hf : MemLp f (ENNReal.ofReal q) (Haar d)) :
    projection (projection f) =ᵐ[Haar d] projection f := by
  obtain ⟨hg,hp⟩ := projection_spec hq hf
  apply projection_eq_of_projected _ hq hg
  intro k
  rw [hp k]
  split <;> simp

theorem Contract.apply (hc : Contract d q p) (hq : 1 < q)
    (hf : MemLp f (ENNReal.ofReal q) (Haar d)) :
    eLpNorm (projection f) (ENNReal.ofReal p) (Haar d) ≤ eLpNorm f (ENNReal.ofReal q) (Haar d) := by
  obtain ⟨g,hg,hp,hl⟩ := hc f hf
  rwa [eLpNorm_congr_ae (projection_eq_of_projected hp hq hg)]

theorem Contract.raise (hc : Contract d q p) (hq : 1 < q) {s : ℝ} (hs : q ≤ s) :
    Contract d s p := by
  intro f hf
  obtain ⟨hg,hp⟩ := projection_spec (hq.trans_le hs) hf
  have he := ENNReal.ofReal_le_ofReal hs
  exact ⟨_,hg,hp,(hc.apply hq (hf.mono_exponent he)).trans
    (eLpNorm_le_eLpNorm_of_exponent_le he hf.1)⟩

/-- A statement using a single operator for all inputs, without a Fourier
coefficient condition on the user or a boundedness assumption. -/
theorem strict_operator (hd : 3 ≤ d) (hq : q₀ d ≤ q) (hne : q ≠ 2) :
    ∃ u v : ℝ, 1 < u ∧ u < q ∧ a d q < v ∧ 0 < v ∧ v < u ∧
      ∀ f : Torus d → ℂ, MemLp f (ENNReal.ofReal u) (Haar d) →
        eLpNorm (projection f) (ENNReal.ofReal v) (Haar d) ≤ eLpNorm f (ENNReal.ofReal u) (Haar d) := by
  obtain ⟨u,v,hu,huq,hv,h0,hvu,hc⟩ := (strict_rectangles d hd).1 q hq hne
  exact ⟨u,v,hu,huq,hv,h0,hvu,fun _ hf => hc.apply hu hf⟩

theorem strict_infinity (hd : 3 ≤ d) :
    ∃ v : ℝ, aInf d < v ∧ ∀ f : Torus d → ℂ, MemLp f ∞ (Haar d) →
      eLpNorm (projection f) (ENNReal.ofReal v) (Haar d) ≤ eLpNorm f ∞ (Haar d) := by
  obtain ⟨u,v,hu,hv,_,_,hc⟩ := (strict_rectangles d hd).2
  exact ⟨v,hv,fun _ hf => (hc.apply hu (hf.mono_exponent le_top)).trans
    (eLpNorm_le_eLpNorm_of_exponent_le le_top hf.1)⟩

end Riesz
