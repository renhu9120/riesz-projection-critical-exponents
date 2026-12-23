import Riesz.Duality
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

noncomputable section
namespace Riesz
open MeasureTheory UnitAddTorus Filter Topology
open scoped ENNReal ComplexConjugate
attribute [local instance] fourierCircleMeasure fourierCircleProb

variable {d : ℕ} {q : ℝ} {f g h : Torus d → ℂ}

lemma pairing_tendsto (hq : 1 < q) (hf : MemLp f (ENNReal.ofReal q) (Haar d))
    (hh : MemLp h (ENNReal.ofReal (dual q)) (Haar d))
    {c : ℕ → Coeff d} (ht : Tendsto
      (fun n => eLpNorm (trig (c n) - h) (ENNReal.ofReal (dual q)) (Haar d)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, conj (trig (c n) x) * f x ∂Haar d) atTop
      (𝓝 (∫ x, conj (h x) * f x ∂Haar d)) := by
  haveI := (holder_dual hq).symm.ennrealOfReal
  have hi (u : Torus d → ℂ) (hu : MemLp u (ENNReal.ofReal (dual q)) (Haar d)) :
      Integrable (fun x => conj (u x) * f x) (Haar d) := hu.star.integrable_mul hf
  have ht' := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).mul_const
    (eLpNorm f (ENNReal.ofReal q) (Haar d)).toReal
  rw [ENNReal.toReal_zero, zero_mul] at ht'
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => dist_nonneg) (fun n => ?_)
  rw [dist_eq_norm, ← integral_sub (hi _ (trig_mem _ _)) (hi h hh)]
  simp_rw [← sub_mul, ← map_sub]
  exact pair_holder hq ((trig_mem _ _).sub hh) hf

theorem coeff_unique (hq : 1 < q) (hf : MemLp f (ENNReal.ofReal q) (Haar d))
    (hg : MemLp g (ENNReal.ofReal q) (Haar d))
    (he : ∀ k, mFourierCoeff f k = mFourierCoeff g k) : f =ᵐ[Haar d] g := by
  have hfi := hf.integrable (ENNReal.one_le_ofReal.mpr hq.le)
  have hgi := hg.integrable (ENNReal.one_le_ofReal.mpr hq.le)
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hfi hgi
  intro s hs _
  let w := s.indicator (fun _ => (1:ℂ))
  have hw : MemLp w (ENNReal.ofReal (dual q)) (Haar d) := (memLp_const _).indicator hs
  letI : Fact (1 ≤ ENNReal.ofReal (dual q)) :=
    ⟨ENNReal.one_le_ofReal.mpr (dual_gt_one hq).le⟩
  obtain ⟨c,hc⟩ := synth_dense _ ENNReal.ofReal_ne_top (hw.toLp w)
  have hl : Tendsto (fun n => eLpNorm (trig (c n) - w) (ENNReal.ofReal (dual q))
      (Haar d)) atTop (𝓝 0) := by
    apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ hw).mp hc).congr'
    filter_upwards with n
    apply eLpNorm_congr_ae
    filter_upwards [synth_ae (ENNReal.ofReal (dual q)) (c n)] with x hx
    simp only [Pi.sub_apply, hx]
  have ht := pairing_tendsto hq hf hw hl
  have ht' := pairing_tendsto hq hg hw hl
  have hp (n : ℕ) : (∫ x, conj (trig (c n) x) * f x ∂Haar d) =
      ∫ x, conj (trig (c n) x) * g x ∂Haar d := by
    rw [pair_trig _ hfi, pair_trig _ hgi]
    simp_rw [he]
  have hw' (v : Torus d → ℂ) :
      (∫ x, conj (w x) * v x ∂Haar d) = ∫ x in s, v x ∂Haar d := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ s <;> simp [w, hx]
  rw [← hw' f, ← hw' g]
  exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall hp)) ht'

theorem Projected.unique (hp : Projected f g) (hp' : Projected f h)
    (hq : 1 < q) (hg : MemLp g (ENNReal.ofReal q) (Haar d))
    (hh : MemLp h (ENNReal.ofReal q) (Haar d)) : g =ᵐ[Haar d] h :=
  coeff_unique hq hg hh (fun k => (hp k).trans (hp' k).symm)

end Riesz
