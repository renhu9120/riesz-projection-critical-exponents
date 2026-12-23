import Riesz.FourthLoss
import Riesz.Pieces
import Riesz.TransportLimit

/-!
# Intermediate moments for the independent three-dimensional argument

Use the fourth-power identity, coefficient disjointness, and only the weak
tail estimate for the marginal pieces. No low-exponent contraction is needed.
-/

noncomputable section
namespace Riesz

open MeasureTheory Set
attribute [local instance] fourierCircleMeasure fourierCircleProb

def AppendixWeakTail : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ C : ℝ, 0 < C ∧ ∀ c : Coeff 3,
    (∫ z, ‖trig c z‖^4 ∂Haar 3) = 1 → ∀ j : Fin 3,
    (Haar 3).real {z | τ < |‖trig c z‖ - 1| + ‖trig (negCoord j c) z‖} ≤
      C * (1 - ∫ z, ‖trig (posPart c) z‖^(5/2 : ℝ) ∂Haar 3)

private theorem app_int {g : Torus 3 → ℝ} (hg : Continuous g) :
    Integrable g (Haar 3) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem app_keep_two (s : Finset (Fin 3)) (c : Coeff 3) :
    (∫ z, ‖trig (keep s c) z‖^2 ∂Haar 3) ≤ ∫ z, ‖trig c z‖^2 ∂Haar 3 := by
  apply hasSum_le _ (trig_parseval _) (trig_parseval _)
  intro k
  rw [keep_apply]
  split
  · exact le_rfl
  · simp

private theorem app_keep_four_aux (s : Finset (Fin 3)) (c : Coeff 3) :
    (∫ z, ‖trig (keep s c) z‖^4 ∂Haar 3) ≤ 8^s.card * ∫ z, ‖trig c z‖^4 ∂Haar 3 := by
  induction s using Finset.induction_on with
  | empty => simp [keep_empty]
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj,keep_insert,pow_succ',mul_assoc]
    have hp := power_four_bound (trig_cont _) (trig_cont _) (trig_orbit j (keep s c))
    simp only [trig_split] at hp
    have hnn : 0 ≤ ∫ z, ‖trig (negCoord j (keep s c)) z‖^4 ∂Haar 3 :=
      integral_nonneg fun _ => by positivity
    exact ((le_add_of_nonneg_right hnn).trans hp).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem app_keep_four (s : Finset (Fin 3)) (c : Coeff 3) :
    (∫ z, ‖trig (keep s c) z‖^4 ∂Haar 3) ≤ 512 * ∫ z, ‖trig c z‖^4 ∂Haar 3 := by
  apply (app_keep_four_aux s c).trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => by positivity)
  have h : s.card ≤ 3 := by simpa using Finset.card_le_univ s
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) h).trans (by norm_num)

private theorem app_f_two (c : Coeff 3) (hn : (∫ z, ‖trig c z‖^4 ∂Haar 3) = 1) :
    (∫ z, ‖trig c z‖^2 ∂Haar 3) ≤ 1 := by
  have h0 : 0 ≤ ∫ z, (‖trig c z‖^2 - 1)^2 ∂Haar 3 :=
    integral_nonneg fun _ => sq_nonneg _
  rw [variance_four (trig_cont c) hn] at h0
  linarith

private theorem app_g_two_le (c : Coeff 3) :
    (∫ z, ‖trig (posPart c) z‖^2 ∂Haar 3) ≤ ∫ z, ‖trig c z‖^2 ∂Haar 3 := by
  simpa only [keep_univ] using app_keep_two Finset.univ c

theorem appendix_E_nonneg (c : Coeff 3) (hn : (∫ z, ‖trig c z‖^4 ∂Haar 3) = 1) :
    0 ≤ 1 - ∫ z, ‖trig (posPart c) z‖^2 ∂Haar 3 :=
  sub_nonneg.mpr ((app_g_two_le c).trans (app_f_two c hn))

private theorem app_neg_second (c : Coeff 3) (j : Fin 3)
    (hn : (∫ z, ‖trig c z‖^4 ∂Haar 3) = 1) :
    (∫ z, ‖trig (negCoord j c) z‖^2 ∂Haar 3) ≤
      1 - ∫ z, ‖trig (posPart c) z‖^2 ∂Haar 3 := by
  rw [le_sub_iff_add_le]
  refine le_trans ?_ (app_f_two c hn)
  refine hasSum_le ?_ ((trig_parseval _).add (trig_parseval _)) (trig_parseval _)
  intro k
  simp only [negCoord,posPart,Finsupp.filter_apply]
  by_cases hk : ∀ i, 0 ≤ k i
  · simp [hk,not_lt.mpr (hk j)]
  simp only [if_neg hk,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
  split
  · exact le_rfl
  · simp

theorem appendix_piece_second (c : Coeff 3) (j : Fin 3)
    (hn : (∫ z, ‖trig c z‖^4 ∂Haar 3) = 1) :
    (∫ z, ‖trig (piece c j) z‖^2 ∂Haar 3) ≤
      1 - ∫ z, ‖trig (posPart c) z‖^2 ∂Haar 3 :=
  (app_keep_two _ _).trans (app_neg_second c j hn)

theorem appendix_piece_fourth (c : Coeff 3) (j : Fin 3)
    (hn : (∫ z, ‖trig c z‖^4 ∂Haar 3) = 1) :
    (∫ z, ‖trig (piece c j) z‖^4 ∂Haar 3) ≤
      6144 * (1 - ∫ z, ‖trig (posPart c) z‖^2 ∂Haar 3) := by
  unfold piece
  apply (app_keep_four _ _).trans
  linarith only [trig_fourth_loss c j hn]

private theorem app_real {t : ℝ} (ht : 0 ≤ t) :
    |t-1|^2 ≤ (t^2-1)^2 ∧ |t-1|^4 ≤ (t^2-1)^2 := by
  have h : (t^2-1)^2 = (t-1)^2*(t+1)^2 := by ring
  rw [h,sq_abs,show |t-1|^4 = (t-1)^2*(t-1)^2 by rw [Even.pow_abs (by decide : Even 4)]; ring]
  exact ⟨le_mul_of_one_le_right (sq_nonneg _) (by nlinarith),
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)⟩

theorem appendix_input_second (c : Coeff 3) (hn : (∫ z, ‖trig c z‖^4 ∂Haar 3) = 1) :
    (∫ z, |‖trig c z‖-1|^2 ∂Haar 3) ≤
      2 * (1 - ∫ z, ‖trig (posPart c) z‖^2 ∂Haar 3) := by
  have hc := trig_cont c
  have h := integral_mono (μ := Haar 3) (f := fun z => |‖trig c z‖-1|^2)
    (g := fun z => (‖trig c z‖^2-1)^2) (app_int (by fun_prop)) (app_int (by fun_prop))
    (fun z => (app_real (norm_nonneg _)).1)
  rw [variance_four hc hn] at h
  linarith only [h,app_g_two_le c]

theorem appendix_input_fourth (c : Coeff 3) (hn : (∫ z, ‖trig c z‖^4 ∂Haar 3) = 1) :
    (∫ z, |‖trig c z‖-1|^4 ∂Haar 3) ≤
      2 * (1 - ∫ z, ‖trig (posPart c) z‖^2 ∂Haar 3) := by
  have hc := trig_cont c
  have h := integral_mono (μ := Haar 3) (f := fun z => |‖trig c z‖-1|^4)
    (g := fun z => (‖trig c z‖^2-1)^2) (app_int (by fun_prop)) (app_int (by fun_prop))
    (fun z => (app_real (norm_nonneg _)).2)
  rw [variance_four hc hn] at h
  linarith only [h,app_g_two_le c]

private theorem app_neg_transport (c : Coeff 3) (j : Fin 3) :
    PowerTransport (Haar 3) 2 512 (trig (negCoord j c)) (trig (piece c j)) := by
  let s := Finset.univ.filter (fun i : Fin 3 => i < j)
  have hm (w : Coeff 3) : (∫ z, ‖trig (keep s w) z‖^2 ∂Haar 3) ≤
      512 * (∫ z, ‖trig w z‖^2 ∂Haar 3) :=
    (app_keep_two s w).trans (le_mul_of_one_le_left
      (integral_nonneg fun _ => sq_nonneg _) (by norm_num))
  exact powerTransport_trig (keep s) (by norm_num) le_rfl (by norm_num)
    hm (app_keep_four s) (by simpa only [Real.rpow_two] using hm) _

private theorem app_tail_square {Y : Torus 3 → ℝ} {δ : ℝ} (hY : Continuous Y) :
    δ^2 * (∫ z in {z | δ < Y z}, Y z^2 ∂Haar 3) ≤
      δ^4 * (∫ z, Y z^4 ∂Haar 3) + (Haar 3).real {z | δ < Y z} := by
  let S := {z | δ < Y z}
  have h4 := app_int (hY.pow 4)
  have h2 := app_int (hY.pow 2)
  have ht := integral_mono (μ := (Haar 3).restrict S)
    (f := fun z => δ^2 * Y z^2) (g := fun z => δ^4 * Y z^4 + 1)
    (h2.integrableOn.const_mul _)
    ((h4.integrableOn.const_mul _).add (integrable_const _))
    (fun z => by nlinarith only [sq_nonneg (δ^2 * Y z^2-1),sq_nonneg (δ*Y z)])
  rw [integral_add (h4.integrableOn.const_mul _) (integrable_const _),
    integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul,mul_one] at ht
  refine ht.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral h4
    (Filter.Eventually.of_forall fun z => by positivity)) (by positivity)

private theorem app_split_point {X a b δ : ℝ} (hX : 0 ≤ X) (hs : X ≤ a+b) :
    δ * X^3 ≤ δ^2 * (X^2+X^4) + 16*a^4 + 4*b^2 := by
  rcases le_total X (2*a) with h|h
  · have h' := pow_le_pow_left₀ hX h 4
    linarith only [h',sq_nonneg (δ*X-X^2),sq_nonneg (δ*X),sq_nonneg (δ*X^2),
      sq_nonneg b, sq_nonneg (X^2)]
  · have h' := pow_le_pow_left₀ hX (show X ≤ 2*b by linarith) 2
    linarith only [h',sq_nonneg (δ*X^2-X),sq_nonneg (δ*X),sq_nonneg (δ*X^2),
      sq_nonneg (a^2),sq_nonneg X]

private theorem app_split_integral {v : Torus 3 → ℂ} {a b : Torus 3 → ℂ} (δ : ℝ)
    (hv : Continuous v) (hs : ∀ᵐ z ∂Haar 3, v z = a z + b z)
    (ha : Integrable (fun z => ‖a z‖^4) (Haar 3))
    (hb : Integrable (fun z => ‖b z‖^2) (Haar 3)) :
    δ * (∫ z, ‖v z‖^3 ∂Haar 3) ≤
      δ^2 * ((∫ z, ‖v z‖^2 ∂Haar 3) + ∫ z, ‖v z‖^4 ∂Haar 3) +
      16 * (∫ z, ‖a z‖^4 ∂Haar 3) + 4 * (∫ z, ‖b z‖^2 ∂Haar 3) := by
  have hv2 := app_int (hv.norm.pow 2)
  have hv3 := app_int (hv.norm.pow 3)
  have hv4 := app_int (hv.norm.pow 4)
  have h1 : Integrable (fun z => δ^2 * (‖v z‖^2+‖v z‖^4)) (Haar 3) :=
    (hv2.add hv4).const_mul _
  have h := integral_mono_ae (μ := Haar 3) (f := fun z => δ * ‖v z‖^3)
    (g := fun z => δ^2 * (‖v z‖^2 + ‖v z‖^4) + 16*‖a z‖^4 + 4*‖b z‖^2)
    (hv3.const_mul _) ((h1.add (ha.const_mul _)).add (hb.const_mul _))
    (hs.mono fun z hz => app_split_point (norm_nonneg (v z))
      (show ‖v z‖ ≤ ‖a z‖+‖b z‖ by rw [hz]; exact norm_add_le _ _))
  have h2 : Integrable
      (fun z => δ^2 * (‖v z‖^2 + ‖v z‖^4) + 16*‖a z‖^4) (Haar 3) :=
    h1.add (ha.const_mul _)
  rw [integral_const_mul,integral_add h2 (hb.const_mul _),
    integral_add h1 (ha.const_mul _), integral_const_mul,integral_const_mul,
    integral_const_mul,integral_add hv2 hv4] at h
  exact h


private theorem app_neg_low {v : Torus 3 → ℂ} {δ : ℝ} (hv : Continuous v) :
    (∫ z in {z | ‖v z‖ ≤ δ}, ‖v z‖^4 ∂Haar 3) ≤
      δ^2 * (∫ z, ‖v z‖^2 ∂Haar 3) := by
  have hi := app_int (hv.norm.pow 2)
  have hS : MeasurableSet {z | ‖v z‖ ≤ δ} := measurableSet_le hv.norm.measurable measurable_const
  apply le_trans (setIntegral_mono_on (app_int (hv.norm.pow 4)).integrableOn
    (hi.const_mul (δ^2)).integrableOn hS ?_)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
      (Filter.Eventually.of_forall fun z => by positivity)) (by positivity)
  · intro z hz
    change ‖v z‖ ≤ δ at hz
    change ‖v z‖^4 ≤ δ^2 * ‖v z‖^2
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2)
      (sq_nonneg ‖v z‖)]

theorem appendix_piece_third (ht : AppendixWeakTail) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : Coeff 3, (∫ z, ‖trig c z‖^4 ∂Haar 3) = 1 →
      ∀ j : Fin 3, (∫ z, ‖trig (piece c j) z‖^3 ∂Haar 3) ≤
        ε * (1 - ∫ z, ‖trig (posPart c) z‖^2 ∂Haar 3) +
        C * (1 - ∫ z, ‖trig (posPart c) z‖^(5/2 : ℝ) ∂Haar 3) := by
  let δ := min 1 (ε/40000)
  have hd : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨W,hW,hweak⟩ := ht δ hd
  refine ⟨2048*W/δ^3, by positivity, ?_⟩
  intro c hn j
  let E := 1 - ∫ z, ‖trig (posPart c) z‖^2 ∂Haar 3
  let D := 1 - ∫ z, ‖trig (posPart c) z‖^(5/2 : ℝ) ∂Haar 3
  let h := trig (negCoord j c)
  let k := trig (piece c j)
  have hE : 0 ≤ E := appendix_E_nonneg c hn
  have hh : Continuous h := trig_cont _
  have hk : Continuous k := trig_cont _
  have hw : (Haar 3).real {z | δ < ‖h z‖} ≤ W*D := by
    apply le_trans _ (hweak c hn j)
    exact measureReal_mono (fun z hz =>
      lt_of_lt_of_le (show δ < ‖h z‖ from hz)
        (le_add_of_nonneg_left (abs_nonneg (‖trig c z‖ - 1))))
  obtain ⟨a,b,hs,_,ha4,hb2,_,ha,hb⟩ := app_neg_transport c j δ hd (min_le_left _ _)
  simp only [Real.rpow_two] at hb2 hb
  have ia : (∫ z, ‖a z‖^4 ∂Haar 3) ≤ 512 * (δ^2 * E) :=
    ha.trans (mul_le_mul_of_nonneg_left ((app_neg_low hh).trans
      (mul_le_mul_of_nonneg_left (app_neg_second c j hn) (sq_nonneg δ))) (by norm_num))
  have ib : δ^2 * (∫ z, ‖b z‖^2 ∂Haar 3) ≤ 512 * (δ^4 * (12 * E) + W*D) := by
    have hu := (app_tail_square (δ := δ) hh.norm).trans
      (add_le_add (mul_le_mul_of_nonneg_left (trig_fourth_loss c j hn) (by positivity)) hw)
    have hb' := mul_le_mul_of_nonneg_left hb (sq_nonneg δ)
    rw [mul_left_comm] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  have hk3 : δ * (∫ z, ‖k z‖^3 ∂Haar 3) ≤ δ^2 * (E + 6144*E) +
      16 * (512 * (δ^2 * E)) + 4 * (∫ z, ‖b z‖^2 ∂Haar 3) := by
    apply (app_split_integral δ hk hs ha4 hb2).trans
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
      (appendix_piece_second c j hn) (appendix_piece_fourth c j hn)) (sq_nonneg δ))
      (mul_le_mul_of_nonneg_left ia (by norm_num))) le_rfl
  have hest : δ^3 * (∫ z, ‖k z‖^3 ∂Haar 3) ≤ ε * E * δ^3 + 2048*W*D := by
    have hδ : 40000*δ ≤ ε := by linarith [show δ ≤ ε/40000 from min_le_right _ _]
    linarith only [ib,mul_le_mul_of_nonneg_left hk3 (sq_nonneg δ),
      mul_le_mul_of_nonneg_right hδ (show 0 ≤ E*δ^3 by positivity),
      show 0 ≤ E*δ^4 by positivity]
  change (∫ z, ‖k z‖^3 ∂Haar 3) ≤ ε*E + 2048*W/δ^3 *D
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < δ^3)]
  linarith only [hest]

theorem appendix_input_third (ht : AppendixWeakTail) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : Coeff 3, (∫ z, ‖trig c z‖^4 ∂Haar 3) = 1 →
      (∫ z, |‖trig c z‖ - 1|^3 ∂Haar 3) ≤
        ε * (1 - ∫ z, ‖trig (posPart c) z‖^2 ∂Haar 3) +
        C * (1 - ∫ z, ‖trig (posPart c) z‖^(5/2 : ℝ) ∂Haar 3) := by
  let δ := ε/4
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨W,hW,hweak⟩ := ht δ hd
  refine ⟨W/δ^3,by positivity,?_⟩
  intro c hn
  let X := fun z => |‖trig c z‖ - 1|
  let E := 1 - ∫ z, ‖trig (posPart c) z‖^2 ∂Haar 3
  let D := 1 - ∫ z, ‖trig (posPart c) z‖^(5/2 : ℝ) ∂Haar 3
  let S := {z | δ < X z}
  have hX : Continuous X := ((trig_cont c).norm.sub continuous_const).abs
  have hS : MeasurableSet S := measurableSet_lt measurable_const hX.measurable
  have hw : (Haar 3).real S ≤ W*D := by
    apply le_trans _ (hweak c hn 0)
    exact measureReal_mono (fun z hz => lt_of_lt_of_le (show δ < X z from hz) (le_add_of_nonneg_right (norm_nonneg (trig (negCoord 0 c) z))))
  have h2 := app_int (hX.pow 2)
  have h3 := app_int (hX.pow 3)
  have h4 := app_int (hX.pow 4)
  have hs : Integrable (fun z => X z^2+X z^4) (Haar 3) := h2.add h4
  have hi := (integrable_const (μ := Haar 3) (1:ℝ)).indicator hS
  have hpoint (z : Torus 3) : δ^3 * X z^3 ≤
      δ^4 * (X z^2+X z^4) + S.indicator (fun _ => (1:ℝ)) z := by
    have hx : 0 ≤ X z := abs_nonneg _
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      have hh : (δ*X z)^3 ≤ (δ*X z)^4 + 1 := by
        rcases le_total (δ*X z) 1 with h|h
        · exact le_add_of_nonneg_of_le (by positivity)
            (by simpa using pow_le_pow_left₀ (by positivity) h 3)
        exact le_add_of_le_of_nonneg (pow_le_pow_right₀ h (by norm_num : 3 ≤ 4)) zero_le_one
      linarith only [hh,show 0 ≤ δ^4 * X z^2 by positivity]
    · rw [indicator_of_notMem hz]
      have hz' : X z ≤ δ := le_of_not_gt (show ¬ δ < X z from hz)
      linarith only [mul_le_mul_of_nonneg_left hz' (show 0 ≤ δ^3 * X z^2 by positivity),
        show 0 ≤ δ^4 * X z^4 by positivity]
  have h := integral_mono (f := fun z => δ^3 * X z^3)
    (g := fun z => δ^4*(X z^2 + X z^4) + S.indicator (fun _ => (1:ℝ)) z)
    (h3.const_mul _) ((hs.const_mul _).add hi) hpoint
  rw [integral_const_mul,integral_add (hs.const_mul _) hi,integral_const_mul,
    integral_add h2 h4,integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one] at h
  have hm : (∫ z, X z^2 ∂Haar 3) + (∫ z, X z^4 ∂Haar 3) ≤ 2*E + 2*E :=
    add_le_add (appendix_input_second c hn) (appendix_input_fourth c hn)
  have hest := h.trans (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) hw)
  change (∫ z, X z^3 ∂Haar 3) ≤ ε * E + W/δ^3 * D
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < δ^3)]
  unfold δ at hest ⊢
  linarith only [hest]

end Riesz

