import Riesz.Pieces

/-! # Finite two-coordinate sharpness witnesses -/
noncomputable section
namespace Riesz.Witness

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate
attribute [local instance] Riesz.fourierCircleMeasure Riesz.fourierCircleProb

variable {d : ℕ}

/-- Frequency of the difference coordinate raised to n. -/
private def diff (d : ℕ) (n : ℤ) : Freq d :=
  fun j ↦ if j.val = 0 then n else if j.val = 1 then -n else 0

private def base (d : ℕ) : Freq d := fun j ↦ if j.val < 2 then 1 else 0
private def freq (d : ℕ) (n : ℤ) : Freq d := base d + diff d n

private lemma diff_ne (hd : 2 ≤ d) {n : ℤ} (hn : n ≠ 0) : diff d n ≠ 0 := by
  intro h
  exact hn (congrFun h ⟨0, by omega⟩)

private lemma freq_good (hd : 2 ≤ d) (n : ℤ) :
    (∀ j, 0 ≤ freq d n j) ↔ -1 ≤ n ∧ n ≤ 1 := by
  constructor
  · intro h
    have h0 : 0 ≤ 1 + n := h ⟨0, by omega⟩
    have h1 : 0 ≤ 1 + -n := h ⟨1, by omega⟩
    omega
  · intro h j
    simp only [freq, Pi.add_apply, base, diff]
    split_ifs <;> omega

private def phase (n : ℤ) (x : Torus d) : ℂ := mFourier (diff d n) x
private lemma phase_mul (m n : ℤ) (x : Torus d) :
    phase m x * phase n x = phase (m+n) x := by
  have h : diff d (m+n) = diff d m + diff d n := by
    funext i
    simp only [diff, Pi.add_apply]
    split_ifs <;> omega
  rw [phase, phase, phase, h, mFourier_add]

private lemma phase_zero (x : Torus d) : phase 0 x = 1 := by
  have h : diff d 0 = 0 := by ext; simp [diff]
  simp [phase,h,mFourier_zero]

private lemma phase_neg (n : ℤ) (x : Torus d) : phase (-n) x = conj (phase n x) := by
  have h : diff d (-n) = -diff d n := by
    funext i
    simp only [diff,Pi.neg_apply]
    split_ifs <;> omega
  rw [phase, phase, h, mFourier_neg]

private lemma unit_norm (n : Freq d) (x : Torus d) : ‖mFourier n x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe,
    Finset.prod_const_one]

variable (hd : 2 ≤ d)
include hd

def Z (_hd : 2 ≤ d) (x : Torus d) : ℂ := mFourier (base d) x
def Y (_hd : 2 ≤ d) (x : Torus d) : ℝ := 2 * (phase 1 x).im

theorem Z_cont : Continuous (Z hd) := (mFourier _).continuous
theorem Y_cont : Continuous (Y hd) :=
  continuous_const.mul (Complex.continuous_im.comp (mFourier (diff d 1)).continuous)
theorem Z_norm (x : Torus d) : ‖Z hd x‖ = 1 := unit_norm _ _
theorem Y_abs_le (x : Torus d) : |Y hd x| ≤ 2 := by
  have h := Complex.abs_im_le_norm (phase 1 x)
  have he : ‖phase 1 x‖ = 1 := unit_norm _ _
  unfold Y
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

private lemma iY (x : Torus d) :
    Complex.I * (Y hd x : ℂ) = phase 1 x - phase (-1) x := by
  rw [phase_neg]
  apply Complex.ext <;> simp [Y]
  ring

private lemma Y_sq (x : Torus d) :
    (Y hd x : ℂ)^2 = 2 - phase 2 x - phase (-2) x := by
  have h := congrArg (fun z : ℂ ↦ z^2) (iY hd x)
  dsimp only at h
  rw [mul_pow,Complex.I_sq,sub_sq, sq (phase 1 x), sq (phase (-1) x),
    mul_assoc,phase_mul,phase_mul,phase_mul] at h
  norm_num [phase_zero] at h
  linear_combination -h

private lemma Y_deviation_sq (x : Torus d) :
    ((Y hd x : ℂ)^2-2)^2 = 2 + phase 4 x + phase (-4) x := by
  rw [Y_sq]
  have h : phase 2 x * phase (-2) x = 1 := by
    rw [phase_mul,add_neg_cancel,phase_zero]
  have h1 : phase 2 x * phase 2 x = phase 4 x := by rw [phase_mul]; norm_num
  have h2 : phase (-2) x * phase (-2) x = phase (-4) x := by rw [phase_mul]; norm_num
  linear_combination 2 * h + h1 + h2

private lemma phase_integral {n : ℤ} (hn : n ≠ 0) :
    (∫ x : Torus d, phase n x ∂Haar d) = 0 := by
  have he : trig (Finsupp.single (diff d n) 1) = (phase n : Torus d → ℂ) := by
    funext x
    simp [← evalAt_eq, evalAt,phase]
  have h := trig_coeff (Finsupp.single (diff d n) 1) 0
  rw [he] at h
  rw [Finsupp.single_eq_of_ne (Ne.symm (diff_ne hd hn))] at h
  simpa [mFourierCoeff, mFourier_zero] using h

omit hd in
private lemma int_phase (n : ℤ) : Integrable (phase n) (Haar d) := by
  simpa using ((mFourier (diff d n)).continuous.continuousOn.integrableOn_compact
    (μ := Haar d) (isCompact_univ : IsCompact (Set.univ : Set (Torus d))))

theorem Y_sq_integral : (∫ x, Y hd x ^ 2 ∂Haar d) = 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow, Y_sq hd]
  have hi : Integrable (fun x ↦ 2 - phase 2 x) (Haar d) :=
    (integrable_const (2:ℂ)).sub (int_phase 2)
  rw [integral_sub hi (int_phase (-2)),
    integral_sub (integrable_const _) (int_phase 2),
    phase_integral hd (by norm_num : (2 : ℤ) ≠ 0),
    phase_integral hd (by norm_num : (-2 : ℤ) ≠ 0)]
  simp

theorem Y_four_integral : (∫ x, Y hd x ^ 4 ∂Haar d) = 6 := by
  have he (x : Torus d) : (Y hd x : ℂ)^4 =
      4 * (Y hd x : ℂ)^2 - 2 + phase 4 x + phase (-4) x := by
    linear_combination Y_deviation_sq hd x
  have hi : Integrable (fun x ↦ (Y hd x : ℂ)^2) (Haar d) := by
    simpa using (((Complex.continuous_ofReal.comp (Y_cont hd)).pow 2).continuousOn.integrableOn_compact
      (μ := Haar d) (isCompact_univ : IsCompact (Set.univ : Set (Torus d))))
  have hv : (∫ x, (Y hd x : ℂ)^2 ∂Haar d) = 2 := by
    simp_rw [← Complex.ofReal_pow, integral_complex_ofReal, Y_sq_integral hd, Complex.ofReal_ofNat]
  have hj : Integrable (fun x ↦ 4 * (Y hd x : ℂ)^2 - 2) (Haar d) :=
    (hi.const_mul _).sub (integrable_const _)
  have hk : Integrable (fun x ↦ 4 * (Y hd x : ℂ)^2 - 2 + phase 4 x) (Haar d) :=
    hj.add (int_phase _)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow, he]
  rw [integral_add hk (int_phase _), integral_add hj (int_phase _),
    integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, hv,
    phase_integral hd (by norm_num : (4 : ℤ) ≠ 0),
    phase_integral hd (by norm_num : (-4 : ℤ) ≠ 0)]
  norm_num


def input (hd : 2 ≤ d) (t e k l : ℝ) (x : Torus d) : ℂ :=
  Z hd x * (1 + Complex.I * (t:ℂ) * (Y hd x:ℂ) +
    (k:ℂ)*e*((Y hd x:ℂ)^2-2) + (l:ℂ)*(e:ℂ)^2*(((Y hd x:ℂ)^2-2)^2-2))

def output (hd : 2 ≤ d) (t : ℝ) (x : Torus d) : ℂ :=
  Z hd x * (1 + Complex.I * (t:ℂ) * (Y hd x:ℂ))

theorem input_cont (t e k l : ℝ) : Continuous (input hd t e k l) := by
  have h := Y_cont hd
  have h' := Z_cont hd
  unfold input
  fun_prop

theorem output_cont (t : ℝ) : Continuous (output hd t) := by
  have h := Y_cont hd
  have h' := Z_cont hd
  unfold output
  fun_prop

theorem input_norm_sq (t e k l : ℝ) (x : Torus d) :
    ‖input hd t e k l x‖^2 =
      (1 + k*e*(Y hd x^2-2) + l*e^2*((Y hd x^2-2)^2-2))^2 + t^2*Y hd x^2 := by
  rw [input,norm_mul,Z_norm,one_mul,Complex.sq_norm,Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im, sq]
  ring

theorem output_norm_sq (t : ℝ) (x : Torus d) :
    ‖output hd t x‖^2 = 1 + t^2*Y hd x^2 := by
  simpa [input,output] using input_norm_sq hd t 0 0 0 x

private def entry (d : ℕ) (n : ℤ) (a : ℂ) : Coeff d :=
  Finsupp.single (freq d n) a

private lemma entry_eval (n : ℤ) (a : ℂ) (x : Torus d) :
    evalAt x (entry d n a) = a * (Z hd x * phase n x) := by
  simp only [evalAt,entry,Finsupp.linearCombination_single,smul_eq_mul,Z,phase,freq,
    mFourier_add]

private lemma entry_proj (n : ℤ) (a : ℂ) :
    posPart (entry d n a) = if -1 ≤ n ∧ n ≤ 1 then entry d n a else 0 := by
  ext r
  by_cases hr : r = freq d n
  · subst r
    split <;> simp_all [posPart,entry,freq_good hd]
  · split <;> simp [posPart,entry,Finsupp.filter_apply,Finsupp.single_eq_of_ne hr]

omit hd in
private lemma pp_add (a b : Coeff d) :
    posPart (a+b) = posPart a + posPart b := Finsupp.filter_add

private def outCoeffs (_hd : 2 ≤ d) (t : ℝ) : Coeff d :=
  entry d 0 1 + entry d 1 t + entry d (-1) (-t)

private def inCoeffs (hd : 2 ≤ d) (t e k l : ℝ) : Coeff d :=
  outCoeffs hd t +
    entry d 2 (-(k:ℂ)*e) + entry d (-2) (-(k:ℂ)*e) +
    entry d 4 ((l:ℂ)*(e:ℂ)^2) + entry d (-4) ((l:ℂ)*(e:ℂ)^2)

private lemma out_eq (t : ℝ) :
    trig (outCoeffs hd t) = output hd t := by
  funext x
  simp only [← evalAt_eq, outCoeffs,map_add, entry_eval hd, phase_zero, output]
  linear_combination -((t:ℂ) * Z hd x) * (iY hd x)

private lemma in_eq (t e k l : ℝ) :
    trig (inCoeffs hd t e k l) = input hd t e k l := by
  funext x
  simp only [← evalAt_eq, inCoeffs,outCoeffs,map_add,entry_eval hd, phase_zero,input]
  rw [Y_deviation_sq, Y_sq]
  linear_combination -((t:ℂ) * Z hd x) * (iY hd x)

theorem projected (t e k l : ℝ) :
    Projected (input hd t e k l) (output hd t) := by
  have h : posPart (inCoeffs hd t e k l) = outCoeffs hd t := by
    simp only [inCoeffs,outCoeffs,pp_add,entry_proj hd]
    norm_num
  rw [← in_eq, ← out_eq, ← h]
  exact trig_projected _

end Riesz.Witness
