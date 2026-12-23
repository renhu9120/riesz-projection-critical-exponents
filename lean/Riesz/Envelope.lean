import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Scalar Fu–Li envelope in logarithmic radius

The real coordinates are `x = Re z`, `y = Im z`, and `R = exp t`. Write
`B = |R+z|²`, `D = R²-|z|²`. The two mixed entries below are *half* the
real mixed derivatives, so their squared sum is exactly |F_{tz}|².
-/

noncomputable section

namespace Riesz
namespace Envelope

open Real
open scoped ContDiff

/-- Squared distance from the exceptional point on the real axis. -/
def B (t x y : ℝ) : ℝ := (exp t + x)^2 + y^2

def D (t x y : ℝ) : ℝ := (exp t)^2 - (x^2 + y^2)

def F (a b t x y : ℝ) : ℝ :=
  (a / b) * exp (-b * t) * B t x y ^ b + 1 - a / b - exp (a * t)

def A (a b t x y : ℝ) : ℝ :=
  a * exp (-b * t) * B t x y ^ (b - 1)

def Ft (a b t x y : ℝ) : ℝ := A a b t x y * D t x y - a * exp (a * t)
def Fx (a b t x y : ℝ) : ℝ := 2 * A a b t x y * (exp t + x)
def Fy (a b t x y : ℝ) : ℝ := 2 * A a b t x y * y

def K (b t x y : ℝ) : ℝ := (b - 1) * D t x y / B t x y

/-- This expression for the second radial derivative is used only at a critical point. -/
def Ftt (a b t x y : ℝ) : ℝ :=
  A a b t x y * (2 * (exp t)^2 - (a + 1) * D t x y + K b t x y * D t x y)

def Mx (a b t x y : ℝ) : ℝ :=
  A a b t x y * (K b t x y * (exp t + x) - x)

def My (a b t x y : ℝ) : ℝ :=
  A a b t x y * (K b t x y * y - y)

def Fxx (a b t x y : ℝ) : ℝ :=
  2 * A a b t x y * (1 + 2 * (b - 1) * (exp t + x)^2 / B t x y)

def Fyy (a b t x y : ℝ) : ℝ :=
  2 * A a b t x y * (1 + 2 * (b - 1) * y^2 / B t x y)

variable {a b t x y : ℝ}

theorem parameters {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) :
    let α := 2 * (1 - 1/q)
    let β := q/2
    0 < α ∧ 1/2 < β ∧ α < β ∧ α * β = 2 * β - 1 := by
  have hq0 : 0 < q := by linarith
  dsimp
  refine ⟨?_, by linarith, ?_, ?_⟩
  · have := (div_lt_one hq0).2 hq
    linarith
  · have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    field_simp
    nlinarith
  · field_simp

theorem B_nonneg (t x y : ℝ) : 0 ≤ B t x y := by
  unfold B
  positivity

theorem B_pos_of_D_pos (h : 0 < D t x y) : 0 < B t x y := by
  unfold D at h
  have he : 0 < exp t + x := by
    by_contra! hc
    nlinarith [exp_pos t, sq_nonneg y, mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ exp t - x by linarith [exp_pos t]) hc]
  unfold B
  positivity

theorem A_pos (ha : 0 < a) (h : 0 < B t x y) : 0 < A a b t x y := by
  unfold A
  positivity

private theorem replace_deriv {g : ℝ → ℝ} {d e s : ℝ}
    (h : HasDerivAt g d s) (he : d = e) : HasDerivAt g e s := he ▸ h

private theorem exp_lin (c s : ℝ) :
    HasDerivAt (fun r : ℝ => exp (c * r)) (c * exp (c * s)) s := by
  apply replace_deriv (((hasDerivAt_id' s).const_mul c).exp)
  ring

private theorem Bt (t x y : ℝ) :
    HasDerivAt (fun r => B r x y) (B t x y + D t x y) t := by
  apply replace_deriv ((((Real.hasDerivAt_exp t).add_const x).pow 2).add_const (y^2))
  unfold B D
  ring

private theorem Bx (t x y : ℝ) :
    HasDerivAt (fun u => B t u y) (2 * (exp t + x)) x := by
  apply replace_deriv ((((hasDerivAt_id' x).const_add (exp t)).pow 2).add_const (y^2))
  ring

private theorem By (t x y : ℝ) :
    HasDerivAt (fun v => B t x v) (2 * y) y := by
  apply replace_deriv (((hasDerivAt_id' y).pow 2).const_add ((exp t + x)^2))
  ring

private theorem Dt (t x y : ℝ) :
    HasDerivAt (fun r => D r x y) (2 * (exp t)^2) t := by
  apply replace_deriv (((Real.hasDerivAt_exp t).pow 2).sub_const (x^2 + y^2))
  ring

private theorem Dx (t x y : ℝ) :
    HasDerivAt (fun u => D t u y) (-(2 * x)) x := by
  apply replace_deriv ((((hasDerivAt_id' x).pow 2).add_const (y^2)).const_sub ((exp t)^2))
  ring

private theorem Dy (t x y : ℝ) :
    HasDerivAt (fun v => D t x v) (-(2 * y)) y := by
  apply replace_deriv ((((hasDerivAt_id' y).pow 2).const_add (x^2)).const_sub ((exp t)^2))
  ring

theorem F_t (hb : 0 < b) (h : 0 < B t x y) :
    HasDerivAt (fun r => F a b r x y) (Ft a b t x y) t := by
  have hs := (Bt t x y).rpow_const (p := b) (Or.inl h.ne')
  have he := ((exp_lin (-b) t).const_mul (a / b)).mul hs
  apply replace_deriv (((he.add_const 1).sub_const (a / b)).sub (exp_lin a t))
  unfold Ft A
  rw [Real.rpow_sub_one h.ne']
  field_simp
  ring

theorem F_x (hb : 0 < b) (h : 0 < B t x y) :
    HasDerivAt (fun u => F a b t u y) (Fx a b t x y) x := by
  have hs := (Bx t x y).rpow_const (p := b) (Or.inl h.ne')
  have he := hs.const_mul (a / b * exp (-b * t))
  apply replace_deriv (((he.add_const 1).sub_const (a / b)).sub_const (exp (a * t)))
  unfold Fx A
  field_simp

theorem F_y (hb : 0 < b) (h : 0 < B t x y) :
    HasDerivAt (fun v => F a b t x v) (Fy a b t x y) y := by
  have hs := (By t x y).rpow_const (p := b) (Or.inl h.ne')
  have he := hs.const_mul (a / b * exp (-b * t))
  apply replace_deriv (((he.add_const 1).sub_const (a / b)).sub_const (exp (a * t)))
  unfold Fy A
  field_simp

private theorem A_t (h : 0 < B t x y) :
    HasDerivAt (fun r => A a b r x y)
      (A a b t x y * (-1 + K b t x y)) t := by
  have hs := (Bt t x y).rpow_const (p := b - 1) (Or.inl h.ne')
  apply replace_deriv (((exp_lin (-b) t).const_mul a).mul hs)
  unfold A K
  rw [Real.rpow_sub_one h.ne' (b - 1)]
  field_simp
  ring

private theorem A_x (h : 0 < B t x y) :
    HasDerivAt (fun u => A a b t u y)
      (A a b t x y * (2 * (b - 1) * (exp t + x) / B t x y)) x := by
  have hs := (Bx t x y).rpow_const (p := b - 1) (Or.inl h.ne')
  apply replace_deriv (hs.const_mul (a * exp (-b * t)))
  unfold A
  rw [Real.rpow_sub_one h.ne' (b - 1)]
  field_simp

private theorem A_y (h : 0 < B t x y) :
    HasDerivAt (fun v => A a b t x v)
      (A a b t x y * (2 * (b - 1) * y / B t x y)) y := by
  have hs := (By t x y).rpow_const (p := b - 1) (Or.inl h.ne')
  apply replace_deriv (hs.const_mul (a * exp (-b * t)))
  unfold A
  rw [Real.rpow_sub_one h.ne' (b - 1)]
  field_simp

theorem stationary_D_pos (ha : 0 < a) (h : 0 < B t x y)
    (hs : Ft a b t x y = 0) : 0 < D t x y := by
  have hA : 0 < A a b t x y := A_pos ha h
  have hd : 0 < A a b t x y * D t x y := by
    rw [sub_eq_zero.mp hs]
    exact mul_pos ha (exp_pos _)
  exact pos_of_mul_pos_right hd hA.le

theorem Ft_t (h : 0 < B t x y) (hs : Ft a b t x y = 0) :
    HasDerivAt (fun r => Ft a b r x y) (Ftt a b t x y) t := by
  apply replace_deriv (((A_t (a := a) (b := b) h).mul (Dt t x y)).sub
    ((exp_lin a t).const_mul a))
  unfold Ftt
  unfold Ft at hs
  rw [← sub_eq_zero.mp hs]
  ring

theorem Ft_x (h : 0 < B t x y) :
    HasDerivAt (fun u => Ft a b t u y) (2 * Mx a b t x y) x := by
  apply replace_deriv (((A_x (a := a) (b := b) h).mul (Dx t x y)).sub_const
    (a * exp (a * t)))
  unfold Mx K
  ring

theorem Ft_y (h : 0 < B t x y) :
    HasDerivAt (fun v => Ft a b t x v) (2 * My a b t x y) y := by
  apply replace_deriv (((A_y (a := a) (b := b) h).mul (Dy t x y)).sub_const
    (a * exp (a * t)))
  unfold My K
  ring

theorem Fx_x (h : 0 < B t x y) :
    HasDerivAt (fun u => Fx a b t u y) (Fxx a b t x y) x := by
  apply replace_deriv (((A_x (a := a) (b := b) h).const_mul 2).mul
    ((hasDerivAt_id' x).const_add (exp t)))
  unfold Fxx
  ring

theorem Fy_y (h : 0 < B t x y) :
    HasDerivAt (fun v => Fy a b t x v) (Fyy a b t x y) y := by
  apply replace_deriv (((A_y (a := a) (b := b) h).const_mul 2).mul
    (hasDerivAt_id' y))
  unfold Fyy
  ring

theorem quarter_laplacian (h : 0 < B t x y) :
    (Fxx a b t x y + Fyy a b t x y) / 4 = b * A a b t x y := by
  unfold Fxx Fyy
  field_simp
  unfold B
  ring

/-- A polynomial form of the Fu–Li determinant identity.  All dependence on
the critical-exponent relation is isolated in the coefficient of D. -/
private theorem scalar_det (r x y a b k d v : ℝ)
    (hd : d = r^2 - (x^2+y^2)) (hv : v = (r+x)^2+y^2)
    (hk : k * v = (b-1)*d) :
    b * (2*r^2 - (a+1)*d + k*d) - ((k*(r+x)-x)^2 + (k*y-y)^2) =
    (2*b-1-a*b)*d + (2*b-1)*(x^2+y^2) := by
  have hmix : 2*((r+x)*x+y^2) = v-d := by rw [hd,hv]; ring
  have hs : (k*(r+x)-x)^2 + (k*y-y)^2 =
      k*(k*v) - k*(v-d) + (x^2+y^2) := by
    rw [← hmix,hv]
    ring
  rw [hs, mul_sub k v d, hk]
  rw [hd]
  ring

theorem hessian_det (h : 0 < B t x y) :
    Ftt a b t x y * (b * A a b t x y) - (Mx a b t x y ^ 2 + My a b t x y ^ 2) =
      A a b t x y ^ 2 * ((2*b-1-a*b) * D t x y + (2*b-1)*(x^2+y^2)) := by
  have hk : K b t x y * B t x y = (b - 1) * D t x y :=
    div_mul_cancel₀ _ h.ne'
  rw [← scalar_det (exp t) x y a b (K b t x y) (D t x y) (B t x y) rfl rfl hk]
  unfold Ftt Mx My
  ring

theorem critical_det (h : 0 < B t x y) (hc : a*b = 2*b-1) :
    Ftt a b t x y * (b * A a b t x y) - (Mx a b t x y ^ 2 + My a b t x y ^ 2) =
      A a b t x y ^ 2 * (a*b) * (x^2+y^2) := by
  rw [hessian_det h, hc]
  ring

theorem radial_pos_off_zero (ha : 0 < a) (hb : 0 < b) (hc : a*b = 2*b-1)
    (h : 0 < B t x y) (hz : 0 < x^2+y^2) : 0 < Ftt a b t x y := by
  have hA : 0 < A a b t x y := A_pos ha h
  have hp : 0 < A a b t x y ^ 2 * (a*b) * (x^2+y^2) :=
    mul_pos (mul_pos (pow_pos hA _) (mul_pos ha hb)) hz
  rw [← critical_det h hc] at hp
  have hm := add_nonneg (sq_nonneg (Mx a b t x y)) (sq_nonneg (My a b t x y))
  apply pos_of_mul_pos_left _ (mul_pos hb hA).le
  linarith only [hp, hm]

theorem radial_pos_zero (ha : 0 < a) (hab : a < b) (t : ℝ) :
    0 < Ftt a b t 0 0 := by
  have hR : 0 < exp t := exp_pos _
  have hB : B t 0 0 = (exp t)^2 := by simp [B]
  have hD : D t 0 0 = (exp t)^2 := by simp [D]
  have hK : K b t 0 0 = b - 1 := by
    unfold K
    rw [hB,hD]
    field_simp
  have hA : 0 < A a b t 0 0 := A_pos ha (by rw [hB]; positivity)
  unfold Ftt
  rw [hD,hK, show 2 * (exp t)^2 - (a+1)*(exp t)^2 + (b-1)*(exp t)^2 =
      (b-a) * (exp t)^2 by ring]
  exact mul_pos hA (mul_pos (sub_pos.mpr hab) (pow_pos hR _))

theorem radial_pos (ha : 0 < a) (hab : a < b) (hc : a*b = 2*b-1)
    (h : 0 < B t x y) : 0 < Ftt a b t x y := by
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · subst x; subst y; exact radial_pos_zero ha hab t
    · exact radial_pos_off_zero ha (ha.trans hab) hc h
        (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy))
  · exact radial_pos_off_zero ha (ha.trans hab) hc h
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y))

/-- Schur complement for the two real Hessian entries of the value function. -/
def schur (a b t x y : ℝ) : ℝ :=
  Fxx a b t x y + Fyy a b t x y -
    ((2*Mx a b t x y)^2 + (2*My a b t x y)^2) / Ftt a b t x y

theorem schur_eq (ha : 0 < a) (hab : a < b) (hc : a*b = 2*b-1)
    (h : 0 < B t x y) :
    schur a b t x y = 4 * A a b t x y ^ 2 * (a*b) * (x^2+y^2) / Ftt a b t x y := by
  have hT := radial_pos ha hab hc h
  have hl : Fxx a b t x y + Fyy a b t x y = 4 * (b * A a b t x y) := by
    linarith only [quarter_laplacian (a := a) (b := b) h]
  unfold schur
  rw [hl, eq_div_iff hT.ne']
  rw [sub_mul, div_mul_cancel₀ _ hT.ne']
  have hd := critical_det h hc
  linarith only [hd]

theorem schur_pos (ha : 0 < a) (hab : a < b) (hc : a*b = 2*b-1)
    (h : 0 < B t x y) (hz : 0 < x^2+y^2) : 0 < schur a b t x y := by
  have hA : 0 < A a b t x y := A_pos ha h
  have hT := radial_pos ha hab hc h
  have hb := ha.trans hab
  rw [schur_eq ha hab hc h]
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hA _)) (mul_pos ha hb)) hz) hT


theorem Ftt_upper (ha : 0 < a) (hb : b ≤ 1) (hD : 0 < D t x y) :
    Ftt a b t x y ≤ 2 * A a b t x y * exp t ^ 2 := by
  have h := B_pos_of_D_pos hD
  have hA : 0 < A a b t x y := A_pos ha h
  have hk : K b t x y ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) hD.le) h.le
  unfold Ftt
  rw [show 2 * A a b t x y * exp t ^ 2 = A a b t x y * (2 * exp t ^ 2) by ring]
  apply mul_le_mul_of_nonneg_left _ hA.le
  linarith only [mul_nonpos_of_nonpos_of_nonneg hk hD.le,
    mul_pos (show 0 < a + 1 by linarith) hD]

theorem B_upper (hD : 0 ≤ D t x y) : B t x y ≤ 4 * exp t ^ 2 := by
  unfold D at hD
  unfold B
  nlinarith [sq_nonneg (exp t - x), sq_nonneg y]

theorem A_lower (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D t x y) :
    a * exp ((b - 2) * t) / 4 ≤ A a b t x y := by
  have h := B_pos_of_D_pos hD
  have hlog : log (B t x y) ≤ log 4 + 2*t := by
    apply Real.log_le_iff_le_exp h |>.mpr
    rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 4), two_mul t, Real.exp_add t t]
    nlinarith only [B_upper hD.le]
  have haux : (b-2)*t - log 4 ≤ -b*t + log (B t x y)*(b-1) := by
    nlinarith only [mul_le_mul_of_nonpos_right hlog (sub_nonpos.mpr hb1),
      mul_nonneg hb.le (Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num))]
  have hexp := Real.exp_le_exp.mpr haux
  rw [Real.exp_add, Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 4)] at hexp
  unfold A
  rw [Real.rpow_def_of_pos h, mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hexp ha.le

theorem schur_radial_lower (ha : 0 < a) (hab : a < b) (hb1 : b ≤ 1)
    (hc : a*b = 2*b-1) (hD : 0 < D t x y) :
    (a^2*b/2) * (x^2+y^2) * exp ((b-4)*t) ≤ schur a b t x y := by
  have hb := ha.trans hab
  have h := B_pos_of_D_pos hD
  have hT := radial_pos ha hab hc h
  have hA : 0 < A a b t x y := A_pos ha h
  have hz : 0 ≤ x^2+y^2 := by positivity
  rw [schur_eq ha hab hc h, le_div_iff₀ hT]
  apply le_trans (mul_le_mul_of_nonneg_left (Ftt_upper ha hb1 hD) (by positivity))
  calc
    _ = 4 * A a b t x y * (a*b) * (x^2+y^2) * (a * exp ((b-2)*t) / 4) := by
        rw [show (b-2)*t = (b-4)*t + 2*t by ring, exp_add, two_mul t, Real.exp_add t t]
        ring
    _ ≤ 4 * A a b t x y * (a*b) * (x^2+y^2) * A a b t x y :=
        mul_le_mul_of_nonneg_left (A_lower ha hb hb1 hD) (by positivity)
    _ = _ := by ring


theorem radial_scale (ha : 0 < a) (hab : a < b) (hb1 : b ≤ 1)
    (hD : 0 < D t x y) (hs : Ft a b t x y = 0)
    (hsmall : 2*(x^2+y^2) ≤ exp t ^ 2) :
    exp ((b-a)*t) ≤ 8 := by
  have hl := A_lower ha (ha.trans hab) hb1 hD
  have hl' : a * exp (b*t) / 8 ≤ a * exp (a*t) := by
    calc
      _ = a * exp ((b-2)*t) / 4 * (exp t ^ 2 / 2) := by
            rw [show b*t = (b-2)*t + 2*t by ring, exp_add, two_mul t, exp_add t t]
            ring
      _ ≤ A a b t x y * D t x y :=
        mul_le_mul hl (by unfold D; linarith) (by positivity) (A_pos ha (B_pos_of_D_pos hD)).le
      _ = _ := sub_eq_zero.mp hs
  rw [sub_mul, exp_sub, div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_left _ ha
  linarith only [hl']

theorem radial_log_bound {δ : ℝ} (ha : 0 < a) (hg : 0 < δ) (hgap : δ ≤ b-a)
    (hb1 : b ≤ 1) (hD : 0 < D t x y) (hs : Ft a b t x y = 0) :
    t ≤ 1 + 8/δ + log (1+x^2+y^2) / 2 := by
  have hlog : 0 ≤ log (1+x^2+y^2) := Real.log_nonneg (by nlinarith [sq_nonneg x, sq_nonneg y])
  have hg' : 0 ≤ 8/δ := by positivity
  by_cases ht : t ≤ 0
  · linarith
  by_cases hsmall : 2*(x^2+y^2) ≤ exp t ^ 2
  · have he := radial_scale ha (show a < b by linarith) hb1 hD hs hsmall
    have hδ : t ≤ 8/δ := by
      rw [le_div_iff₀ hg]
      nlinarith only [Real.add_one_le_exp ((b-a)*t), he,
        mul_le_mul_of_nonneg_right hgap (le_of_not_ge ht)]
    linarith
  · have he : exp (2*t) ≤ exp (2 + log (1+x^2+y^2)) := by
      rw [exp_add 2, exp_log (by positivity : 0 < 1+x^2+y^2), two_mul, exp_add]
      nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp 2)
        (show 0 ≤ 1+x^2+y^2 by positivity)]
    linarith only [Real.exp_le_exp.mp he, hg']

/-- Uniform Schur lower bound, with a strictly positive constant depending
only on lower bounds for the two margins α and β−α. -/
theorem schur_uniform {δ c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ a)
    (hg : 0 < δ) (hgap : δ ≤ b-a) (hb1 : b ≤ 1)
    (hc : a*b = 2*b-1) (hD : 0 < D t x y) (hs : Ft a b t x y = 0) :
    (c^2*c/2 * exp (-4*(1 + 8/δ))) * (x^2+y^2) *
        (1+(x^2+y^2)) ^ ((b-4)/2) ≤ schur a b t x y := by
  have ha := hc0.trans_le hc1
  have hab : a < b := by linarith
  have hb := ha.trans hab
  have hl := radial_log_bound ha hg hgap hb1 hD hs
  rw [add_assoc 1 (x^2) (y^2)] at hl
  have hev : exp (-4*(1+8/δ)) * (1+(x^2+y^2))^((b-4)/2) ≤ exp ((b-4)*t) := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < 1+(x^2+y^2)), ← Real.exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonpos_left hl (show b-4 ≤ 0 by linarith),
      mul_nonneg hb.le (show 0 ≤ 1+8/δ by positivity)]
  have hcoef : c^2*c/2 ≤ a^2*b/2 := by
    have hp := mul_le_mul (pow_le_pow_left₀ hc0.le hc1 2) (hc1.trans hab.le)
      hc0.le (sq_nonneg a)
    linarith only [hp]
  calc
    _ = c^2*c/2 * (x^2+y^2) * (exp (-4*(1+8/δ)) *
          (1+(x^2+y^2))^((b-4)/2)) := by ring
    _ ≤ a^2*b/2 * (x^2+y^2) * exp ((b-4)*t) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by positivity)) hev (by positivity)
        (by positivity)
    _ ≤ _ := schur_radial_lower ha hab hb1 hc hD


open Set Filter Topology

@[local fun_prop] private theorem re_smooth : ContDiff ℝ ∞ Complex.re :=
  Complex.reCLM.contDiff

@[local fun_prop] private theorem im_smooth : ContDiff ℝ ∞ Complex.im :=
  Complex.imCLM.contDiff

private theorem exceptional_term (hb : 1/2 < b) (h : B t x y = 0) :
    HasDerivAt (fun r => B r x y ^ b) 0 t := by
  unfold B at h
  have hy : y = 0 := by nlinarith [sq_nonneg (exp t+x)]
  have hx : exp t + x = 0 := by nlinarith [sq_nonneg y]
  have ht := (hasDerivAt_abs_rpow (exp t+x) (show 1 < 2*b by linarith)).comp t
    ((Real.hasDerivAt_exp t).add_const x)
  have heq : (fun r => B r x y ^ b) =
      ((fun u : ℝ => |u| ^ (2*b)) ∘ (fun r => exp r + x)) := by
    funext r
    simp only [Function.comp_apply, B, hy, zero_pow (by decide : 2 ≠ 0), add_zero]
    rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]
  rw [heq]
  apply replace_deriv ht
  rw [hx]
  ring

/-- The exceptional point is differentiable, but cannot minimize the energy. -/
theorem F_t_all (hb : 1/2 < b) :
    HasDerivAt (fun r => F a b r x y) (Ft a b t x y) t := by
  rcases (B_nonneg t x y).eq_or_lt with h|h
  · have hz : B t x y = 0 := h.symm
    have hd : D t x y = 0 := by
      unfold B at hz
      have hy : y = 0 := by nlinarith [sq_nonneg (exp t + x)]
      have hx : x = -exp t := by nlinarith [sq_nonneg y]
      simp [D,hx,hy]
    have he := ((exp_lin (-b) t).const_mul (a / b)).mul (exceptional_term hb hz)
    apply replace_deriv (((he.add_const 1).sub_const (a / b)).sub (exp_lin a t))
    unfold Ft
    rw [hz, Real.zero_rpow (show b ≠ 0 by linarith), hd]
    ring
  · exact F_t (by linarith) h

theorem stationary_interior (ha : 0 < a) (hs : Ft a b t x y = 0) :
    0 < D t x y := by
  have hd : 0 < A a b t x y * D t x y := by
    rw [sub_eq_zero.mp hs]
    exact mul_pos ha (exp_pos _)
  have hA : 0 ≤ A a b t x y :=
    mul_nonneg (mul_pos ha (exp_pos _)).le (Real.rpow_nonneg (B_nonneg t x y) _)
  exact pos_of_mul_pos_right hd hA

/-- Multiplying F_t by exp(-αt) gives positive derivative throughout D>0. -/
def slopeScaled (a b x y t : ℝ) : ℝ := exp (-a*t) * Ft a b t x y

theorem slopeScaled_deriv (h : 0 < B t x y) :
    HasDerivAt (slopeScaled a b x y) (exp (-a*t) * Ftt a b t x y) t := by
  have hft := ((A_t (a := a) (b := b) h).mul (Dt t x y)).sub ((exp_lin a t).const_mul a)
  apply replace_deriv ((exp_lin (-a) t).mul hft)
  simp only [Pi.mul_apply, Pi.sub_apply]
  unfold Ftt
  ring

private theorem D_mono {s : ℝ} (hst : s ≤ t) : D s x y ≤ D t x y := by
  unfold D
  exact sub_le_sub (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr hst) 2) le_rfl

theorem scaled_increasing (ha : 0 < a) (hab : a < b) (hc : a*b = 2*b-1)
    {s : ℝ} (hD : 0 < D s x y) (hst : s < t) :
    slopeScaled a b x y s < slopeScaled a b x y t := by
  have hd : ∀ r ∈ Icc s t, 0 < B r x y :=
    fun _ hr => B_pos_of_D_pos (hD.trans_le (D_mono hr.1))
  have hm : StrictMonoOn (slopeScaled a b x y) (Icc s t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun r hr => (slopeScaled_deriv (a := a) (b := b) (hd r hr)).continuousAt.continuousWithinAt
    · intro r hr
      have h := hd r (interior_subset hr)
      rw [(slopeScaled_deriv (a := a) (b := b) h).deriv]
      exact mul_pos (exp_pos _) (radial_pos ha hab hc h)
  exact hm (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le) hst

theorem stationary_unique (ha : 0 < a) (hab : a < b) (hc : a*b = 2*b-1)
    {s : ℝ} (hs : Ft a b s x y = 0) (ht : Ft a b t x y = 0) : s = t := by
  rcases lt_trichotomy s t with h|h|h
  · have hlt := scaled_increasing ha hab hc (stationary_interior ha hs) h
    simp [slopeScaled,hs,ht] at hlt
  · exact h
  · have hlt := scaled_increasing ha hab hc (stationary_interior ha ht) h
    simp [slopeScaled,hs,ht] at hlt


private theorem F_zero_min (ha : 0 < a) (hab : a < b) (hb : 1/2 < b)
    (hc : a*b = 2*b-1) (s : ℝ) : F a b 0 0 0 ≤ F a b s 0 0 := by
  let g : ℝ → ℝ := fun r => F a b r 0 0
  have hg : Continuous g :=
    continuous_iff_continuousAt.mpr fun r =>
      (F_t_all (a := a) (t := r) (x := 0) (y := 0) hb).continuousAt
  have hD : ∀ t, 0 < D t 0 0 := by intro t; simp [D]; positivity
  have h0 : slopeScaled a b 0 0 0 = 0 := by simp [slopeScaled,Ft,A,B,D]
  rcases lt_or_ge s 0 with h|h
  · have hm : StrictAntiOn g (Iic 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Iic _) hg.continuousOn
      intro t ht
      rw [interior_Iic,mem_Iio] at ht
      have hlt := scaled_increasing ha hab hc (hD t) ht
      rw [h0] at hlt
      rw [show deriv g t = Ft a b t 0 0 from (F_t_all hb).deriv]
      exact neg_of_mul_neg_right hlt (exp_pos _).le
    exact (hm h.le (mem_Iic.mpr le_rfl) h).le
  · have hm : StrictMonoOn g (Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _) hg.continuousOn
      intro t ht
      rw [interior_Ici,mem_Ioi] at ht
      have hlt := scaled_increasing ha hab hc (hD 0) ht
      rw [h0] at hlt
      rw [show deriv g t = Ft a b t 0 0 from (F_t_all hb).deriv]
      exact pos_of_mul_pos_right hlt (exp_pos _).le
    exact hm.monotoneOn (mem_Ici.mpr le_rfl) h h

private theorem F_big_right (ha : 0 < a) (hab : a < b) (x y L : ℝ) :
    ∀ᶠ t in atTop, L ≤ F a b t x y := by
  have hb := ha.trans hab
  let c := a/b * (1/4 : ℝ)^b
  have hc : 0 < c := by unfold c; positivity
  have hlim := Real.tendsto_exp_atTop.comp
    (tendsto_id.atTop_mul_const (show 0 < b-a by linarith))
  have hla := Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const ha)
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (-2*x)),
    hlim.eventually (eventually_ge_atTop (2/c)),
    hla.eventually (eventually_ge_atTop (L + a/b))] with t hx h1 h2
  change 2/c ≤ exp (t * (b-a)) at h1
  change L + a/b ≤ exp (t*a) at h2
  have hr := exp_pos t
  have hl : 1/4 * exp t ^ 2 ≤ B t x y := by
    unfold B
    nlinarith [sq_nonneg y, mul_nonneg (show 0 ≤ exp t + 2*x by linarith) hr.le]
  have he : 2 * exp (a*t) ≤ a/b * exp (-b*t) * B t x y ^ b := by
    calc
      _ ≤ exp (t*(b-a)) * c * exp (a*t) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h1) (exp_pos _).le
      _ = a/b * exp (-b*t) * ((1/4 : ℝ) * exp t ^ 2)^b := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/4) (sq_nonneg _),
          ← Real.rpow_two, ← Real.rpow_mul hr.le, Real.rpow_def_of_pos hr, Real.log_exp]
        unfold c
        rw [show t*(b-a) = b*t + -(a*t) by ring, exp_add, exp_neg, neg_mul, exp_neg,
          show t*(2*b) = b*t+b*t by ring, exp_add]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hl hb.le)
        (by positivity)
  rw [mul_comm t a] at h2
  unfold F
  linarith only [he,h2]

private theorem F_big_left (ha : 0 < a) (hb : 0 < b) (hz : 0 < x^2+y^2) (L : ℝ) :
    ∀ᶠ t in atBot, L ≤ F a b t x y := by
  let c := a/b * ((x^2+y^2)/4)^b
  have hc : 0 < c := by unfold c; positivity
  have hlim := Real.tendsto_exp_atTop.comp
    (tendsto_id.atBot_mul_const_of_neg (show -b < 0 by linarith))
  filter_upwards [eventually_le_atBot (0:ℝ),
    Real.tendsto_exp_atBot.eventually (gt_mem_nhds
      (show 0 < Real.sqrt ((x^2+y^2)/4) by positivity)),
    hlim.eventually (eventually_ge_atTop ((L+a/b)/c))] with t ht hx h1
  change (L+a/b)/c ≤ exp (t * -b) at h1
  have hle : exp (a*t) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le ht)
  have hl : (x^2+y^2)/4 ≤ B t x y := by
    have hk := Real.sq_sqrt (show 0 ≤ (x^2+y^2)/4 by positivity)
    have he := pow_le_pow_left₀ (exp_pos t).le hx.le 2
    unfold B
    nlinarith [sq_nonneg (2*exp t + x),sq_nonneg y]
  have hu := (div_le_iff₀ hc).mp h1
  unfold c at hu
  rw [mul_comm t (-b)] at hu
  have hmul := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hl hb.le)
    (show 0 ≤ a/b * exp (-b*t) by positivity)
  unfold F
  linarith only [hle,hu,hmul]

theorem exists_min (ha : 0 < a) (hab : a < b) (hb : 1/2 < b)
    (hc : a*b = 2*b-1) (x y : ℝ) :
    ∃ t : ℝ, ∀ s, F a b t x y ≤ F a b s x y := by
  by_cases hz : 0 < x^2+y^2
  · have hcont : Continuous (fun s => F a b s x y) :=
      continuous_iff_continuousAt.mpr fun _ => (F_t_all hb).continuousAt
    apply hcont.exists_forall_le' 0
    rw [cocompact_eq_atBot_atTop, eventually_sup]
    exact ⟨F_big_left ha (ha.trans hab) hz _, F_big_right ha hab x y _⟩
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    subst x; subst y
    exact ⟨0,F_zero_min ha hab hb hc⟩


def minimizer (a b x y : ℝ) : ℝ := by
  classical
  exact if h : ∃ t, ∀ s, F a b t x y ≤ F a b s x y then h.choose else 0

theorem min_spec (ha : 0 < a) (hab : a < b) (hb : 1/2 < b)
    (hc : a*b = 2*b-1) (x y s : ℝ) :
    F a b (minimizer a b x y) x y ≤ F a b s x y := by
  have hm := exists_min ha hab hb hc x y
  rw [minimizer, dif_pos hm]
  exact hm.choose_spec s

theorem min_stationary (ha : 0 < a) (hab : a < b) (hb : 1/2 < b)
    (hc : a*b = 2*b-1) (x y : ℝ) :
    Ft a b (minimizer a b x y) x y = 0 := by
  have hm : IsLocalMin (fun r => F a b r x y) (minimizer a b x y) :=
    Eventually.of_forall (min_spec ha hab hb hc x y)
  exact hm.hasDerivAt_eq_zero (F_t_all hb)

theorem min_B (ha : 0 < a) (hab : a < b) (hb : 1/2 < b)
    (hc : a*b = 2*b-1) (x y : ℝ) : 0 < B (minimizer a b x y) x y :=
  B_pos_of_D_pos (stationary_interior ha (min_stationary ha hab hb hc x y))

theorem min_unique (ha : 0 < a) (hab : a < b) (hb : 1/2 < b)
    (hc : a*b = 2*b-1) (hs : ∀ s, F a b t x y ≤ F a b s x y) :
    t = minimizer a b x y := by
  have hm : IsLocalMin (fun r => F a b r x y) t := Eventually.of_forall hs
  exact stationary_unique ha hab hc (hm.hasDerivAt_eq_zero (F_t_all hb))
    (min_stationary ha hab hb hc x y)

def value (a b x y : ℝ) : ℝ := F a b (minimizer a b x y) x y

theorem value_zero (ha : 0 < a) (hab : a < b) (hb : 1/2 < b)
    (hc : a*b = 2*b-1) : value a b 0 0 = 0 := by
  unfold value
  rw [← min_unique ha hab hb hc (F_zero_min ha hab hb hc)]
  simp [F,B]

def alpha (q : ℝ) : ℝ := 2*(1-1/q)
def beta (q : ℝ) : ℝ := q/2

def H (q : ℝ) (z : ℂ) : ℝ := value (alpha q) (beta q) z.re z.im

def critEq (p : (ℝ × ℂ) × ℝ) : ℝ :=
  Ft (alpha p.1.1) (beta p.1.1) p.2 p.1.2.re p.1.2.im

def arg (p : ℝ × ℂ) : ℝ :=
  minimizer (alpha p.1) (beta p.1) p.2.re p.2.im

theorem critEq_at_arg {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) (z : ℂ) :
    critEq ((q,z), arg (q,z)) = 0 := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hne
  exact min_stationary ha hab hb hc z.re z.im

theorem critEq_smooth {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) (z : ℂ) :
    ContDiffAt ℝ ∞ critEq ((q,z), arg (q,z)) := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hne
  have hn : B (arg (q,z)) z.re z.im ≠ 0 := (min_B ha hab hb hc _ _).ne'
  have hq0 : q ≠ 0 := by linarith
  unfold critEq Ft A alpha beta B D
  unfold B at hn
  fun_prop (disch := first | exact hn | exact hq0)


theorem arg_smooth {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) (z : ℂ) :
    ContDiffAt ℝ ∞ arg (q,z) := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hne
  let p := ((q,z), arg (q,z))
  let T := Ftt (alpha q) (beta q) p.2 z.re z.im
  have hB := min_B ha hab hb hc z.re z.im
  have hT : 0 < T := radial_pos ha hab hc hB
  have ht : HasDerivAt (fun s => critEq ((q,z),s)) T p.2 :=
    Ft_t hB (min_stationary ha hab hb hc _ _)
  have hd := critEq_smooth hq hne z
  let f' := fderiv ℝ critEq p
  have hf : HasFDerivAt critEq f' p :=
    (hd.differentiableAt (by simp)).hasFDerivAt
  have h1 : f' (0,1) = T := by
    have hh := (hasDerivAt_const p.2 (q,z)).prodMk (hasDerivAt_id' p.2)
    exact (hf.comp_hasDerivAt p.2 hh).unique ht
  have hbi : Function.Bijective (f'.comp (ContinuousLinearMap.inr ℝ (ℝ × ℂ) ℝ)) := by
    have hact : ∀ s : ℝ, f' (0,s) = s*T := by
      intro s
      rw [show ((0,s) : (ℝ × ℂ) × ℝ) = s • ((0,1) : (ℝ × ℂ) × ℝ) by simp,
        map_smul, h1, smul_eq_mul]
    change Function.Bijective (fun s => f' (0,s))
    constructor
    · intro r s h
      change f' (0,r) = f' (0,s) at h
      rw [hact,hact] at h
      exact mul_right_cancel₀ hT.ne' h
    · intro s
      exact ⟨s/T, (hact _).trans (div_mul_cancel₀ s hT.ne')⟩
  have hi : IsContDiffImplicitAt ∞ critEq f' p := ⟨hf,hd,hbi,by simp⟩
  apply hi.contDiffAt_implicitFunction.congr_of_eventuallyEq
  have ho : ∀ᶠ w : ℝ × ℂ in 𝓝 (q,z), 1 < w.1 ∧ w.1 ≠ 2 :=
    ((continuousAt_fst.tendsto (x := (q,z))).eventually
      ((lt_mem_nhds hq).and (eventually_ne_nhds hne)))
  filter_upwards [hi.apply_implicitFunction, ho] with w hw hwq
  obtain ⟨ha',hb',hab',hc'⟩ := parameters hwq.1 hwq.2
  exact stationary_unique ha' hab' hc' (min_stationary ha' hab' hb' hc' _ _)
    (hw.trans (critEq_at_arg hq hne z))

theorem H_joint_smooth {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) (z : ℂ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => H p.1 p.2) (q,z) := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hne
  have hn : B (arg (q,z)) z.re z.im ≠ 0 := (min_B ha hab hb hc _ _).ne'
  have hq0 : q ≠ 0 := by linarith
  have harg := arg_smooth hq hne z
  change ContDiffAt ℝ ∞ (fun p : ℝ × ℂ =>
    F (alpha p.1) (beta p.1) (arg p) p.2.re p.2.im) (q,z)
  unfold F B alpha beta
  unfold B at hn
  fun_prop (disch := first | exact hn | exact hq0 | dsimp; positivity)

theorem H_smooth {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) :
    ContDiff ℝ ∞ (H q) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (H_joint_smooth hq hne z).comp z
    (show ContDiffAt ℝ ∞ (fun w : ℂ => (q,w)) z by fun_prop)


theorem Fx_t (h : 0 < B t x y) :
    HasDerivAt (fun r => Fx a b r x y) (2 * Mx a b t x y) t := by
  apply replace_deriv (((A_t (a := a) (b := b) h).const_mul 2).mul
    ((Real.hasDerivAt_exp t).add_const x))
  unfold Mx
  ring

theorem Fy_t (h : 0 < B t x y) :
    HasDerivAt (fun r => Fy a b r x y) (2 * My a b t x y) t := by
  apply replace_deriv (((A_t (a := a) (b := b) h).const_mul 2).mul_const y)
  unfold My
  ring

private theorem along_graph {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {c d v : ℝ}
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) (u x,x))
    (ht : HasDerivAt (fun t => f t x) c (u x))
    (hx : HasDerivAt (fun r => f (u x) r) d x)
    (hu : HasDerivAt u v x) : HasDerivAt (fun r => f (u r) r) (c*v+d) x := by
  let F' := fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (u x,x)
  have e1 : F' (1,0) = c := by
    have h1 := (hasDerivAt_id' (u x)).prodMk (hasDerivAt_const (u x) x)
    exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq (u x) h1 rfl).unique ht
  have e2 : F' (0,1) = d := by
    have h2 := (hasDerivAt_const x (u x)).prodMk (hasDerivAt_id' x)
    exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq x h2 rfl).unique hx
  apply replace_deriv (hf.hasFDerivAt.comp_hasDerivAt_of_eq x (hu.prodMk (hasDerivAt_id' x)) rfl)
  change F' (v,1) = _
  rw [show ((v,1) : ℝ × ℝ) = v • ((1,0) : ℝ × ℝ) + (0,1) by simp,
    map_add,map_smul,e1,e2,smul_eq_mul,mul_comm]

def Z (x y : ℝ) : ℂ := x + y * Complex.I

@[simp] theorem Z_re (x y : ℝ) : (Z x y).re = x := by simp [Z]
@[simp] theorem Z_im (x y : ℝ) : (Z x y).im = y := by simp [Z]
@[simp] theorem Z_eta (z : ℂ) : Z z.re z.im = z := Complex.re_add_im z

private theorem Z_x (x y : ℝ) : HasDerivAt (fun u => Z u y) 1 x := by
  have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt
  exact h.add_const (y * Complex.I)

private theorem Z_y (x y : ℝ) : HasDerivAt (fun v => Z x v) Complex.I y := by
  have h : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 y := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := y)).hasDerivAt
  simpa [Z] using ((h.mul_const Complex.I).const_add (x : ℂ))

private theorem min_dx {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) (x y : ℝ) :
    DifferentiableAt ℝ (fun u => minimizer (alpha q) (beta q) u y) x := by
  have hf := (arg_smooth hq hne (Z x y)).differentiableAt (by simp)
  have hv := (hasDerivAt_const x q).prodMk (Z_x x y)
  simpa [Function.comp_def,arg] using hf.comp x hv.differentiableAt

private theorem min_dy {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) (x y : ℝ) :
    DifferentiableAt ℝ (fun v => minimizer (alpha q) (beta q) x v) y := by
  have hf := (arg_smooth hq hne (Z x y)).differentiableAt (by simp)
  have hv := (hasDerivAt_const y q).prodMk (Z_y x y)
  simpa [Function.comp_def,arg] using hf.comp y hv.differentiableAt


private theorem min_eq_x {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) (x y : ℝ) :
    let a := alpha q
    let b := beta q
    let u := fun r => minimizer a b r y
    Ftt a b (u x) x y * deriv u x + 2 * Mx a b (u x) x y = 0 := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hne
  let a := alpha q
  let b := beta q
  let u := fun r => minimizer a b r y
  have hs : Ft a b (u x) x y = 0 := min_stationary ha hab hb hc x y
  have hn : 0 < B (u x) x y := min_B ha hab hb hc x y
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => Ft a b p.1 p.2 y) (u x,x) := by
    unfold Ft A B D
    unfold B at hn
    fun_prop (disch := exact hn.ne')
  have h := along_graph (f := fun t r => Ft a b t r y) (u := u) hd
    (Ft_t hn hs) (Ft_x hn) (min_dx hq hne x y).hasDerivAt
  have heq : (fun r => Ft a b (u r) r y) = fun _ => (0:ℝ) := by
    funext r
    exact min_stationary ha hab hb hc _ _
  rw [heq] at h
  exact h.unique (hasDerivAt_const _ _)

private theorem H_x {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) (x y : ℝ) :
    fderiv ℝ (H q) (Z x y) 1 =
      Fx (alpha q) (beta q) (arg (q,Z x y)) x y := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hne
  let a := alpha q
  let b := beta q
  let u := fun r => minimizer a b r y
  have hs : Ft a b (u x) x y = 0 := min_stationary ha hab hb hc x y
  have hn : 0 < B (u x) x y := min_B ha hab hb hc x y
  have hp : 0 < b := by unfold b beta; linarith
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => F a b p.1 p.2 y) (u x,x) := by
    unfold F B
    unfold B at hn
    fun_prop (disch := exact hn.ne')
  have h := along_graph (f := fun t r => F a b t r y) (u := u) hd
    (F_t hp hn) (F_x hp hn) (min_dx hq hne x y).hasDerivAt
  rw [hs,zero_mul,zero_add] at h
  have hH := (H_smooth hq hne).differentiable (by simp) (Z x y)
  have hh := hH.hasFDerivAt.comp_hasDerivAt x (Z_x x y)
  simp only [Function.comp_def,H,value,Z_re,Z_im] at hh
  simpa only [arg,Z_re,Z_im,H,value] using hh.unique h

private theorem min_eq_y {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) (x y : ℝ) :
    let a := alpha q
    let b := beta q
    let u := fun r => minimizer a b x r
    Ftt a b (u y) x y * deriv u y + 2 * My a b (u y) x y = 0 := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hne
  let a := alpha q
  let b := beta q
  let u := fun r => minimizer a b x r
  have hs : Ft a b (u y) x y = 0 := min_stationary ha hab hb hc x y
  have hn : 0 < B (u y) x y := min_B ha hab hb hc x y
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => Ft a b p.1 x p.2) (u y,y) := by
    unfold Ft A B D
    unfold B at hn
    fun_prop (disch := exact hn.ne')
  have h := along_graph (f := fun t r => Ft a b t x r) (u := u) hd
    (Ft_t hn hs) (Ft_y hn) (min_dy hq hne x y).hasDerivAt
  have heq : (fun r => Ft a b (u r) x r) = fun _ => (0:ℝ) := by
    funext r
    exact min_stationary ha hab hb hc _ _
  rw [heq] at h
  exact h.unique (hasDerivAt_const _ _)

private theorem H_y {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) (x y : ℝ) :
    fderiv ℝ (H q) (Z x y) Complex.I =
      Fy (alpha q) (beta q) (arg (q,Z x y)) x y := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hne
  let a := alpha q
  let b := beta q
  let u := fun r => minimizer a b x r
  have hs : Ft a b (u y) x y = 0 := min_stationary ha hab hb hc x y
  have hn : 0 < B (u y) x y := min_B ha hab hb hc x y
  have hp : 0 < b := by unfold b beta; linarith
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => F a b p.1 x p.2) (u y,y) := by
    unfold F B
    unfold B at hn
    fun_prop (disch := exact hn.ne')
  have h := along_graph (f := fun t r => F a b t x r) (u := u) hd
    (F_t hp hn) (F_y hp hn) (min_dy hq hne x y).hasDerivAt
  rw [hs,zero_mul,zero_add] at h
  have hH := (H_smooth hq hne).differentiable (by simp) (Z x y)
  have hh := hH.hasFDerivAt.comp_hasDerivAt y (Z_y x y)
  simp only [Function.comp_def,H,value,Z_re,Z_im] at hh
  simpa only [arg,Z_re,Z_im,H,value] using hh.unique h


private theorem H_xx {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) (x y : ℝ) :
    let a := alpha q
    let b := beta q
    let t := minimizer a b x y
    fderiv ℝ (fderiv ℝ (H q)) (Z x y) 1 1 =
      Fxx a b t x y - (2 * Mx a b t x y)^2 / Ftt a b t x y := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hne
  let a := alpha q
  let b := beta q
  let u := fun r => minimizer a b r y
  have hn : 0 < B (u x) x y := min_B ha hab hb hc x y
  have hT : 0 < Ftt a b (u x) x y := radial_pos ha hab hc hn
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => Fx a b p.1 p.2 y) (u x,x) := by
    unfold Fx A B
    unfold B at hn
    fun_prop (disch := exact hn.ne')
  have h := along_graph (f := fun t r => Fx a b t r y) (u := u) hd
    (Fx_t hn) (Fx_x hn) (min_dx hq hne x y).hasDerivAt
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (H q)) (Z x y) :=
    ((H_smooth hq hne).fderiv_right (m := ∞) (by simp)).differentiable (by simp) _
  have hh := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq x (Z_x x y) rfl
  let L := ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)
  have hval := L.hasFDerivAt.comp_hasDerivAt x hh
  change HasDerivAt (fun r => fderiv ℝ (H q) (Z r y) 1)
    (fderiv ℝ (fderiv ℝ (H q)) (Z x y) 1 1) x at hval
  simp only [H_x hq hne,arg,Z_re,Z_im] at hval
  apply (hval.unique h).trans
  have hs : Ftt a b (u x) x y * deriv u x + 2 * Mx a b (u x) x y = 0 :=
    min_eq_x hq hne x y
  change _ = Fxx a b (u x) x y - (2 * Mx a b (u x) x y)^2 / Ftt a b (u x) x y
  field_simp
  linarith only [congrArg (fun r => r * Mx a b (u x) x y) hs]

private theorem H_yy {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) (x y : ℝ) :
    let a := alpha q
    let b := beta q
    let t := minimizer a b x y
    fderiv ℝ (fderiv ℝ (H q)) (Z x y) Complex.I Complex.I =
      Fyy a b t x y - (2 * My a b t x y)^2 / Ftt a b t x y := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hne
  let a := alpha q
  let b := beta q
  let u := fun r => minimizer a b x r
  have hn : 0 < B (u y) x y := min_B ha hab hb hc x y
  have hT : 0 < Ftt a b (u y) x y := radial_pos ha hab hc hn
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => Fy a b p.1 x p.2) (u y,y) := by
    unfold Fy A B
    unfold B at hn
    fun_prop (disch := exact hn.ne')
  have h := along_graph (f := fun t r => Fy a b t x r) (u := u) hd
    (Fy_t hn) (Fy_y hn) (min_dy hq hne x y).hasDerivAt
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (H q)) (Z x y) :=
    ((H_smooth hq hne).fderiv_right (m := ∞) (by simp)).differentiable (by simp) _
  have hh := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq y (Z_y x y) rfl
  let L := ContinuousLinearMap.apply ℝ ℝ (Complex.I : ℂ)
  have hval := L.hasFDerivAt.comp_hasDerivAt y hh
  change HasDerivAt (fun r => fderiv ℝ (H q) (Z x r) Complex.I)
    (fderiv ℝ (fderiv ℝ (H q)) (Z x y) Complex.I Complex.I) y at hval
  simp only [H_y hq hne,arg,Z_re,Z_im] at hval
  apply (hval.unique h).trans
  have hs : Ftt a b (u y) x y * deriv u y + 2 * My a b (u y) x y = 0 :=
    min_eq_y hq hne x y
  change _ = Fyy a b (u y) x y - (2 * My a b (u y) x y)^2 / Ftt a b (u y) x y
  field_simp
  linarith only [congrArg (fun r => r * My a b (u y) x y) hs]

theorem H_laplacian {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) (z : ℂ) :
    fderiv ℝ (fderiv ℝ (H q)) z 1 1 +
      fderiv ℝ (fderiv ℝ (H q)) z Complex.I Complex.I =
        schur (alpha q) (beta q) (arg (q,z)) z.re z.im := by
  have hx := H_xx hq hne z.re z.im
  have hy := H_yy hq hne z.re z.im
  simp only [Z_eta] at hx hy
  rw [hx,hy]
  unfold arg schur
  ring

theorem H_zero {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) : H q 0 = 0 := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hne
  exact value_zero ha hab hb hc

theorem H_laplacian_pos {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) {z : ℂ} (hz : z ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (H q)) z 1 1 +
      fderiv ℝ (fderiv ℝ (H q)) z Complex.I Complex.I := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hne
  rw [H_laplacian hq hne]
  apply schur_pos ha hab hc (min_B ha hab hb hc _ _)
  have hh := pow_pos (norm_pos_iff.mpr hz) 2
  rw [Complex.sq_norm,Complex.normSq_apply] at hh
  simpa only [sq] using hh


theorem H_laplacian_nonneg {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) (z : ℂ) :
    0 ≤ fderiv ℝ (fderiv ℝ (H q)) z 1 1 +
      fderiv ℝ (fderiv ℝ (H q)) z Complex.I Complex.I := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hne
  have hn := min_B ha hab hb hc z.re z.im
  have ht := radial_pos ha hab hc hn
  rw [H_laplacian hq hne]
  unfold arg alpha beta
  dsimp only
  rw [schur_eq ha hab hc hn]
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (mul_pos ha (ha.trans hab)).le) (by positivity)) ht.le

private theorem norm2 (z : ℂ) : z.re^2 + z.im^2 = ‖z‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

theorem H_laplacian_lower {q δ c : ℝ} (hq : 1 < q) (hq' : q < 2)
    (hc0 : 0 < c) (hc1 : c ≤ alpha q) (hg : 0 < δ) (hgap : δ ≤ beta q - alpha q) (z : ℂ) :
    (c^2*c/2 * exp (-4*(1 + 8/δ))) * ‖z‖^2 * (1+‖z‖^2)^((q/2-4)/2) ≤
      fderiv ℝ (fderiv ℝ (H q)) z 1 1 +
      fderiv ℝ (fderiv ℝ (H q)) z Complex.I Complex.I := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hq'.ne
  have hs := min_stationary ha hab hb hc z.re z.im
  rw [H_laplacian hq hq'.ne, ← norm2]
  exact schur_uniform hc0 hc1 hg hgap (by linarith) hc
    (stationary_interior ha hs) hs

open scoped ComplexConjugate

theorem H_minorant {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) (u v : ℂ) :
    H q (u*v) ≤ (alpha q / beta q) * ‖u + conj v‖ ^ q + 1 - alpha q / beta q -
      ‖u‖ ^ (4*(1-1/q)) := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hne
  change 0 < alpha q at ha
  change alpha q < beta q at hab
  have hb0 := ha.trans hab
  by_cases hu : u = 0
  · rw [hu, zero_mul, H_zero hq hne, norm_zero, Real.zero_rpow
      (show 4*(1-1/q) ≠ 0 by unfold alpha at ha; linarith)]
    have hpos : 0 ≤ alpha q / beta q * ‖(0:ℂ) + conj v‖ ^ q := by positivity
    linarith [(div_lt_one hb0).mpr hab]
  let t := log (‖u‖^2)
  have ht : exp t = ‖u‖^2 := exp_log (by positivity)
  have hB : B t (u*v).re (u*v).im = exp t * ‖u + conj v‖ ^ 2 := by
    rw [ht]
    unfold B
    rw [ht]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  have hr : exp (-beta q*t) * B t (u*v).re (u*v).im ^ beta q = ‖u + conj v‖ ^ q := by
    rw [hB, Real.mul_rpow (exp_pos t).le (sq_nonneg _),
      Real.rpow_def_of_pos (exp_pos t), log_exp, ← mul_assoc, ← exp_add,
      show -beta q*t + t*beta q = 0 by ring, exp_zero, one_mul, ← Real.rpow_two,
      ← Real.rpow_mul (norm_nonneg _), show 2 * beta q = q by unfold beta; ring]
  have he : exp (alpha q*t) = ‖u‖ ^ (4*(1-1/q)) := by
    rw [show 4*(1-1/q) = 2 * alpha q by unfold alpha; ring,
      Real.rpow_mul (norm_nonneg _), Real.rpow_two,
      Real.rpow_def_of_pos (pow_pos (norm_pos_iff.mpr hu) 2), mul_comm]
  apply (min_spec ha hab hb hc (u*v).re (u*v).im t).trans
  change F (alpha q) (beta q) t _ _ ≤ _
  unfold F
  rw [mul_assoc _ (exp _) _, hr, he]


theorem H_upper {q : ℝ} (hq : 1 < q) (hq' : q < 2) (z : ℂ) :
    H q z ≤ 4 * (1 + ‖z‖^(q/2)) := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hq'.ne
  change 0 < alpha q at ha
  change alpha q < beta q at hab
  have hb0 := ha.trans hab
  by_cases hz : z = 0
  · rw [hz,H_zero hq hq'.ne]
    positivity
  let t := log ‖z‖
  have ht : exp t = ‖z‖ := exp_log (norm_pos_iff.mpr hz)
  have hD : 0 ≤ D t z.re z.im := by unfold D; rw [ht,norm2]; linarith
  have hB := B_upper hD
  have hp : exp (-beta q*t) * B t z.re z.im ^ beta q ≤ 4 * ‖z‖^(q/2) := by
    calc
      _ ≤ exp (-beta q*t) * (4 * exp t ^ 2) ^ beta q :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (B_nonneg _ _ _) hB hb0.le)
          (exp_pos _).le
      _ = (4:ℝ)^beta q * ‖z‖^(q/2) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg _), ← ht,
          ← Real.rpow_two, ← Real.rpow_mul (exp_pos t).le,
          Real.rpow_def_of_pos (exp_pos t), log_exp,
          Real.rpow_def_of_pos (exp_pos t), log_exp, mul_left_comm, ← exp_add]
        unfold beta
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le
        (by norm_num : (1:ℝ) ≤ 4) (show beta q ≤ 1 by unfold beta; linarith)) (by positivity)
  apply (min_spec ha hab hb hc z.re z.im t).trans
  change F (alpha q) (beta q) t _ _ ≤ _
  unfold F
  rw [mul_assoc _ (exp _) _]
  have hh := mul_le_of_le_one_left
    (show 0 ≤ exp (-beta q*t) * B t z.re z.im ^ beta q from
      mul_nonneg (exp_pos _).le (Real.rpow_nonneg (B_nonneg _ _ _) _))
    (div_le_one_of_le₀ hab.le hb0.le)
  linarith only [hp,hh,exp_pos (alpha q*t),div_pos ha hb0]

theorem H_uniform {l r : ℝ} (hl : 1 < l) (hr : r < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ Icc l r, ∀ z : ℂ,
      c * ‖z‖^2 * (1+‖z‖^2)^((q/2-4)/2) ≤
        fderiv ℝ (fderiv ℝ (H q)) z 1 1 +
        fderiv ℝ (fderiv ℝ (H q)) z Complex.I Complex.I ∧
      H q z ≤ 4 * (1 + ‖z‖^(q/2)) := by
  let c := alpha l
  let δ := (2-r)^2 / 4
  have hc0 : 0 < c := by
    unfold c alpha
    have := (div_lt_one (show 0 < l by linarith)).mpr hl
    linarith
  have hg : 0 < δ := div_pos (sq_pos_of_pos (sub_pos.mpr hr)) (by norm_num)
  refine ⟨c^2*c/2 * exp (-4*(1 + 8/δ)),by positivity,?_⟩
  intro q hq z
  have hq0 := hl.trans_le hq.1
  have hq1 := hq.2.trans_lt hr
  have hpos : 0 < q := by linarith
  have hc1 : c ≤ alpha q := by
    have ht := one_div_le_one_div_of_le (show 0 < l by linarith) hq.1
    unfold c alpha
    linarith
  have hgap : δ ≤ beta q - alpha q := by
    unfold beta alpha δ
    rw [show q/2 - 2*(1-1/q) = (2-q)^2 / (2*q) by field_simp; ring]
    rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 4) (by positivity)]
    exact mul_le_mul (pow_le_pow_left₀ (sub_pos.mpr hr).le (by linarith [hq.2]) 2)
      (by linarith) (by positivity) (sq_nonneg _)
  exact ⟨H_laplacian_lower hq0 hq1 hc0 hc1 hg hgap z, H_upper hq0 hq1 z⟩

/-- The minimum in logarithmic coordinates is exactly the original infimum over radii. -/
theorem H_eq_inf {q : ℝ} (hq : 1 < q) (hne : q ≠ 2) (z : ℂ) :
    H q z = sInf {v : ℝ | ∃ R : ℝ, 0 < R ∧
      v = (alpha q / beta q) * R ^ (-beta q) * ‖(R : ℂ) + z‖ ^ q +
        1 - alpha q / beta q - R ^ alpha q} := by
  obtain ⟨ha,hb,hab,hc⟩ := parameters hq hne
  have hf (t : ℝ) :
      F (alpha q) (beta q) t z.re z.im =
      (alpha q / beta q) * exp t ^ (-beta q) * ‖(exp t : ℂ) + z‖ ^ q +
        1 - alpha q / beta q - exp t ^ alpha q := by
    have he : B t z.re z.im = ‖(exp t : ℂ) + z‖^2 := by
      rw [← norm2]
      simp only [B, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_add]
    unfold F
    rw [he, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
        show 2 * beta q = q by unfold beta; ring,
        Real.rpow_def_of_pos (exp_pos t) (-beta q), Real.rpow_def_of_pos (exp_pos t) (alpha q),
        log_exp, mul_comm t (-beta q), mul_comm t (alpha q)]
  symm
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨exp (arg (q,z)),exp_pos _,hf _⟩
  · rintro _ ⟨R,hR,rfl⟩
    have h : H q z ≤ F (alpha q) (beta q) (log R) z.re z.im :=
      min_spec ha hab hb hc z.re z.im _
    rwa [hf,exp_log hR] at h

end Envelope
end Riesz

