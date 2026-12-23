import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! The exponent conventions of Riesz_critical_exponents.tex. -/
noncomputable section
namespace Riesz

def J (s t : ℝ) : ℝ := (t ^ s - 1) / s

def b (q : ℝ) : ℝ := 4 * (1 - 1 / q)

def q₀ (d : ℕ) : ℝ := 2 * d / ((d : ℝ) + 1)

def a (d : ℕ) (q : ℝ) : ℝ :=
  2 + 2 * (q - 2) / (2 + (d : ℝ) * (q - 2))

def aInf (d : ℕ) : ℝ := 2 + 2 / (d : ℝ)

def dual (q : ℝ) : ℝ := q / (q - 1)

def rho (q t : ℝ) : ℝ := min (t ^ (2 : ℕ)) (t ^ q)

end Riesz
