module

public import Transpose.Scalar.Data
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A rational parametrization for the polynomial sign tests. -/
namespace Transpose.Robin

/-- Parametrize a half-open interval by a nonnegative variable. -/
theorem win {a b u : ℝ} (ha : a ≤ u) (hb : u < b) :
    ∃ t : ℝ, 0 ≤ t ∧ u = (a+b*t)/(1+t) := by
  have hp := sub_pos.mpr hb
  have hl := sub_nonneg.mpr ha
  refine ⟨(u-a)/(b-u),by positivity,?_⟩
  rw [eq_div_iff (by positivity)]
  field_simp
  ring

end Transpose.Robin
