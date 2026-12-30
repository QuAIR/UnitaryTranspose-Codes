module

public import Transpose.Scalar.Small
public import Transpose.Scalar.Middle
public import Transpose.Scalar.Large

@[expose] public section

/-! A pressure-depth witness exists for every admissible endpoint. -/
set_option autoImplicit false
namespace Transpose.Robin

theorem cases_all {I : Finset ℕ} {v : ℕ → ℝ} {δ u s : ℝ}
    (h : Data I v δ u s) : Pays I v δ u s := by
  rcases le_total u (3/2000) with ha | ha
  · exact small h ha
  rcases le_total u (7/100) with hb | hb
  · exact middle h ha hb
  exact large h hb

end Transpose.Robin
