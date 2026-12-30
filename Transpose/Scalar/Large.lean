module

public import Transpose.Scalar.Depth

@[expose] public section

/-! Single-endpoint inequality when the left sigmoid coordinate is at least 7/100. -/
set_option autoImplicit false
namespace Transpose.Robin

theorem large {I : Finset ℕ} {v : ℕ → ℝ} {δ u s : ℝ}
    (h : Data I v δ u s) (hl : 7/100 ≤ u) : Pays I v δ u s := by
  have hu : Large.left (1-2*u) = u := by unfold Large.left; ring
  have hs : Large.left (1-2*s) = s := by unfold Large.left; ring
  rw [←hu,←hs] at h ⊢
  rw [←hu] at hl
  exact Large.Box.pays h hl

end Transpose.Robin
