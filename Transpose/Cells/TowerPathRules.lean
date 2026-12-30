module

public import Transpose.Cells.TowerPath

@[expose] public section

/-! Descend the state-indexed marked kernels to the diagram-indexed
interface used by both upper bounds. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells.Tower
open Compiler
variable {d : ℕ}

theorem rect_valid {N : ℕ} (hN : 1 ≤ N) : Valid d (rect d N) := by
  have h0 : rect d N 0 = d := ite_eq_left hN
  refine ⟨by rw [h0]; omega, h0.le, ?_, N, ?_⟩
  · intro i j hij
    unfold rect
    split <;> split <;> omega
  · simp [rect]

def toRules (T : Tower d) : Rules d where
  mark h := T.mark (T.rep h)
  initial := (T.respects T.rep_origin 0).trans T.initial
  vertical := by
    intro h i v hi hl
    have hs := T.vertical (s := T.rep h) (i := i)
      (by rwa [T.rep_shape v]) (by rwa [T.rep_shape v])
    exact hs.congr (.refl _) (T.respects (T.rep_child v hi) i)
  horizontal := by
    intro h i v hi hl
    have hs := T.horizontal (s := T.rep h) (i := i)
      (by rwa [T.rep_shape v]) (by rwa [T.rep_shape v])
    exact hs.congr (.refl _) (T.respects (T.rep_child v hi) (i+1))
  pair := by
    intro h i j v hij hi hj x y
    have hs := T.pair (s := T.rep h) hij
      (by rwa [T.rep_shape v]) (by rwa [T.rep_shape v]) x y
    rw [T.rep_shape v] at hs
    apply hs.congr (.refl _)
    intro U V hu hv
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [T.respects (T.rep_child v hj) i U V hu hv, T.respects (T.rep_child v hi) j U V hu hv]
  reset := by
    intro N hN
    exact T.reset hN (T.rep_shape (rect_valid hN))
  free := by
    intro h w v hw
    have hs := T.free (s := T.rep h) (w := w) (by rwa [T.rep_shape v])
    rw [T.rep_shape v] at hs
    exact hs

theorem rules (_hd : 2 ≤ d) (T : Tower d) : Nonempty (Rules d) := ⟨T.toRules⟩

end Transpose.Cells.Tower
