module

public import Transpose.Freeze.Emit

@[expose] public section

/-! Route the whole dyadic schedule. The last occupied tick is determined
by the terminal shape, even when the initial mass is dispersed over time. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Freeze
open Cells Compiler Finset
variable {d m q : ℕ} {P : History d m} {p : Profile} {T : History d 0}

theorem Schedule.cost_le (s : Schedule d m P p q T) : m ≤ q := by
  cases s
  · exact le_rfl
  · exact Nat.le_add_right _ _

theorem Schedule.route (s : Schedule d m P p q T)
    (R : Rules d) (N D : ℕ) (hD : time N T 0 0 ≤ D) :
    Route d D (P.stream R N p) (T.stream R N atZero) := by
  induction s with
  | finish => exact route_refl _ _
  | @step m k n q P T p W hm hd hk hw hl _ hs next ih =>
    have hh : time N P m (n-1) ≤ D := by
      have hB := next.boxes
      rw [History.push_boxes] at hB
      have hq := next.cost_le
      rw [time_eq] at hD ⊢
      omega
    exact route_chain (hw.short P R N hm hd hk hl hh hs) (ih hD)

theorem History.last_stream (T : History d 0) (R : Rules d) (N : ℕ) :
    T.stream R N atZero = send (time N T 0 0) (T.left R N 0 0) := by
  simp [History.stream,spread,History.H,atZero]

end Transpose.Freeze
