module

public import Transpose.Pulse.Schedule
public import Transpose.Compiler.Route
public import Transpose.Cells.Basic

@[expose] public section

/-! Geometry of the two active columns. The array coordinates count
vacancies. Column indices, including all completed columns, start at zero. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Pulse
open Compiler Cells Sweep

variable {d i x y z : ℕ}

def board (d i x y : ℕ) : Columns := fun j =>
  if j < i then d else if j = i then d-x else if j = i+1 then d-y else 0

def stop (d i h : ℕ) : Columns := fun j =>
  if j < i then d else if j = i then h else 0

@[simp] theorem board_left (d i x y : ℕ) : board d i x y i = d-x := by simp [board]
@[simp] theorem board_right (d i x y : ℕ) : board d i x y (i+1) = d-y := by simp [board]

theorem board_first (d : ℕ) : board d 0 1 d = seed d := by
  funext j; simp [board,seed]

theorem board_stop (d i z : ℕ) : board d i 0 z = stop d (i+1) (d-z) := by
  funext j
  unfold board stop
  split_ifs <;> omega

theorem board_end (d i : ℕ) : board d i 0 d = rect d (i+1) := by
  rw [board_stop]
  funext j
  simp [stop,rect]

theorem board_join (d i z : ℕ) : board d i 0 z = board d (i+1) z d := by
  rw [board_stop]
  funext j
  simp [board,stop]

theorem board_valid (hxy : x ≤ y) (hb : 0 < i ∨ x = 1) : Valid d (board d i x y) where
  base := by unfold board; split_ifs <;> omega
  atMost := by unfold board; split_ifs <;> omega
  sorted := by
    intro j k hjk
    unfold board
    split_ifs <;> omega
  finite := ⟨i+2,by simp [board]⟩

theorem legal_left (hx : 1 ≤ x) (hd : x ≤ d) :
    Legal d (board d i x y) i := by
  unfold Legal
  rw [board_left]
  refine ⟨by omega,?_⟩
  by_cases hi : i = 0
  · exact Or.inl hi
  right
  rw [board,ite_eq_left (show i-1 < i by omega)]
  omega

theorem legal_right (hxy : x < y) (hd : y ≤ d) :
    Legal d (board d i x y) (i+1) := by
  unfold Legal
  rw [board_right, Nat.add_sub_cancel, board_left]
  omega

theorem grow_left (hx : 1 ≤ x) (hd : x ≤ d) :
    grow (board d i x y) i = board d i (x-1) y := by
  funext j
  unfold grow board
  split_ifs <;> omega

theorem grow_right (hy : 1 ≤ y) (hd : y ≤ d) :
    grow (board d i x y) (i+1) = board d i x (y-1) := by
  funext j
  unfold grow board
  split_ifs <;> omega

theorem board_gap (hx : x ≤ d) (hy : y ≤ d) :
    gap (board d i x y) i (i+1) = len x y := by
  rw [gap, ct, ct, board_left, board_right, Nat.cast_sub hx, Nat.cast_sub hy,
    Nat.cast_add, Nat.cast_one, len]
  ring

/-- At a join the earlier column has become full. A carry grows only
the later column, never a frozen or already completed column. -/
theorem carry_query (r : Rules d) (i : ℕ) (hz : 2 ≤ z) (hd : z ≤ d) :
    Step (r.mark (board d i 0 z) (i+1)) (r.mark (board d i 0 (z-1)) (i+1)) := by
  have hv : Valid d (board d i 0 z) :=
    by rw [board_join]; exact board_valid hd (Or.inl (by omega))
  have hl : Legal d (board d i 0 z) (i+1) := legal_right (by omega) hd
  have hg : Legal d (grow (board d i 0 z) (i+1)) (i+1) := by
    rw [grow_right (by omega) hd]
    exact legal_right (by omega) (by omega)
  simpa only [grow_right (by omega : 1 ≤ z) hd] using r.vertical hv hl hg

end Transpose.Pulse
