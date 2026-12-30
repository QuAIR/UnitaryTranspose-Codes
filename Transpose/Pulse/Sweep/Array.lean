module

public import Transpose.Pulse.Grid
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Closed formulas for internal amplitudes in the triangular array. -/
noncomputable section
set_option autoImplicit false
open Finset
namespace Transpose.Sweep

def len (x y : ℕ) : ℝ := (y : ℝ) + 1 - x

def row (e : ℕ → ℝ) (x y : ℕ) : ℝ :=
  ∑ i ∈ Icc x y, ((y:ℝ) + 1 - i) * e i

def col (e : ℕ → ℝ) (x y : ℕ) : ℝ :=
  ∑ i ∈ Icc x y, ((i:ℝ)-x) * e i

def h (e : ℕ → ℝ) (x y : ℕ) : ℝ :=
  row e x y / Real.sqrt (len x y * (len x y + 1))

def v (e : ℕ → ℝ) (x y : ℕ) : ℝ :=
  col e x y / Real.sqrt ((len x y - 1) * len x y)

theorem row_diff (e : ℕ → ℝ) {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    row e x y - row e x (y-1) = ∑ i ∈ Icc x y, e i := by
  have hy : 1 ≤ y := hx.trans_le hxy
  have hi : Icc x y = insert y (Icc x (y-1)) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  have hn : y ∉ Icc x (y-1) := by simp; omega
  unfold row
  rw [hi, sum_insert hn, sum_insert hn, Nat.cast_sub hy, Nat.cast_one,
    add_sub_assoc, ← sum_sub_distrib]
  congr 1
  · ring
  apply sum_congr rfl
  intro i _
  ring

theorem col_diff (e : ℕ → ℝ) {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    col e (x-1) y - col e x y = ∑ i ∈ Icc x y, e i := by
  have hx' : 1 ≤ x := hx
  have hi : Icc (x-1) y = insert (x-1) (Icc x y) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  have hn : x-1 ∉ Icc x y := by simp; omega
  unfold col
  rw [hi, sum_insert hn, sub_self, zero_mul, zero_add, ← sum_sub_distrib,
    Nat.cast_sub hx', Nat.cast_one]
  apply sum_congr rfl
  intro i _
  ring

theorem row_add_col (e : ℕ → ℝ) (x y : ℕ) :
    row e x y + col e x y = len x y * ∑ i ∈ Icc x y, e i := by
  rw [row, col, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold len
  ring

theorem transport (e : ℕ → ℝ) {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    len x y * row e x (y-1) = (len x y - 1) * row e x y - col e x y ∧
    len x y * col e (x-1) y = row e x y + (len x y + 1) * col e x y := by
  constructor
  · linear_combination row_add_col e x y - len x y * row_diff e hx hxy
  · linear_combination len x y * col_diff e hx hxy - row_add_col e x y

def c (k : ℝ) := Real.sqrt (1 - (1/k)^2)

theorem c_formula {k : ℝ} (hk : 1 < k) :
    c k = Real.sqrt (k-1) * Real.sqrt (k+1) / k := by
  have hk' : 0 < k := by linarith
  have hn : 0 ≤ k-1 := by linarith
  have he : 1 - (1/k)^2 = (k-1)*(k+1)/k^2 := by field_simp; ring
  rw [c, he, Real.sqrt_div (by positivity), Real.sqrt_mul hn, Real.sqrt_sq hk'.le]

theorem rotate_scalar {k a b a' b' : ℝ} (hk : 1 < k)
    (ha : k*a' = (k-1)*a-b) (hb : k*b' = a+(k+1)*b) :
    a' / Real.sqrt ((k-1)*k) =
      c k * (a / Real.sqrt (k*(k+1))) - (1/k) * (b / Real.sqrt ((k-1)*k)) ∧
    b' / Real.sqrt (k*(k+1)) =
      (1/k) * (a / Real.sqrt (k*(k+1))) + c k * (b / Real.sqrt ((k-1)*k)) := by
  have hp : 0 < k := by linarith
  have hm : 0 < k-1 := by linarith
  rw [c_formula hk, Real.sqrt_mul hm.le, Real.sqrt_mul hp.le]
  constructor
  · field_simp
    rw [Real.sq_sqrt hm.le]
    linarith
  · field_simp
    rw [Real.sq_sqrt (show 0 ≤ k+1 by positivity)]
    linarith

/-- Each cell with two legal paths uses the rotation with inverse axial distance. -/
theorem rotation (e : ℕ → ℝ) {x y : ℕ} (hx : 0 < x) (hxy : x < y) :
    h e x (y-1) = c (len x y) * h e x y - (1 / len x y) * v e x y ∧
    v e (x-1) y = (1 / len x y) * h e x y + c (len x y) * v e x y := by
  have hl : 1 < len x y := by
    unfold len
    linarith [show (x:ℝ) < y by exact_mod_cast hxy]
  have hy : 1 ≤ y := by omega
  have lx : len (x-1) y = len x y + 1 := by
    unfold len
    rw [Nat.cast_sub (show 1 ≤ x from hx), Nat.cast_one]
    ring
  have ly : len x (y-1) = len x y - 1 := by
    unfold len
    rw [Nat.cast_sub hy, Nat.cast_one]
    ring
  obtain ⟨ha,hb⟩ := transport e hx hxy.le
  unfold h v
  rw [lx, ly, sub_add_cancel, add_sub_cancel_right]
  exact rotate_scalar hl ha hb

/-- At a tie the unavailable incoming and outgoing paths have zero amplitude. -/
theorem diagonal (e : ℕ → ℝ) {x : ℕ} (hx : 0 < x) :
    v e x x = 0 ∧ h e x (x-1) = 0 ∧ v e (x-1) x = h e x x := by
  have hc : col e x x = 0 := by simp [col]
  have hr : row e x (x-1) = 0 := by
    rw [row, Icc_eq_empty_of_lt (by omega), sum_empty]
  have hl : len x x = 1 := by unfold len; ring
  have hl' : len (x-1) x = 2 := by
    unfold len
    rw [Nat.cast_sub (show 1 ≤ x from hx), Nat.cast_one]
    ring
  have he := (transport e hx le_rfl).2
  rw [hl, hc, mul_zero, add_zero, one_mul] at he
  simp only [h, v, hr, hc, zero_div, he, hl, hl']
  norm_num

end Transpose.Sweep
