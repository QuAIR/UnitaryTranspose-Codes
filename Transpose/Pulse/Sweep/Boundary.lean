module

public import Transpose.Pulse.Sweep.Array
public import Transpose.Pulse.Prefix

@[expose] public section

/-! Boundary map of a triangular array and its exact cut identity. -/
noncomputable section
set_option autoImplicit false
open Finset
namespace Transpose.Sweep
open Pulse

def weight (d : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  u i * Real.sqrt (len i d * (len i d + 1))

def slopes (d : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  (weight d u i - weight d u (i+1)) / len i d

def out (d : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  v (slopes d u) 0 i

variable {d x y : ℕ}

theorem len_pos (h : x ≤ d) : 0 < len x d := Pulse.odds_den h

@[simp] theorem weight_last (d : ℕ) (u : ℕ → ℝ) : weight d u (d+1) = 0 := by
  simp [weight, len]

theorem row_weight (u : ℕ → ℝ) (hx : x ≤ d) :
    row (slopes d u) x d = weight d u x := by
  have hs : row (slopes d u) x d =
      ∑ i ∈ Icc x d, (weight d u i - weight d u (i+1)) := by
    apply sum_congr rfl
    intro i hi
    have hne := (len_pos (mem_Icc.mp hi).2).ne'
    change len i d * ((_ - _) / len i d) = _
    rw [mul_div_cancel₀ _ hne]
  rw [hs]
  suffices ∀ k : ℕ, x ≤ k → (∑ i ∈ Icc x k, (weight d u i - weight d u (i+1))) =
      weight d u x - weight d u (k+1) by rw [this d hx, weight_last, sub_zero]
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have he : Icc x (k+1) = insert (k+1) (Icc x k) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp), ih]
    ring

/-- The formula realizes arbitrary prescribed real entrance amplitudes. -/
theorem entrance (u : ℕ → ℝ) (hx : x ≤ d) : h (slopes d u) x d = u x := by
  have hp := len_pos hx
  rw [h, row_weight u hx, weight, mul_div_cancel_right₀ _ (by positivity)]

def accum (d : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  Real.sqrt ((d:ℝ)+1) * moment d u i

theorem odds_step (hy : y + 1 ≤ d) :
    odds d (y+1) - odds d y =
    ((d:ℝ)+1) / (len (y+1) d * (len (y+1) d + 1)) := by
  have he : len y d = len (y+1) d + 1 := by unfold len; push_cast; ring
  change (↑(y+1) : ℝ) / len (y+1) d - (y:ℝ) / len y d = _
  rw [he, Nat.cast_add, Nat.cast_one]
  have hp := len_pos hy
  field_simp
  unfold len
  push_cast
  ring

theorem accum_step (u : ℕ → ℝ) (hy : y+1 ≤ d) :
    accum d u (y+1) = accum d u y +
      ((d:ℝ)+1) * weight d u (y+1) / (len (y+1) d * (len (y+1) d + 1)) := by
  have hp := len_pos hy
  rw [accum, moment_succ, odds_step hy, Real.sqrt_div (by positivity), mul_add, accum, weight]
  congr 1
  field_simp
  rw [Real.sq_sqrt (show 0 ≤ (d:ℝ)+1 by positivity),
    Real.sq_sqrt (show 0 ≤ len (y+1) d * (len (y+1) d + 1) by positivity)]
  ring

theorem col_accum (u : ℕ → ℝ) (hy : y ≤ d) :
    col (slopes d u) 0 y = accum d u y - odds d y * weight d u (y+1) := by
  induction y with
  | zero => simp [col, accum]
  | succ y ih =>
    have hi : Icc 0 (y+1) = insert (y+1) (Icc 0 y) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    have hc : col (slopes d u) 0 (y+1) =
        ((y:ℝ)+1) * slopes d u (y+1) + col (slopes d u) 0 y := by
      rw [col, hi, sum_insert (by simp), Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
      rw [col,Nat.cast_zero]
    have he : ((y:ℝ)+1) * slopes d u (y+1) =
        odds d (y+1) * (weight d u (y+1) - weight d u (y+1+1)) := by
      rw [slopes, odds, Nat.cast_add, Nat.cast_one]
      unfold len
      push_cast
      ring
    rw [hc, he, ih (by omega), accum_step u hy, mul_div_right_comm, ← odds_step hy]
    ring

theorem out_sq (u : ℕ → ℝ) (hy : y ≤ d) :
    out d u y ^ 2 =
      (accum d u y - odds d y * weight d u (y+1))^2 / ((y:ℝ)*((y:ℝ)+1)) := by
  have he : (len 0 y - 1) * len 0 y = (y:ℝ) * ((y:ℝ)+1) := by
    simp [len]
  rw [out, v, col_accum u hy, div_pow, he, Real.sq_sqrt (by positivity)]

end Transpose.Sweep
