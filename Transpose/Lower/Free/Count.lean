module

public import Transpose.Cells.Dual
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! A fixed finite list of columns suffices after truncating content at M.
The list includes its last entry as an actual, permanently clipped column. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells.LowFree
open Finset
variable {d q t i : ℕ} {h : Columns}

def M (d : ℕ) : ℝ := (d:ℝ) / Real.log d
def count (d q : ℕ) : ℕ := ⌈((q:ℝ)+d) / ((d:ℝ) - M d)⌉₊
def pad (d A : ℕ) : ℝ := (Real.log d)^A
def cap (d B : ℕ) : ℝ := (d:ℝ)/(Real.log d)^B

theorem M_pos (hd : 0 < d) (hl : 2 ≤ Real.log d) : 0 < M d :=
  div_pos (by positivity) (by linarith)

theorem M_half (hd : 0 < d) (hl : 2 ≤ Real.log d) : M d ≤ (d:ℝ)/2 := by
  unfold M
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hl

theorem M_lt (hd : 0 < d) (hl : 2 ≤ Real.log d) : M d < d := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  linarith [M_half hd hl]

theorem count_min (hd : 0 < d) (hl : 2 ≤ Real.log d) (q : ℕ) :
    (q:ℝ)+d ≤ (count d q:ℝ) * ((d:ℝ)-M d) :=
  (div_le_iff₀ (sub_pos.mpr (M_lt hd hl))).mp (Nat.le_ceil _)

theorem count_pos (hd : 0 < d) (hl : 2 ≤ Real.log d) (q : ℕ) :
    0 < count d q := by
  by_contra! hn
  have he := count_min hd hl q
  rw [show count d q = 0 by omega,Nat.cast_zero,zero_mul] at he
  linarith [show (0:ℝ) < d by exact_mod_cast hd, Nat.cast_nonneg (α := ℝ) q]

theorem count_le (hd : 0 < d) (hl : 2 ≤ Real.log d) (hq : (q:ℝ) ≤ scale d) :
    (count d q:ℝ) ≤ (q:ℝ)/d + 5 := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht := sub_pos.mpr (M_lt hd hl)
  have hl' : 0 < Real.log d := by linarith
  have h₀ := Nat.ceil_lt_add_one
    (show (0:ℝ) ≤ ((q:ℝ)+d) / ((d:ℝ) - M d) by positivity)
  unfold count
  refine h₀.le.trans ?_
  have he : ((q:ℝ)+d) / ((d:ℝ)-M d) ≤ (q:ℝ)/d + 4 := by
    rw [div_le_iff₀ ht]
    unfold M
    field_simp
    unfold scale at hq
    nlinarith [mul_le_mul_of_nonneg_left hl hp.le]
  linarith

theorem count_log (hd : 0 < d) (hl : 2 ≤ Real.log d) (hq : (q:ℝ) ≤ scale d) :
    (count d q:ℝ) ≤ Real.log d + 5 := by
  have h₀ := (div_le_iff₀ (show 0 < (d:ℝ) by positivity)).mpr
    (show (q:ℝ) ≤ Real.log d * d by simpa [scale, mul_comm] using hq)
  linarith [count_le hd hl hq]

theorem column_mass (v : Level d t h) (i : ℕ) :
    i * h i ≤ d - 1 + t := by
  by_cases hi : i ≤ t+1
  · calc
      i*h i = ∑ _j ∈ range i, h i := by simp
      _ ≤ ∑ j ∈ range i, h j := by
        exact sum_le_sum fun j hj => v.sorted (mem_range.mp hj).le
      _ ≤ ∑ j ∈ range (t+1), h j :=
        sum_le_sum_of_subset (range_mono hi)
      _ = _ := v.size
  rw [v.toValid.zero v.width (by omega : t+1 ≤ i),mul_zero]
  exact Nat.zero_le _

theorem clipped (hd : 0 < d) (hl : 2 ≤ Real.log d) (ht : t ≤ q)
    (v : Level d t h) (hi : count d q ≤ i) : M d < d + ct h i := by
  have hm : ((i:ℝ) * h i) ≤ (d:ℝ) - 1 + t := by
    have h₀ : ((i * h i : ℕ):ℝ) ≤ ((d - 1 + t : ℕ):ℝ) :=
      by exact_mod_cast column_mass v i
    rw [Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,Nat.cast_mul] at h₀
    exact h₀
  have hcount := (count_min hd hl q).trans
    (mul_le_mul_of_nonneg_right (show (count d q:ℝ) ≤ i by exact_mod_cast hi)
      (sub_pos.mpr (M_lt hd hl)).le)
  have hdif : (h i:ℝ) < (d:ℝ) - M d := by
    by_contra! hn
    have hb := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) i)
    linarith [show (t:ℝ) ≤ q by exact_mod_cast ht]
  unfold ct
  linarith [Nat.cast_nonneg (α := ℝ) i]

theorem clipped_pad (hd : 0 < d) (hl : 2 ≤ Real.log d) (ht : t ≤ q)
    (v : Level d t h) (hi : count d q ≤ i) {L : ℝ} (hL : 0 ≤ L) :
    min ((d:ℝ) + L + ct h i) (M d) = M d :=
  min_eq_right (by linarith [clipped hd hl ht v hi])

end Transpose.Cells.LowFree
