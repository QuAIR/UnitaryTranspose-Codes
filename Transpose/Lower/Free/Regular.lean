module

public import Transpose.Lower.Free.Gap

@[expose] public section

/-! Use the smooth drop test away from the hard cutoff. A separate
common credit covers marks near the cutoff, where the differential
response may jump from its interior value to zero in a single step. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells.LowFree
open Real
variable {d q A B i j : ℕ} {h : Columns} {ε x y u v a b : ℝ}

structure Cross (d A B : ℕ) (h : Columns) (i j : ℕ) (x y a b : ℝ) : Prop where
  left_nonneg : 0 ≤ a
  right_nonneg : 0 ≤ b
  cross : (y-x)^2 ≤ (exp (profile d A B h j - profile d A B h i) +
    exp (-(profile d A B h j - profile d A B h i)) - 2) * (a*b)

theorem Cross.sq (hc : Cross d A B h i j x y a b) (hd : 0 < d)
    (hl : 2 ≤ log d) (hv : Valid d h) (hij : i < j) :
    (y-x)^2 ≤ (gap h i j)^2 * ((a*weight d A B h j)*(b*weight d A B h i)) := by
  refine hc.cross.trans ((mul_le_mul_of_nonneg_right (gap_sq_le hd hl hv hij A B)
    (mul_nonneg hc.left_nonneg hc.right_nonneg)).trans ?_)
  exact le_of_eq (by ring)

structure Regular (d A B : ℕ) (ε : ℝ) (h : Columns) (i j : ℕ)
    (x y u v a b : ℝ) : Prop extends Cross d A B h i j x y a b where
  left_lower : (a+2*ε)*weight d A B h j ≤ x-u
  right_lower : (b+2*ε)*weight d A B h i ≤ y-v
  left_upper : x-u ≤ 2*weight d A B h j
  right_upper : y-v ≤ 2*weight d A B h i
  change : |(x-u)-(y-v)| ≤ 2*gap h i j*ε*max (weight d A B h j) (weight d A B h i)

theorem Regular.pair (hr : Regular d A B ε h i j x y u v a b)
    (hd : 0 < d) (hl : 2 ≤ log d) (hv : Valid d h) (hij : i < j)
    (hm : pad d A ≤ M d) (he : 1+2*M d/cap d B ≤ ε*pad d A) :
    PairBound (gap h i j) x y u v := by
  have hw := (weight_pos hd hl hv j A B).le
  have hz := (weight_pos hd hl hv i A B).le
  have hε := nonneg_of_mul_nonneg_left
    ((show 0 ≤ 1+2*M d/cap d B by
      have := M_pos hd hl
      have := cap_pos hd hl B
      positivity).trans he) (pad_pos hl A)
  have hg : 0 ≤ gap h i j := (sub_pos.mpr (hv.ct_mono hij)).le
  apply PairBound.of_regular (mul_nonneg hr.left_nonneg hw) (mul_nonneg hr.right_nonneg hz)
    hw hz hε hg _ _ (hr.toCross.sq hd hl hv hij) (weight_ratio hd hl hv hij hm he)
    hr.left_upper hr.right_upper hr.change
  · rw [← add_mul]; exact hr.left_lower
  · rw [← add_mul]; exact hr.right_lower

theorem Cross.paid (hc : Cross d A B h i j x y a b)
    (hd : 0 < d) (hl : 2 ≤ log d) (hv : Valid d h) (hij : i < j)
    {c : ℝ} (hp : 0 ≤ c)
    (ha : a*weight d A B h j+c ≤ x-u) (hb : b*weight d A B h i+c ≤ y-v)
    (ht : |(x-u)-(y-v)| ≤ 2*gap h i j*c) : PairBound (gap h i j) x y u v := by
  apply PairBound.of_credit (mul_nonneg hc.left_nonneg (weight_pos hd hl hv j A B).le)
    (mul_nonneg hc.right_nonneg (weight_pos hd hl hv i A B).le)
    (by linarith) (by linarith) (hc.sq hd hl hv hij)
  rw [← sq_abs ((x-u)-(y-v))]
  refine (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans ?_
  have h₀ := mul_le_mul (show c ≤ x-u-a*weight d A B h j by linarith)
    (show c ≤ y-v-b*weight d A B h i by linarith) hp (by linarith)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₀
    (show 0 ≤ 4 * gap h i j ^ 2 by positivity))
  ring

/-- It suffices to test horizontal edges as gap-one pairs. The value
on the hypothetical reverse side need only satisfy the pair test. -/
theorem dual_of_pairs {V : Potential}
    (hv : ∀ {m h i}, m < q → Level d m h → Legal d h i → Legal d (grow h i) i →
      V (grow h i) i ≤ V h i)
    (hp : ∀ {m h i j}, m < q → Level d m h → i < j → Legal d h i →
      (Legal d h j ∨ (j = i+1 ∧ h i = h j)) →
      PairBound (gap h i j) (V h i) (V h j) (V (grow h j) i) (V (grow h i) j)) :
    Dual d q V := by
  refine ⟨hv,?_,?_⟩
  · intro m h i hm l hi he
    have hh := hp hm l (Nat.lt_succ_self i) hi (.inr ⟨rfl,he⟩)
    have hg : gap h i (i+1) = 1 := by
      rw [gap,ct,ct,he,Nat.cast_succ]
      ring
    rw [hg] at hh
    exact hh.horizontal
  intro m h i j hm l hij hi hj
  exact hp hm l hij hi (.inl hj)

end Transpose.Cells.LowFree
