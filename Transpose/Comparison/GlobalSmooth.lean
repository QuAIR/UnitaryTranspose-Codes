module

public import Transpose.Model.Basic

@[expose] public section

/-! A dimension-independent differential comparison in logarithmic coordinates.
The last two bounds are only used for passing to unit integer steps. -/
noncomputable section
set_option autoImplicit false
namespace Transpose
open Real
abbrev Marks := ℕ → ℝ

structure Smooth (c : ℝ) where
  P : ℕ → Marks → ℕ → ℝ
  J : ℕ → Marks → ℕ → ℕ → ℝ
  A : ℕ
  C : ℝ
  Cge : 1 ≤ C
  low : ∀ {n : ℕ} (r : Marks) {i}, i ≤ n → r i - c*((n:ℝ)+1) ≤ P n r i
  high : ∀ {n : ℕ} (r : Marks) {i}, i ≤ n → P n r i ≤ r i
  unit : ∀ {n : ℕ} (r : Marks) {i j}, i ≤ n → j ≤ n →
    0 ≤ J n r i j ∧ J n r i j ≤ 1
  cross : ∀ {n : ℕ} (r : Marks) {i j}, i ≤ n → j ≤ n →
    (P n r j - P n r i)^2 ≤
      (exp (r j - r i) + exp (-(r j - r i)) - 2) * (J n r i j * J n r j i)
  change : ∀ {n : ℕ} (r : Marks) {i j}, i ≤ n → j ≤ n →
    |J n r i j - J n r j i| ≤ C*((n:ℝ)+1)^A * |r j - r i|
  drop : ∀ {n : ℕ} (r s : Marks) {i j}, i ≤ n → j ≤ n →
    (∀ k ≤ n, k ≠ j → r k = s k) → s j ≤ r j →
    0 ≤ P n r i - P n s i ∧ P n r i - P n s i ≤ r j - s j ∧
    |P n r i - P n s i - J n r i j * (r j - s j)| ≤
      C*((n:ℝ)+1)^A * (r j - s j)^2

end Transpose
