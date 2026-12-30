module

public import Transpose.Comparison.GlobalSmooth

@[expose] public section

/-! Comparison data on the log-odds cube. The index bound n denotes n + 1
positions. Only the two price estimates use the radius R. Keeping the
one-coordinate estimates global also covers formal horizontal increments. -/
noncomputable section
set_option autoImplicit false
namespace Transpose
open Real

/-- A smooth comparison with price c on the closed cube of radius R. -/
structure CubeSmooth (c R : ℝ) where
  P : ℕ → Marks → ℕ → ℝ
  J : ℕ → Marks → ℕ → ℕ → ℝ
  A : ℕ
  C : ℝ
  Cge : 1 ≤ C
  low : ∀ {n : ℕ} (r : Marks) {i}, i ≤ n → (∀ k ≤ n, |r k| ≤ R) →
    r i - c*((n:ℝ)+1) ≤ P n r i
  high : ∀ {n : ℕ} (r : Marks) {i}, i ≤ n → (∀ k ≤ n, |r k| ≤ R) →
    P n r i ≤ r i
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
