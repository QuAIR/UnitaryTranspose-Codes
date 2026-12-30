module

public import Transpose.Comparison.GlobalSmooth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-! A local comparison that needs no differentiability. The two integrals
measure changes on opposite edges of the same coordinate square. -/
noncomputable section
set_option autoImplicit false
namespace Transpose
open Real

namespace Weak

def K (t : ℝ) := exp (t/2) - exp (-(t/2))

def Near (n : ℕ) (r s : Marks) (u : ℝ) : Prop :=
  ∀ k ≤ n, |r k - s k| ≤ u

def shift (r : Marks) (i : ℕ) (z : ℝ) : Marks :=
  fun k => r k + if k = i then z else 0

def edge (f : Marks → ℝ) (r : Marks) (i j : ℕ) (δ : ℝ) : ℝ :=
  ∫ z in (0:ℝ)..δ, f (shift (shift r i z) j δ) - f (shift r i z)

end Weak
open Weak

structure WeakSmooth (c : ℝ) where
  P : ℕ → Marks → ℕ → ℝ
  W : ℕ → Marks → ℕ → ℕ → ℝ
  A : ℕ
  C : ℝ
  Cge : 1 ≤ C
  low : ∀ {n : ℕ} (r : Marks) {i}, i ≤ n → r i - c*((n:ℝ)+1) ≤ P n r i
  high : ∀ {n : ℕ} (r : Marks) {i}, i ≤ n → P n r i ≤ r i
  mono : ∀ {n : ℕ} (r s : Marks) {i}, i ≤ n →
    (∀ k ≤ n, r k ≤ s k) → P n r i ≤ P n s i
  lip : ∀ {n : ℕ} (r s : Marks) {i u}, i ≤ n →
    Near n r s u → |P n r i - P n s i| ≤ u
  swap : ∀ {n : ℕ} (r : Marks) {i j}, i ≤ n → j ≤ n →
    P n (r ∘ Equiv.swap i j) i = P n r j
  unit : ∀ {n : ℕ} (r : Marks) {i j}, i ≤ n → j ≤ n →
    0 ≤ W n r i j ∧ W n r i j ≤ 1
  gap : ∀ {n : ℕ} (r : Marks) {i j}, i ≤ n → j ≤ n →
    P n r j - P n r i = K (r j - r i) * W n r i j
  regular : ∀ {n : ℕ} (r s : Marks) {i j u}, i ≤ n → j ≤ n →
    Near n r s u → |W n r i j - W n s i j| ≤ C*((n:ℝ)+1)^A * u
  square : ∀ {n : ℕ} (r : Marks) {i j δ}, i ≤ n → j ≤ n → i ≠ j →
    0 < δ → δ ≤ 1 →
    δ^2 * (W n r i j - C*((n:ℝ)+1)^A * δ) ≤
      √(edge (fun s => P n s i) r i j δ * edge (fun s => P n s j) r j i δ)

end Transpose
