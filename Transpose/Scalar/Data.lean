module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Scalar endpoint comparison in the ordinary midpoint sigmoid coordinate.
The parameter δ is cosh((rⱼ − rᵢ)/4) − 1. The spectators are indexed by I. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin
open Real

def A (u : ℝ) := u * (1-u)
def B (δ u : ℝ) := 1 + 2*δ*A u
def L (δ u : ℝ) := (u + δ*A u) / B δ u
def F (δ u : ℝ) := (1/2 : ℝ)*log (u/(1-u)) + (1-2*u) / B δ u
def k (u p : ℝ) := u * (1-p) / (p-u)
def W (v : ℕ → ℝ) (j : ℕ) := A (v j)
def X (I : Finset ℕ) (v : ℕ → ℝ) (t : ℝ) :=
  ∑ j ∈ I, W v j / (v j + t)
def D (I : Finset ℕ) (v : ℕ → ℝ) (δ u p : ℝ) :=
  X I v (k u p) - (F δ p - F δ u)
def T (u s : ℝ) := (A u - s^2) * (A s - A u) / A u
def κ (u s : ℝ) := (1-u-s) * (5/3 * (A u + A s + (1-s-u)^2/3) - (s-u))
def P (δ u : ℝ) := 1/2 - 2*A u * (1+δ*(1-2*A u)) / B δ u ^ 2
def Q (δ u : ℝ) := 1/4 - 2 * ((L δ u)^2 * (1-L δ u) +
  (1-3*L δ u) * (δ*(2+δ)*A u ^ 2 / B δ u ^ 2))

structure Data (I : Finset ℕ) (v : ℕ → ℝ) (δ u s : ℝ) : Prop where
  hv : ∀ j ∈ I, 0 < v j ∧ v j < 1
  hd : 0 ≤ δ
  hd' : δ ≤ 1/8
  hu : 0 < u
  hus : u < s
  hs : s^2 < A u
  mass : ∑ j ∈ I, W v j = P δ u
  moment : ∑ j ∈ I, W v j * v j ≤ Q δ u
  depth : ∀ p : ℝ, u < p → p ≤ 1-s → 0 ≤ D I v δ u p
  endpt : D I v δ u (1-s) = 0

def Pays (I : Finset ℕ) (v : ℕ → ℝ) (δ u s : ℝ) : Prop :=
  ∃ p : ℝ, u < p ∧ p ≤ 1-s ∧ T u s - δ * κ u s ≤ (p-u) * D I v δ u p

end Transpose.Robin
