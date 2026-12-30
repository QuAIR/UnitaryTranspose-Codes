module

public import Transpose.Cells.Resolution

@[expose] public section

/-! Exact one-call dual inequalities. The entries x,y refer to the
input marks i,j and u,v to the same marks after consuming j,i.
The first inequality is the trace and the second the determinant. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells
open Finset
abbrev Potential := Columns → ℕ → ℝ

structure PairBound (g x y u v : ℝ) : Prop where
  tr : u+v ≤ x+y
  det : (x-y)*(u-v) ≤ g^2*((x-u)*(y-v))

structure Dual (d m : ℕ) (V : Potential) : Prop where
  vertical : ∀ {q h i}, q < m → Level d q h → Legal d h i → Legal d (grow h i) i →
    V (grow h i) i ≤ V h i
  horizontal : ∀ {q h i}, q < m → Level d q h → Legal d h i → h i = h (i+1) →
    V (grow h i) (i+1) ≤ V h i
  pair : ∀ {q h i j}, q < m → Level d q h → i < j → Legal d h i → Legal d h j →
    PairBound (gap h i j) (V h i) (V h j) (V (grow h j) i) (V (grow h i) j)

variable {d m q i j : ℕ} {h : Columns}

theorem Legal.classify (_hi : Legal d h i) (hj : Legal d (grow h i) j) :
    j = i ∨ (j = i+1 ∧ h i = h (i+1)) ∨ Legal d h j := by
  by_cases hji : j = i
  · exact Or.inl hji
  rw [Legal, grow_ne _ hji] at hj
  rcases hj.2 with h0|hh
  · exact Or.inr (Or.inr ⟨hj.1,Or.inl h0⟩)
  by_cases hx : j-1 = i
  · rw [hx,grow_self] at hh
    by_cases hj0 : j = 0
    · exact Or.inr (Or.inr ⟨hj.1,Or.inl hj0⟩)
    have he : j = i+1 := by omega
    by_cases ht : h j < h i
    · exact Or.inr (Or.inr ⟨hj.1,Or.inr (by rw [hx]; exact ht)⟩)
    exact Or.inr (Or.inl ⟨he,by rw [← he]; omega⟩)
  rw [grow_ne _ hx] at hh
  exact Or.inr (Or.inr ⟨hj.1,Or.inr hh⟩)

theorem Legal.right (hi : Legal d h i) (he : h i = h (i+1)) :
    Legal d (grow h i) (i+1) ∧ ¬ Legal d h (i+1) := by
  rw [Legal,Legal,grow_ne _ (by omega : i+1 ≠ i),Nat.add_sub_cancel,grow_self,← he]
  exact ⟨⟨hi.1,Or.inr (Nat.lt_succ_self _)⟩,fun h => by rcases h.2 with h|h <;> omega⟩

def payout (V : Potential) (d q : ℕ) (h : Columns) : ℝ :=
  ∑ i ∈ range (q+2), prob d h (q+1) i * V h i

end Transpose.Cells
