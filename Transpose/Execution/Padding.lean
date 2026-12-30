module

public import Transpose.Compiler.Embed
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Using one layout for all slots

An isometry cannot decrease the dimension of the ambient system. Embed
each intermediate memory into the final one by the initial segment of its
basis. This embedding commutes with every query. Each known isometry between
two intermediate spaces extends to a known unitary on the fixed layout.
-/
noncomputable section
set_option autoImplicit false
namespace Transpose.Execution
open Matrix Compiler

variable {d m n k : ℕ}

/-- Isometric columns cannot outnumber the rows. -/
theorem iso_card {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    {A : Matrix Y X ℂ} (ha : Iso A) : Fintype.card X ≤ Fintype.card Y := by
  have h := (Matrix.rank_mul_le_right Aᴴ A).trans (Matrix.rank_le_card_height A)
  rw [show Aᴴ * A = 1 from ha, Matrix.rank_one] at h
  exact h

/-- The equal d-dimensional factors on the two sides may be cancelled. -/
theorem memory_le (hd : 0 < d)
    {A : Matrix (Register d n) (Register d m) ℂ} (ha : Iso A) : m ≤ n := by
  have h := iso_card ha
  simp only [Register, Fintype.card_prod, Fintype.card_fin] at h
  exact Nat.le_of_mul_le_mul_right h hd

/-- Nondecreasing memory is also sufficient. The canonical embedding
works on the entire system, preserving the query factor. -/
theorem memory_iff (hd : 0 < d) :
    (∃ A : Matrix (Register d n) (Register d m) ℂ, Iso A) ↔ m ≤ n :=
  ⟨fun ⟨_, ha⟩ => memory_le hd ha, fun h => ⟨_, widen_iso d (emb_iso h)⟩⟩

/-- Extend an isometric prescription on a subspace of a fixed finite space.
The entire family of columns is matched simultaneously. -/
theorem extend {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {A B : Matrix ι κ ℂ} (ha : Iso A) (hb : Iso B) :
    ∃ G : Matrix ι ι ℂ, Iso G ∧ G * A = B := by
  have h (i j : κ) : star (A.col i) ⬝ᵥ A.col j = star (B.col i) ⬝ᵥ B.col j :=
    congrFun (congrFun (show Aᴴ * A = Bᴴ * B from ha.trans hb.symm) i) j
  obtain ⟨G, hg, he⟩ := transport_unitary A.col B.col h
  exact ⟨G, hg, by ext i j; exact congrFun (he j) i⟩

/-- The same gate works for all input states and device values. -/
theorem padded_gate {A : Matrix (Register d n) (Register d m) ℂ}
    (ha : Iso A) (hm : m ≤ k) (hn : n ≤ k) :
    ∃ G : Matrix (Register d k) (Register d k) ℂ, Iso G ∧
      G * widen d (emb hm) = widen d (emb hn) * A :=
  extend (widen_iso d (emb_iso hm)) ((widen_iso d (emb_iso hn)).comp ha)

theorem widen_self (d m : ℕ) : widen d (emb (le_refl m)) = 1 := by
  have he : emb (le_refl m) = 1 := by
    ext i j
    simp [emb, Matrix.one_apply]
  rw [he, widen, Matrix.one_kronecker_one]

end Transpose.Execution
