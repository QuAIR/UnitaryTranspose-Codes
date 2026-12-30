module

public import Transpose.Execution.Process

@[expose] public section

/-!
# Routing and untouched subsystems

Reindexing is implemented by fixed permutation matrices. Tensoring a
process with an untouched system preserves the number of ordinary calls.
-/
noncomputable section
set_option autoImplicit false
namespace Transpose.Execution
open Matrix
open scoped Kronecker

variable {X Y Z T : Type} {d p q m : ℕ}

theorem perm_iso [Fintype X] [DecidableEq Y] [DecidableEq Z]
    (r : X ≃ Z) (c : Y ≃ Z) : Iso ((1 : Matrix Z Z ℂ).submatrix r c) := by
  let instZ : Fintype Z := Fintype.ofEquiv _ r
  rw [Iso, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.submatrix_one_equiv]

theorem tensor_iso [Fintype Y] [DecidableEq X] [Fintype T] [DecidableEq Z]
    {A : Matrix Y X ℂ} {B : Matrix T Z ℂ} (ha : Iso A) (hb : Iso B) :
    Iso (A ⊗ₖ B) := by
  rw [Iso, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    show Aᴴ * A = 1 from ha, show Bᴴ * B = 1 from hb, Matrix.one_kronecker_one]

namespace Process
variable [DecidableEq X] [Fintype Y] [DecidableEq Y] {A B : Op d → Matrix Y X ℂ}

theorem congr (h : Process d p A) (he : ∀ U, A U = B U) : Process d p B :=
  (funext he : A = B) ▸ h

/-- Change the two boundary labelings using fixed known permutations. -/
theorem route [Fintype X] [Fintype Z] [DecidableEq Z] [DecidableEq T]
    (h : Process d p A) (r : Z ≃ Y) (c : T ≃ X) :
    Process d p (fun U => (A U).submatrix r c) := by
  have h' := ((known (d := d) _ (perm_iso (Equiv.refl X) c)).seq h).post
    (perm_iso r (Equiv.refl Y))
  rw [Nat.zero_add] at h'
  apply h'.congr
  intro U
  rw [Matrix.mul_submatrix_one, Matrix.one_submatrix_mul]
  rfl

/-- Query the last wire with an arbitrary finite spectator system. -/
theorem wire (d : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] :
    Process d 1 (fun U => (1 : Matrix Z Z ℂ) ⊗ₖ U) := by
  let k := Fintype.card Z
  let e := Fintype.equivFin Z
  have h₁ : Iso (1 : Matrix (Register d k) (Register d k) ℂ) := by simp [Iso]
  have h : Process d 1 (fun U => forward k U) := by
    simpa only [Matrix.one_mul,Matrix.mul_one] using
      (slot (d := d) (known _ h₁) _ h₁)
  apply (h.route (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _))).congr
  intro U
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [forward, Matrix.one_apply, e.injective.eq_iff]

theorem single (d : ℕ) : Process d 1 (fun U => U) := by
  let e := (Equiv.uniqueProd (Fin d) Unit).symm
  apply ((wire d Unit).route e e).congr
  intro U
  ext i j
  change (1 : Matrix Unit Unit ℂ) () () * U i j = U i j
  simp

/-- Carry an untouched spectator, bundling it into the memory of each slot. -/
theorem left (h : Process d p A) (Z : Type) [Fintype Z] [DecidableEq Z] :
    Process d p (fun U => (1 : Matrix Z Z ℂ) ⊗ₖ A U) := by
  have hi : Iso (1 : Matrix Z Z ℂ) := by simp [Iso]
  induction h with
  | known _ ha => exact .known _ (tensor_iso hi ha)
  | @slot Y _ _ q k W prev C hc ih =>
    let e := (Equiv.prodAssoc Z (Fin k) (Fin d)).symm
    have hw : Process d 1 (fun U => (1 : Matrix Z Z ℂ) ⊗ₖ forward k U) := by
      apply ((wire d (Z × Fin k)).route e e).congr
      intro U
      rw [forward, ← Matrix.kronecker_assoc, Matrix.one_kronecker_one]
      rfl
    apply ((ih.seq hw).post (tensor_iso hi hc)).congr
    intro U
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul]

theorem right [Fintype X] (h : Process d p A) (Z : Type) [Fintype Z] [DecidableEq Z] :
    Process d p (fun U => A U ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  apply ((h.left Z).route (Equiv.prodComm _ _) (Equiv.prodComm _ _)).congr
  intro U
  ext x y
  exact mul_comm _ _

/-- Running disjoint actions in sequence spends the sum of their queries. -/
theorem tensor [Fintype X] [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]
    {C : Op d → Matrix T Z ℂ} (ha : Process d p A) (hc : Process d q C) :
    Process d (p + q) (fun U => A U ⊗ₖ C U) := by
  apply ((ha.right Z).seq (hc.left Y)).congr
  intro U
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end Process
end Transpose.Execution
