module

public import Transpose.Model.Reference

@[expose] public section

/-! Reduced states with an untouched reference. The identities are linear
in an arbitrary input matrix, so in particular they cover mixed inputs. -/

noncomputable section
set_option autoImplicit false
namespace Transpose
open Matrix Compiler
open scoped Kronecker

variable {d m q : ℕ} {W : Op d → Frame d m} {U : Op d}
variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Trace out precisely the memory component, keeping the data and reference. -/
def traceMemory (X : Matrix (Register d m × R) (Register d m × R) ℂ) :
    Matrix (Fin d × R) (Fin d × R) ℂ :=
  Matrix.of fun i k => ∑ a, X ((a,i.1),i.2) ((a,k.1),k.2)

/-- A matrix block indexed by two reference coordinates. -/
def blockAt {D : Type*} (X : Matrix (D × R) (D × R) ℂ) (r t : R) : Matrix D D ℂ :=
  Matrix.of fun i j => X (i,r) (j,t)

theorem block_conjugate {D : Type*} (A : Matrix D (Fin d) ℂ)
    (X : Matrix (Fin d × R) (Fin d × R) ℂ) (r t : R) :
    blockAt ((A ⊗ₖ (1 : Matrix R R ℂ)) * X * (A ⊗ₖ (1 : Matrix R R ℂ))ᴴ) r t =
      A * blockAt X r t * Aᴴ := by
  ext i k
  simp [blockAt,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Matrix.one_apply,ite_mul,mul_ite]

theorem traceMemory_block (A : Frame d m)
    (X : Matrix (Fin d × R) (Fin d × R) ℂ) (r t : R) :
    blockAt (traceMemory ((A ⊗ₖ (1 : Matrix R R ℂ)) * X *
      (A ⊗ₖ (1 : Matrix R R ℂ))ᴴ)) r t = data A (blockAt X r t) := by
  ext i k
  change (∑ a, blockAt ((A ⊗ₖ (1 : Matrix R R ℂ)) * X *
    (A ⊗ₖ (1 : Matrix R R ℂ))ᴴ) r t (a,i) (a,k)) = _
  rw [block_conjugate]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul,data,Matrix.of_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem data_with_reference {A : Frame d m}
    (h : ∀ X, data A X = Uᵀ * X * bar U)
    (X : Matrix (Fin d × R) (Fin d × R) ℂ) :
    traceMemory ((A ⊗ₖ (1 : Matrix R R ℂ)) * X * (A ⊗ₖ (1 : Matrix R R ℂ))ᴴ) =
      (Uᵀ ⊗ₖ (1 : Matrix R R ℂ)) * X * (Uᵀ ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  ext ⟨i,r⟩ ⟨k,t⟩
  have he := (traceMemory_block A X r t).trans (h _)
  have hb : (Uᵀ)ᴴ = bar U := by ext; rfl
  rw [← hb,← block_conjugate] at he
  exact congrFun (congrFun he i) k

theorem exact_mixed_reference (hd : 0 < d) (hw : Realizes d q m W)
    (he : Exact .free W) (hu : Iso U)
    (X : Matrix (Fin d × R) (Fin d × R) ℂ) :
    traceMemory ((W U ⊗ₖ (1 : Matrix R R ℂ)) * X * (W U ⊗ₖ (1 : Matrix R R ℂ))ᴴ) =
      (Uᵀ ⊗ₖ (1 : Matrix R R ℂ)) * X * (Uᵀ ⊗ₖ (1 : Matrix R R ℂ))ᴴ :=
  data_with_reference ((exact_free_iff hd hw).mp he U hu) X

/-- A one-dimensional reference suffices for the converse. -/
theorem exact_mixed_iff (hd : 0 < d) (hw : Realizes d q m W) :
    Exact .free W ↔ ∀ (S : Type) [Fintype S] [DecidableEq S] (U : Op d), Iso U →
      ∀ X : Matrix (Fin d × S) (Fin d × S) ℂ,
      traceMemory ((W U ⊗ₖ (1 : Matrix S S ℂ)) * X * (W U ⊗ₖ (1 : Matrix S S ℂ))ᴴ) =
        (Uᵀ ⊗ₖ (1 : Matrix S S ℂ)) * X * (Uᵀ ⊗ₖ (1 : Matrix S S ℂ))ᴴ := by
  refine ⟨fun he _ _ _ _ hu X => exact_mixed_reference hd hw he hu X,fun h => ?_⟩
  apply (exact_free_iff hd hw).mpr
  intro U hu X
  let Y : Matrix (Fin d × Unit) (Fin d × Unit) ℂ := Matrix.of fun i j => X i.1 j.1
  have ht := traceMemory_block (W U) Y () ()
  rw [h Unit U hu Y,block_conjugate] at ht
  exact ht.symm

end Transpose
