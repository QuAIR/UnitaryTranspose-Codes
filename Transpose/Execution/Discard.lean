module

public import Transpose.Execution.Routing

@[expose] public section

/-!
# Moving a register discard to the output

The forgotten system can stay in memory as a spectator during the rest of
the circuit. The equality is linear on all matrices, including mixed inputs
and coherences with any other system carried in the live register.
-/
noncomputable section
set_option autoImplicit false
namespace Transpose.Execution
open Matrix
open scoped Kronecker

variable {I X Y Z : Type} [Fintype I]

/-- The partial trace over the first subsystem. -/
def traceMemory (ρ : Matrix (I × X) (I × X) ℂ) : Matrix X X ℂ :=
  ∑ a, ρ.submatrix (Prod.mk a) (Prod.mk a)

/-- Forgetting the first factor commutes with an operator acting only on the
second. Neither normalization nor a product-state assumption is needed. -/
theorem trace_spectator [DecidableEq I] [Fintype X] (A : Matrix Y X ℂ)
    (ρ : Matrix (I × X) (I × X) ℂ) :
    traceMemory (((1 : Matrix I I ℂ) ⊗ₖ A) * ρ * ((1 : Matrix I I ℂ) ⊗ₖ A)ᴴ) =
      A * traceMemory ρ * Aᴴ := by
  rw [traceMemory, traceMemory, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul,
    mul_ite, Finset.sum_ite_irrel]

/-- Both choices of discard time induce the same channel. Retaining the
system in a realization of the prefix adds no calls to the suffix. -/
theorem postpone_discard {d p q : ℕ} [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {A : Op d → Matrix (I × Y) X ℂ} {B : Op d → Matrix Z Y ℂ}
    (ha : Process d p A) (hb : Process d q B) :
    ∃ C : Op d → Matrix (I × Z) X ℂ, Process d (p+q) C ∧
      ∀ U (ρ : Matrix X X ℂ), traceMemory (C U * ρ * (C U)ᴴ) =
        B U * traceMemory (A U * ρ * (A U)ᴴ) * (B U)ᴴ := by
  refine ⟨_, ha.seq (hb.left I), ?_⟩
  intro U ρ
  rw [← trace_spectator, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Transpose.Execution
