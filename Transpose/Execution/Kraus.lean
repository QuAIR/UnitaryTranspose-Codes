module

public import Transpose.Execution.Process

@[expose] public section

/-!
# Keeping a finite outcome register

Recording the Kraus index, with its amplitude, converts a complete instrument
to a known isometry. Further known isometries may be chosen by that index.
The register is retained in the circuit. Partial trace appears only in the
identity comparing the recorded branches with the original channel.
-/
noncomputable section
set_option autoImplicit false
namespace Transpose.Execution
open Matrix
variable {I X Y Z : Type}

/-- Stack all Kraus maps, retaining the outcome as a memory coordinate. -/
def record (K : I → Matrix Y X ℂ) : Matrix (I × Y) X ℂ :=
  Matrix.of fun a j => K a.1 a.2 j

theorem record_gram [Fintype I] [Fintype Y] (K : I → Matrix Y X ℂ) :
    (record K)ᴴ * record K = ∑ a, (K a)ᴴ * K a := by
  ext i j
  rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

theorem record_iso [Fintype I] [Fintype Y] [DecidableEq X] {K : I → Matrix Y X ℂ}
    (complete : ∑ a, (K a)ᴴ * K a = 1) : Iso (record K) :=
  (record_gram K).trans complete

/-- Each diagonal block is the original subnormalized branch. -/
theorem record_block [Fintype X] (K : I → Matrix Y X ℂ) (ρ : Matrix X X ℂ)
    (a : I) (i j : Y) :
    (record K * ρ * (record K)ᴴ) (a,i) (a,j) = (K a * ρ * (K a)ᴴ) i j := rfl

/-- Nonselective readout reproduces the sum of all the Kraus branches. -/
theorem record_trace [Fintype X] [Fintype I] (K : I → Matrix Y X ℂ)
    (ρ : Matrix X X ℂ) :
    Matrix.of (fun i j => ∑ a, (record K * ρ * (record K)ᴴ) (a,i) (a,j)) =
      ∑ a, K a * ρ * (K a)ᴴ := by
  ext i j
  rw [Matrix.sum_apply]
  rfl

/-- The retained index may control known operations between calls. -/
def controlled [DecidableEq I] (L : I → Matrix Z Y ℂ) : Matrix (I × Z) (I × Y) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 then L a.1 a.2 b.2 else 0

theorem controlled_iso [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Y]
    {L : I → Matrix Z Y ℂ} (h : ∀ a, Iso (L a)) : Iso (controlled L) := by
  unfold Iso
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases e : a = b
  · subst b
    have he := congrFun (congrFun (show (L a)ᴴ * L a = 1 from h a) i) j
    simpa [controlled, Matrix.mul_apply, Matrix.one_apply, ite_mul, mul_ite,
      Finset.sum_ite_irrel] using he
  · simp [controlled, ite_mul, mul_ite, Finset.sum_ite_irrel, e, Ne.symm e]

theorem controlled_record [Fintype I] [DecidableEq I] [Fintype Y]
    (L : I → Matrix Z Y ℂ) (K : I → Matrix Y X ℂ) :
    controlled L * record K = record (fun a => L a * K a) := by
  ext ⟨a,i⟩ j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, controlled, record,
    ite_mul, Finset.sum_ite_irrel]

/-- A complete instrument and outcome-dependent known operations fit
between two slots without adding any query. -/
theorem Process.instrument {d q : ℕ} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] {A : Type} [DecidableEq A]
    {W : Op d → Matrix X A ℂ} (hW : Process d q W)
    {K : I → Matrix Y X ℂ} (complete : ∑ a, (K a)ᴴ * K a = 1)
    {L : I → Matrix Z Y ℂ} (hL : ∀ a, Iso (L a)) :
    Process d q (fun U => record (fun a => L a * K a) * W U) := by
  rw [← controlled_record]
  exact hW.post ((controlled_iso hL).comp (record_iso complete))

end Transpose.Execution
