module

public import Transpose.Execution.Routing

@[expose] public section

/-!
# Serializing parallel calls and preserving a late input

Use an explicit product of matrix entries for a parallel layer. Preparation
uses a one-dimensional source to create a program state. A second subsystem
carries the logical input identically throughout preparation, so that a
preparation prefix contributes its full query count.
-/
noncomputable section
set_option autoImplicit false
namespace Transpose.Execution
open Matrix Compiler
open scoped Kronecker

variable {d p q m : ℕ}

/-- The matrix of p parallel uses on an ordered p-tuple of d-level wires. -/
def parallel (p : ℕ) (U : Op d) : Matrix (Fin p → Fin d) (Fin p → Fin d) ℂ :=
  Matrix.of fun x y => ∏ i, U (x i) (y i)

/-- Each factor is routed through a single physical device in sequence. -/
theorem serialize (d p : ℕ) : Process d p (parallel p) := by
  induction p with
  | zero =>
    have he : (parallel 0 : Op d → _) = fun _ => 1 := by
      funext U
      ext x y
      simp [parallel, Matrix.one_apply, Subsingleton.elim x y]
    rw [he]
    exact .known _ (by simp [Iso])
  | succ p ih =>
    let e := (Fin.consEquiv (fun _ : Fin (p+1) => Fin d)).symm
    have h := ((Process.single d).tensor ih).route e e
    rw [Nat.add_comm 1 p] at h
    apply h.congr
    intro U
    ext x y
    change U (x 0) (y 0) * (∏ i : Fin p, U (x i.succ) (y i.succ)) = _
    exact (Fin.prod_univ_succ (fun i => U (x i) (y i))).symm

/-- A layer after any earlier prefix costs p, even with entangled inputs
and a finite spectator system. -/
theorem Process.parallel_layer {I X : Type} [Fintype I] [DecidableEq I] [DecidableEq X]
    {W : Op d → Matrix (I × (Fin p → Fin d)) X ℂ} (h : Process d q W) :
    Process d (q+p) (fun U => ((1 : Matrix I I ℂ) ⊗ₖ parallel p U) * W U) :=
  h.seq ((serialize d p).left I)

/-- Preparation acts on its own factors and carries an arbitrary input
throughout. The final workspace contains the resulting program. -/
theorem store_input {P : Op d → Matrix (Fin m) Unit ℂ} (prep : Process d p P) :
    Realizes d p m (fun U => env d (fun a => P U a ())) := by
  apply Process.realizes_iff.mp
  apply ((prep.right (Fin d)).route (Equiv.refl _) (Equiv.uniqueProd (Fin d) Unit).symm).congr
  intro U
  rfl

/-- A subsequent fixed-order algorithm adds its own query count to every
preparation call, without charging for the arrival of the input. -/
theorem prepare_then {n : ℕ} {P : Op d → Matrix (Fin m) Unit ℂ}
    {B : Op d → Matrix (Register d n) (Register d m) ℂ}
    (prep : Process d p P) (body : Process d q B) :
    Realizes d (p+q) n (fun U => B U * env d (fun a => P U a ())) :=
  Process.realizes_iff.mp ((Process.fromSlots (store_input prep)).seq body)

end Transpose.Execution
