module

public import Transpose.Compiler.Embed

@[expose] public section

/-!
# Finite input and output systems

Between queries we may name a finite system by a tuple of wire coordinates
instead of a single integer. The only query constructor still uses one
ordinary d-dimensional wire. On the input and output of the paper, this
presentation describes exactly the original inductive relation.
-/
noncomputable section
set_option autoImplicit false
namespace Transpose.Execution
open Matrix Compiler
open scoped Kronecker

/-- A process may have arbitrary finite boundary systems. Intermediate slots
always have an ordinary query wire and one finite memory register. -/
inductive Process (d : ℕ) {X : Type} [DecidableEq X] :
    {Y : Type} → [Fintype Y] → [DecidableEq Y] → ℕ → (Op d → Matrix Y X ℂ) → Prop where
  | known {Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix Y X ℂ) (ha : Iso A) :
      Process d 0 (fun _ => A)
  | slot {Y : Type} [Fintype Y] [DecidableEq Y] {q m : ℕ}
      {W : Op d → Matrix (Register d m) X ℂ}
      (prev : Process d q W) (A : Matrix Y (Register d m) ℂ) (ha : Iso A) :
      Process d (q + 1) (fun U => A * (forward m U * W U))

namespace Process
variable {d m q p : ℕ} {X Y Z : Type} [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {A : Op d → Matrix Y X ℂ}

theorem iso (h : Process d q A) {U : Op d} (hu : Iso U) : Iso (A U) := by
  induction h with
  | known _ ha => exact ha
  | slot _ _ ha ih => exact ha.comp ((forward_iso _ hu).comp ih)

/-- Append a known operation without adding a query. -/
theorem post [Fintype Z] [DecidableEq Z] (h : Process d q A)
    {B : Matrix Z Y ℂ} (hb : Iso B) : Process d q (fun U => B * A U) := by
  induction h with
  | known _ ha => exact .known _ (hb.comp ha)
  | slot prev C hc =>
    simp only [← Matrix.mul_assoc B C]
    exact .slot prev _ (hb.comp hc)

/-- Queries add under composition, even when the second input was not acted
on by the first part of the circuit. -/
theorem seq [Fintype Z] [DecidableEq Z] {B : Op d → Matrix Z Y ℂ}
    (ha : Process d p A) (hb : Process d q B) :
    Process d (p+q) (fun U => B U * A U) := by
  induction hb with
  | known _ h => exact ha.post h
  | slot _ C hc ih =>
    simp only [Matrix.mul_assoc]
    exact .slot ih C hc

theorem fromSlots {W : Op d → Frame d m} (hw : Realizes d q m W) :
    Process d q W := by
  induction hw with
  | initial A h => exact .known A h
  | next _ B h ih => exact .slot ih B h

theorem lower {W : Op d → Matrix Y (Fin d) ℂ} (h : Process d q W)
    {B : Matrix (Register d m) Y ℂ} (hb : Iso B) :
    Realizes d q m (fun U => B * W U) := by
  induction h generalizing m with
  | known _ ha => exact .initial _ (hb.comp ha)
  | @slot Y _ _ q k V prev C hc ih =>
    have hv : Realizes d q k V := by
      simpa only [Matrix.one_mul] using
        (ih (B := (1 : Matrix (Register d k) (Register d k) ℂ)) (by simp [Iso]))
    simp only [← Matrix.mul_assoc B C]
    exact .next hv _ (hb.comp hc)

theorem realizes_iff {W : Op d → Frame d m} : Process d q W ↔ Realizes d q m W := by
  refine ⟨fun h => ?_, fromSlots⟩
  simpa only [Matrix.one_mul] using
    (h.lower (B := (1 : Matrix (Register d m) (Register d m) ℂ)) (by simp [Iso]))

end Process
end Transpose.Execution
