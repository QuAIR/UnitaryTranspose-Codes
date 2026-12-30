module

public import Transpose.Compiler.Embed

@[expose] public section

/-! Simultaneous alignment for arbitrary finite-dimensional coordinate
spaces and arbitrary families of frames. The common isometry is
independent of the parameter, including when a family is redundant. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Compiler
open Matrix

variable {α β ι κ : Type} [Fintype α] [Fintype β] [DecidableEq α]

private theorem coordinate_isometry (h : Fintype.card α ≤ Fintype.card β) :
    ∃ E : Matrix β α ℂ, Iso E := by
  classical
  let e (a : α) := (Fintype.equivFin β).symm (Fin.castLE h (Fintype.equivFin α a))
  have hE : Function.Injective e := (Fintype.equivFin β).symm.injective.comp
    ((Fin.castLE_injective h).comp (Fintype.equivFin α).injective)
  refine ⟨Matrix.of (fun i j => if i = e j then 1 else 0),?_⟩
  unfold Iso
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp [hE.eq_iff,eq_comm]

/-- Simultaneous alignment without enlarging the target. The index type
of the family and the index type of the logical basis can be arbitrary. -/
theorem align_family (h : Fintype.card α ≤ Fintype.card β)
    (A : κ → Matrix α ι ℂ) (B : κ → Matrix β ι ℂ)
    (he : ∀ u v, (A u)ᴴ * A v = (B u)ᴴ * B v) :
    ∃ M : Matrix β α ℂ, Iso M ∧ ∀ u, M * A u = B u := by
  classical
  obtain ⟨E,hE⟩ := coordinate_isometry h
  let f (p : κ × ι) := E *ᵥ (A p.1).col p.2
  let g (p : κ × ι) := (B p.1).col p.2
  have hp (p q : κ × ι) : star (f p) ⬝ᵥ f q = star (g p) ⬝ᵥ g q := by
    unfold f
    rw [iso_mv hE]
    exact congrArg (fun K => K p.2 q.2) (he p.1 q.1)
  obtain ⟨U,hU,hu⟩ := transport_unitary f g hp
  refine ⟨U*E,hU.comp hE,?_⟩
  intro u
  rw [Matrix.mul_assoc]
  ext a i
  exact congrFun (hu (u,i)) a

/-- Put zero rows before the rows of a given matrix. -/
def zeroPad (α : Type) (A : Matrix β ι ℂ) : Matrix (α ⊕ β) ι ℂ :=
  Matrix.of fun x i => Sum.elim (fun _ => 0) (fun b => A b i) x

omit [DecidableEq α] in
theorem zeroPad_gram (A B : Matrix β ι ℂ) :
    (zeroPad α A)ᴴ * zeroPad α B = Aᴴ * B := by
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_sum_type,zeroPad]

theorem align_family_padded (A : κ → Matrix α ι ℂ) (B : κ → Matrix β ι ℂ)
    (he : ∀ u v, (A u)ᴴ * A v = (B u)ᴴ * B v) :
    ∃ M : Matrix (α ⊕ β) α ℂ, Iso M ∧ ∀ u, M * A u = zeroPad α (B u) := by
  refine align_family (by simp) A (fun u => zeroPad α (B u)) ?_
  intro u v
  rw [zeroPad_gram,he]

/-- In the register notation of the compiler, a nondecreasing workspace
already provides all the space needed for the alignment. -/
theorem bridge_of_le {d m n : ℕ} {A : Op d → Frame d m} {B : Op d → Frame d n}
    (hm : m ≤ n) (he : EqOn (gram A) (gram B)) :
    ∃ M : Matrix (Register d n) (Register d m) ℂ, Iso M ∧
      ∀ U : Op d, Iso U → M * A U = B U := by
  have hc : Fintype.card (Register d m) ≤ Fintype.card (Register d n) := by
    simpa [Register] using Nat.mul_le_mul_right d hm
  obtain ⟨M,hM,h⟩ := align_family hc
    (fun U : {U : Op d // Iso U} => A U.val) (fun U => B U.val)
    (fun U V => he U.val V.val U.property V.property)
  exact ⟨M,hM,fun U hU => h ⟨U,hU⟩⟩

end Transpose.Compiler
