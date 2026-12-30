module

public import Transpose.Compiler.Flow

@[expose] public section

/-! A finite collection of routes, including zero-weight routes, can all
share a single oracle call. The proof uses an orthogonal sum of memories. -/
noncomputable section
set_option autoImplicit false
open Matrix Finset
namespace Transpose.Compiler

variable {ι κ : Type} {d m n : ℕ} {K L K' L' : Kernel d}

theorem after_eq_call (A : Op d → Frame d m) : after A = call A := by
  funext U
  ext ⟨a,i⟩ j
  simp only [after, call, forward, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply]
  simp [ite_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]

def pack (e : κ ≃ ι) (A : Op d → Matrix (ι × Fin d) (Fin d) ℂ)
    (U : Op d) : Matrix (κ × Fin d) (Fin d) ℂ :=
  Matrix.of fun ai j => A U (e ai.1, ai.2) j

theorem gram_pack [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (A : Op d → Matrix (ι × Fin d) (Fin d) ℂ) :
    gram (pack e A) = gram A := by
  funext U V
  ext i j
  rw [gram, gram, Matrix.mul_apply, Matrix.mul_apply]
  apply Fintype.sum_equiv (e.prodCongr (Equiv.refl _))
  rintro ⟨k,l⟩
  rfl

theorem call_pack (e : κ ≃ ι) (A : Op d → Matrix (ι × Fin d) (Fin d) ℂ) :
    call (pack e A) = pack e (call A) := by
  funext U
  ext ⟨a,i⟩ j
  rfl

theorem Step.of_call [Fintype ι] (A : Op d → Matrix (ι × Fin d) (Fin d) ℂ)
    (hk : EqOn (gram A) K) (hl : EqOn (gram (call A)) L) : Step K L := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, pack e A, ?_, ?_⟩
  · rw [gram_pack]; exact hk
  · rw [after_eq_call, call_pack, gram_pack]; exact hl

theorem Step.zero : Step (0 : Kernel d) 0 := by
  refine ⟨0,fun _ => 0,?_,?_⟩
  · intro U V _ _; simp [gram]
  · intro U V _ _; simp [gram,after]

def beside (A : Op d → Matrix (ι × Fin d) (Fin d) ℂ)
    (B : Op d → Matrix (κ × Fin d) (Fin d) ℂ)
    (U : Op d) : Matrix ((ι ⊕ κ) × Fin d) (Fin d) ℂ :=
  Matrix.of fun ai j => Sum.elim (fun a => A U (a,ai.2) j) (fun a => B U (a,ai.2) j) ai.1

theorem call_beside (A : Op d → Matrix (ι × Fin d) (Fin d) ℂ)
    (B : Op d → Matrix (κ × Fin d) (Fin d) ℂ) :
    call (beside A B) = beside (call A) (call B) := by
  funext U
  ext ⟨a,i⟩ j
  cases a <;> rfl

theorem gram_beside [Fintype ι] [Fintype κ] (A : Op d → Matrix (ι × Fin d) (Fin d) ℂ)
    (B : Op d → Matrix (κ × Fin d) (Fin d) ℂ) :
    gram (beside A B) = gram A + gram B := by
  funext U V
  ext i j
  simp only [Pi.add_apply, gram, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fintype.sum_sum_type]
  rfl

theorem Step.add (h : Step K L) (g : Step K' L') : Step (K+K') (L+L') := by
  obtain ⟨m,A,ha,ha'⟩ := h
  obtain ⟨n,B,hb,hb'⟩ := g
  refine Step.of_call (beside A B) ?_ ?_
  · rw [gram_beside]
    intro U V hu hv
    simp only [Pi.add_apply, ha U V hu hv, hb U V hu hv]
  · rw [call_beside, gram_beside, ← after_eq_call, ← after_eq_call]
    intro U V hu hv
    simp only [Pi.add_apply, ha' U V hu hv, hb' U V hu hv]

theorem gram_scale [Fintype ι] (A : Op d → Matrix ι (Fin d) ℂ) (r : ℝ) :
    gram (fun U => r • A U) = r^2 • gram A := by
  funext U V
  simp only [gram, Pi.smul_apply, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, sq]

theorem Step.scale (h : Step K L) (r : ℝ) : Step (r^2 • K) (r^2 • L) := by
  obtain ⟨m,A,ha,hb⟩ := h
  refine ⟨m,fun U => r • A U,?_,?_⟩
  · rw [gram_scale]
    intro U V hu hv
    simp only [Pi.smul_apply, ha U V hu hv]
  · have h₀ : after (fun U => r • A U) = fun U => r • after A U := by
      funext U
      exact Matrix.mul_smul _ _ _
    rw [h₀, gram_scale]
    intro U V hu hv
    simp only [Pi.smul_apply, hb U V hu hv]

theorem Step.smul {r : ℝ} (h : Step K L) (hr : 0 ≤ r) : Step (r • K) (r • L) := by
  simpa only [Real.sq_sqrt hr] using h.scale (Real.sqrt r)

theorem Step.sum {α : Type*} {f g : α → Kernel d} (s : Finset α)
    (h : ∀ i ∈ s, Step (f i) (g i)) :
    Step (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Step.zero
  | @insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact (h x (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Step.atTick (h : Step K L) (s t : ℤ) :
    Step (atTick s K t) (atTick s L t) := by
  unfold Compiler.atTick
  split
  · exact h
  · exact Step.zero

end Transpose.Compiler
