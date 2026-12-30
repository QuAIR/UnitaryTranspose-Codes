module

public import Transpose.Paths.Eval.Functional

@[expose] public section

/-! Before an oracle call, expose the factor j of the physical output.
The old mark i and this factor are now two adjacent ambient indices. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval
open Matrix Finset
variable {d m : ℕ} (T : Theory d)

def pre (C : FrameCoeffs T m) : Pair T m :=
  Matrix.of fun x r => C x.1 ((r.1,x.2),r.2)

def unpre (D : Pair T m) : FrameCoeffs T m :=
  Matrix.of fun x r => D (x,r.1.2) (r.1.1,r.2)

@[simp] theorem unpre_pre (C : FrameCoeffs T m) : unpre T (pre T C) = C := rfl
@[simp] theorem pre_unpre (D : Pair T m) : pre T (unpre T D) = D := rfl

theorem pre_mul (C : FrameCoeffs T m) (P : Sq (T.ι × Fin d)) :
    pre T (P*C) = up (Fin d) P * pre T C := by
  ext ⟨x,j⟩ ⟨r,a⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [up_apply,ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true]
  rfl

theorem pair_entry (D E : Pair T m) (M : Sq (T.ι × Fin d)) (r : Fin m) (a b : T.ι) :
    (Dᴴ * up (Fin d) M * E) (r,a) (r,b) =
    ∑ j, ((unpre T D)ᴴ * M * unpre T E) ((r,j),a) ((r,j),b) := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [conjTranspose_apply,conjTranspose_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [up_apply,ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true]
  rfl

def joint (D : Pair T m) : Sq ((T.ι × Fin d) × Fin d) →ₗ[ℝ] ℝ :=
  tally (fun a b => up (Fin d) (up (Fin d) (Gram T a b))) D

variable (reg : T.Regular)
include reg

theorem pair_matrix (D E : Pair T m) :
    bracket T (unpre T D) (unpre T E) =
      ∑ r, ∑ a, ∑ b, (Dᴴ * up (Fin d) (up (Fin d) (Gram T a b)) * E) (r,a) (r,b) := by
  rw [bracket_matrix T reg,Fintype.sum_prod_type]
  simp_rw [pair_entry]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem joint_apply (D : Pair T m) (Q : Sq ((T.ι × Fin d) × Fin d)) :
    joint T D Q = (bracket T (unpre T D) (unpre T (Q*D))).re := by
  rw [pair_matrix T reg]
  rfl

theorem joint_up (C : FrameCoeffs T m) (P : Sq (T.ι × Fin d)) :
    joint T (pre T C) (up (Fin d) P) = read T C P := by
  rw [joint_apply T reg, ← pre_mul,unpre_pre,unpre_pre,read_apply T reg]

theorem joint_square (D : Pair T m) {M : Sq ((T.ι × Fin d) × Fin d)}
    (hm : Compatible₂ T M) :
    joint T D (Mᴴ*M) = power T (unpre T (M*D)) := by
  rw [power,pair_matrix T reg]
  exact tally_square _ _ _ fun a b => hm.adj _ (gram_sym reg a b)

theorem joint_nonneg (D : Pair T m) {M : Sq ((T.ι × Fin d) × Fin d)}
    (hm : Compatible₂ T M) : 0 ≤ joint T D (Mᴴ*M) := by
  rw [joint_square T reg D hm]
  exact power_nonneg _ _

end Transpose.Paths.Eval
