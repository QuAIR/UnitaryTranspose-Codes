module

public import Transpose.Paths.Eval.Pair

@[expose] public section

/-! Evaluation after appending a fundamental factor and exchanging
the open slots is pointwise ordinary multiplication by the oracle. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval
open Matrix Finset

variable {d m : ℕ} (T : Theory d)

abbrev NextFrame (m : ℕ) :=
  Matrix ((T.ι × Fin d) × Fin d) (Register d m × (T.ι × Fin d)) ℂ

def post (D : Pair T m) : NextFrame T m :=
  Matrix.of fun x r => if r.1.2 = r.2.2 then D x (r.1.1,r.2.1) else 0

def query (C : FrameCoeffs T m) : NextFrame T m :=
  post T (swap T.ι (Fin d) * pre T C)

theorem post_mul (D : Pair T m) (Q : Sq ((T.ι × Fin d) × Fin d)) :
    post T (Q*D) = Q * post T D := by
  ext x ⟨⟨r,k⟩,a,l⟩
  by_cases h : k = l <;> simp [post,Matrix.mul_apply,h]

theorem swap_pair (D : Pair T m) (x : T.ι) (i j : Fin d) (r : Fin m) (a : T.ι) :
    (swap T.ι (Fin d) * D) ((x,i),j) (r,a) = D ((x,j),i) (r,a) := by
  rw [Matrix.mul_apply]
  rw [sum_eq_single_of_mem ((x,j),i) (mem_univ _)]
  · change (if ((x,j),i) = ((x,j),i) then (1:ℂ) else 0) * _ = _
    rw [ite_eq_left rfl,one_mul]
  · intro l _ hl
    change (if ((x,j),i) = l then (1:ℂ) else 0) * _ = _
    rw [ite_eq_right (Ne.symm hl),zero_mul]

theorem post_apply (D : Pair T m) (U : Op d) (r : Fin m) (k i : Fin d) :
    eval T.next (post T D) U (r,k) i =
      ∑ a, ∑ x, ∑ j, T.R U a x * U k j * D ((x,j),i) (r,a) := by
  change (∑ a : T.ι × Fin d, ∑ x : T.ι × Fin d,
    extend T.R U a x * post T D (x,i) ((r,k),a)) = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem k (mem_univ k)]
  · rw [Fintype.sum_prod_type]
    simp [post,extend, Matrix.kroneckerMap_apply]
  · intro l _ hl
    simp [post,Ne.symm hl]

theorem forward_apply (U : Op d) (W : Frame d m) (r : Fin m) (k i : Fin d) :
    (forward m U * W) (r,k) i = ∑ j, U k j * W (r,j) i := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [forward, Matrix.kroneckerMap_apply, Matrix.one_apply,ite_mul,Finset.sum_ite_irrel]

theorem eval_post (D : Pair T m) (U : Op d) :
    eval T.next (post T D) U =
      forward m U * eval T (unpre T (swap T.ι (Fin d) * D)) U := by
  ext ⟨r,k⟩ i
  rw [post_apply,forward_apply]
  simp only [eval_apply,unpre,of_apply,swap_pair,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun j _ => ?_
  ring

theorem eval_query (C : FrameCoeffs T m) (U : Op d) :
    eval T.next (query T C) U = forward m U * eval T C U := by
  rw [query,eval_post,← Matrix.mul_assoc,swap_swap,Matrix.one_mul,unpre_pre]

theorem bracket_post (D E : Pair T m) :
    bracket T.next (post T D) (post T E) =
      bracket T (unpre T (swap T.ι (Fin d) * D)) (unpre T (swap T.ι (Fin d) * E)) := by
  apply avg_congr
  intro U hu
  have hv := forward_iso m hu
  unfold Iso at hv
  rw [eval_post,eval_post,conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (forward m U),
    hv,Matrix.mul_one]

theorem read_query (reg : T.Regular) (C : FrameCoeffs T m)
    (Q : Sq ((T.ι × Fin d) × Fin d)) :
    read T.next (query T C) Q =
      joint T (pre T C) (swap T.ι (Fin d)*Q*swap T.ι (Fin d)) := by
  erw [read_apply _ reg.next,query,← post_mul,bracket_post,joint_apply T reg,
    ← Matrix.mul_assoc (swap T.ι (Fin d)) (swap T.ι (Fin d)),swap_swap,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

end Transpose.Paths.Eval
