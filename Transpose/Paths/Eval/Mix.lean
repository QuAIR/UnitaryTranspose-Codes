module

public import Transpose.Paths.Eval.Functional

@[expose] public section

/-! Known output isometries preserve the full readout. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval
open Matrix Finset
variable {d : ℕ} {O J B : Type} [Fintype O] [Fintype J] [Fintype B] [DecidableEq B]
variable (T : Theory d)

def mix (A : Matrix J O ℂ) (C : Coeff T O B) : Coeff T J B :=
  Matrix.of fun x r => ∑ o, A r.1 o * C x (o,r.2)

omit [Fintype J] [DecidableEq B] in
theorem mix_mul (A : Matrix J O ℂ) (C : Coeff T O B) (P : Sq (T.ι × B)) :
    mix T A (P*C) = P * mix T A C := by
  ext x ⟨j,a⟩
  simp only [Matrix.mul_apply,mix,of_apply,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun o _ => mul_left_comm _ _ _

omit [Fintype J] [Fintype B] [DecidableEq B] in
theorem eval_mix (A : Matrix J O ℂ) (C : Coeff T O B) (U : Op d) :
    eval T (mix T A C) U = A * eval T C U := by
  ext j i
  simp only [Matrix.mul_apply,eval_apply,mix,of_apply,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun o _ => mul_left_comm _ _ _

omit [DecidableEq B] in
theorem bracket_mix [DecidableEq O] {A : Matrix J O ℂ} (ha : Iso A) (C D : Coeff T O B) :
    bracket T (mix T A C) (mix T A D) = bracket T C D := by
  apply avg_congr
  intro U _
  unfold Iso at ha
  rw [eval_mix,eval_mix,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ _ A,
    ha,Matrix.mul_one]

theorem read_mix (reg : T.Regular) [DecidableEq O] {A : Matrix J O ℂ} (ha : Iso A)
    (C : Coeff T O B) (P : Sq (T.ι × B)) : read T (mix T A C) P = read T C P := by
  rw [read_apply T reg,read_apply T reg,← mix_mul,bracket_mix T ha]

end Transpose.Paths.Eval
