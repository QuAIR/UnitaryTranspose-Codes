module

public import Transpose.Paths.Eval.Value

@[expose] public section

/-! Expansion of the possibly degenerate inner product in terms of
the averaged row-pair matrices. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval
open Matrix Finset
variable {d : ℕ} {O B : Type} [Fintype O] [Fintype B]

theorem avg_double (f : O → B → Op d → ℂ) (h : ∀ o i, Continuous (f o i)) :
    avg (fun U => ∑ o, ∑ i, f o i U) = ∑ o, ∑ i, avg (f o i) := by
  rw [avg_sum univ (fun o U => ∑ i, f o i U)
    (fun o _ => continuous_finsetSum _ fun i _ => h o i)]
  exact sum_congr rfl fun o _ => avg_sum _ _ (fun i _ => h o i)

variable (T : Theory d) (reg : T.Regular)
include reg

theorem row_product (f g : T.ι → ℂ) (a b : T.ι) :
    avg (fun U => star (row T f a U) * row T g b U) =
    ∑ x, ∑ y, star (f x) * (Gram T a b x y * g y) := by
  let H := fun x y U => star (f x) * ((star (T.R U a x) * T.R U b y) * g y)
  have hs : (fun U => star (row T f a U) * row T g b U) = fun U => ∑ x, ∑ y, H x y U := by
    funext U
    rw [row,row,star_sum,Finset.sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    simp only [H,star_mul,mul_assoc]
  have hr : Continuous T.R := reg
  rw [hs,avg_double H (fun x y => continuous_const.mul
    (((hr.matrix_elem a x).star.mul (hr.matrix_elem b y)).mul continuous_const))]
  simp only [H,avg_left,avg_mul,Gram,of_apply]

omit [Fintype O] [Fintype B] in
theorem value_product (C D : Coeff T O B) (o : O) (i : B) :
    avg (fun U => star (eval T C U o i) * eval T D U o i) =
      ∑ a, ∑ b, ∑ x, ∑ y, star (C (x,i) (o,a)) * (Gram T a b x y * D (y,i) (o,b)) := by
  let f := fun a x => C (x,i) (o,a)
  let g := fun b y => D (y,i) (o,b)
  let H := fun a b U => star (row T (f a) a U) * row T (g b) b U
  have hs : (fun U => star (eval T C U o i) * eval T D U o i) =
      fun U => ∑ a, ∑ b, H a b U := by
    funext U
    rw [eval,eval,of_apply,of_apply,star_sum,Finset.sum_mul]
    exact sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  rw [hs,avg_double H (fun a b =>
    (row_cont T reg (f a) a).star.mul (row_cont T reg (g b) b))]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => row_product T reg (f a) (g b) a b

variable [DecidableEq B]

omit reg in
omit [Fintype O] in
theorem up_product (C D : Coeff T O B) (o : O) (a b : T.ι) (M : Sq T.ι) :
    (Cᴴ * up B M * D) (o,a) (o,b) =
    ∑ i, ∑ x, ∑ y, star (C (x,i) (o,a)) * (M x y * D (y,i) (o,b)) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by
    rw [conjTranspose_apply, Matrix.mul_apply,Fintype.sum_prod_type]
    simp [ite_mul,Finset.mul_sum]

theorem bracket_matrix (C D : Coeff T O B) :
    bracket T C D = ∑ o, ∑ a, ∑ b, (Cᴴ * up B (Gram T a b) * D) (o,a) (o,b) := by
  have he : bracket T C D =
      avg (fun U => ∑ o, ∑ i, star (eval T C U o i) * eval T D U o i) :=
    avg_congr fun U _ => trace_eval T C D U
  rw [he,avg_double (fun o i U => star (eval T C U o i) * eval T D U o i)
    (fun o i => ((eval_cont T reg C).matrix_elem o i).star.mul
      ((eval_cont T reg D).matrix_elem o i))]
  simp_rw [value_product T reg,up_product]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end Transpose.Paths.Eval
