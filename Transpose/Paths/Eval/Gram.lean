module

public import Transpose.Paths.Eval.Haar

@[expose] public section

/-! The averaged row-pair matrices are intertwiners on the column index.
This is the precise invariance needed for a possibly degenerate form. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset Compiler
variable {d : ℕ}

def Theory.Regular (T : Theory d) := Continuous T.R

theorem Theory.regular_start (d : ℕ) : (Theory.start d).Regular := by
  change Continuous (@bar d)
  apply continuous_matrix
  intro i j
  exact (continuous_id.matrix_elem i j).star

theorem Theory.Regular.next {T : Theory d} (h : T.Regular) : T.next.Regular := by
  change Continuous (extend T.R)
  apply continuous_matrix
  rintro ⟨a,i⟩ ⟨b,j⟩
  exact ((show Continuous T.R from h).matrix_elem a b).mul (continuous_id.matrix_elem i j)

namespace Eval
variable {T : Theory d}

def Gram (T : Theory d) (a b : T.ι) : Sq T.ι := Matrix.of fun x y =>
  avg fun U => star (T.R U a x) * T.R U b y

theorem gram_sym (reg : T.Regular) (a b : T.ι) : T.Sym (Gram T a b) := by
  intro V hv
  ext x y
  have hr : Continuous T.R := reg
  have hl : (Gram T a b * T.R V) x y =
      avg (fun U => star (T.R U a x) * T.R (U*V) b y) := by
    rw [Matrix.mul_apply]
    simp only [T.mul, Matrix.mul_apply,Finset.mul_sum,← mul_assoc]
    rw [avg_sum univ (fun i U => star (T.R U a x) * T.R U b i * T.R V i y)
      (fun i _ => ((hr.matrix_elem a x).star.mul (hr.matrix_elem b i)).mul continuous_const)]
    simp only [avg_mul,Gram,of_apply]
  have hg : (T.R V * Gram T a b) x y =
      avg (fun U => star (T.R (U*Vᴴ) a x) * T.R U b y) := by
    rw [Matrix.mul_apply]
    simp only [T.mul, T.adj, Matrix.mul_apply,conjTranspose_apply,star_sum,star_mul,
      star_star,Finset.sum_mul,mul_assoc]
    rw [avg_sum univ (fun i U => T.R V x i * (star (T.R U a i) * T.R U b y))
      (fun i _ => continuous_const.mul ((hr.matrix_elem a i).star.mul (hr.matrix_elem b y)))]
    simp only [avg_left,Gram,of_apply]
  rw [hl,hg,← avg_right (fun U => star (T.R (U*Vᴴ) a x) * T.R U b y) hv]
  simp only [Matrix.mul_assoc,iso_reverse hv,Matrix.mul_one]

theorem gram_natural (reg : T.Regular) (a b : T.ι) :
    up (Fin d) (Gram T a b) * T.A = T.A * up (Fin d) (Gram T a b) :=
  T.natural (gram_sym reg a b)

end Eval
end Transpose.Paths
