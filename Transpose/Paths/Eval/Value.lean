module

public import Transpose.Paths.Eval.Gram

@[expose] public section

/-! A representative is a matrix of coefficients. Its rows are the
ambient column index and the open indices; its columns are the output
index and the ambient row index. No injectivity of evaluation is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval
open Matrix Finset
open scoped ComplexOrder
variable {d : ℕ} {O B : Type}

abbrev Coeff (T : Theory d) (O B : Type) := Matrix (T.ι × B) (O × T.ι) ℂ
abbrev FrameCoeffs (T : Theory d) (m : ℕ) := Coeff T (Register d m) (Fin d)
abbrev Pair (T : Theory d) (m : ℕ) :=
  Matrix ((T.ι × Fin d) × Fin d) (Fin m × T.ι) ℂ

variable (T : Theory d)

def row (f : T.ι → ℂ) (a : T.ι) (U : Op d) := ∑ x, T.R U a x * f x

def eval (C : Coeff T O B) (U : Op d) : Matrix O B ℂ :=
  Matrix.of fun o i => ∑ a, row T (fun x => C (x,i) (o,a)) a U

theorem eval_apply (C : Coeff T O B) (U : Op d) (o : O) (i : B) :
    eval T C U o i = ∑ a, ∑ x, T.R U a x * C (x,i) (o,a) := rfl

theorem row_cont (reg : T.Regular) (f : T.ι → ℂ) (a : T.ι) :
    Continuous (row T f a) := by
  apply continuous_finsetSum
  intro x _
  exact ((show Continuous T.R from reg).matrix_elem a x).mul continuous_const

theorem eval_cont (reg : T.Regular) (C : Coeff T O B) : Continuous (eval T C) := by
  apply continuous_matrix
  intro o i
  exact continuous_finsetSum _ fun a _ => row_cont T reg _ a

theorem eval_add (C D : Coeff T O B) (U : Op d) :
    eval T (C+D) U = eval T C U + eval T D U := by
  ext o i
  simp [eval_apply,mul_add,Finset.sum_add_distrib]

theorem eval_smul (c : ℝ) (C : Coeff T O B) (U : Op d) :
    eval T (c • C) U = c • eval T C U := by
  ext o i
  simp only [eval_apply,Matrix.smul_apply,mul_smul_comm,Finset.smul_sum]

theorem eval_zero (U : Op d) : eval T (0 : Coeff T O B) U = 0 := by
  ext o i
  simp [eval_apply]

variable [Fintype O] [Fintype B]

def bracket (C D : Coeff T O B) := avg fun U => trace ((eval T C U)ᴴ * eval T D U)

def power (C : Coeff T O B) : ℝ := (bracket T C C).re

theorem trace_eval (C D : Coeff T O B) (U : Op d) :
    trace ((eval T C U)ᴴ * eval T D U) =
      ∑ o, ∑ i, star (eval T C U o i) * eval T D U o i := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply]
  exact sum_comm

theorem bracket_congr {C D C' D' : Coeff T O B}
    (hc : ∀ U, Iso U → eval T C U = eval T C' U)
    (hd : ∀ U, Iso U → eval T D U = eval T D' U) : bracket T C D = bracket T C' D' :=
  avg_congr fun U h => by rw [hc U h,hd U h]

theorem power_nonneg (C : Coeff T O B) : 0 ≤ power T C := by
  have hn : 0 ≤ bracket T C C := by
    apply avg_nonneg
    intro U _
    rw [trace_eval]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => star_mul_self_nonneg _
  exact (Complex.nonneg_iff.mp hn).1

theorem power_iso [DecidableEq B] (C : Coeff T O B) (h : ∀ U, Iso U → Iso (eval T C U)) :
    power T C = Fintype.card B := by
  have he : bracket T C C = avg (fun _ : Op d => trace (1 : Sq B)) :=
    avg_congr fun U hu => congrArg trace (h U hu)
  rw [power,he,avg_const]
  simp

end Transpose.Paths.Eval
