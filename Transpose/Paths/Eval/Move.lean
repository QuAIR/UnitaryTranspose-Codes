module

public import Transpose.Paths.Eval.Interface

@[expose] public section

/-! Matching the evaluated functions suffices on the compatible
observables, including those needed at both boundaries. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval
open Matrix Finset
variable {d : ℕ} {T : Theory d} {O B : Type} [Fintype O] [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
theorem bracket_smul (T : Theory d) (c : ℝ) (C D : Coeff T O B) :
    bracket T (c • C) D = (c:ℂ) * bracket T C D := by
  unfold bracket
  rw [← avg_left]
  apply avg_congr
  intro U _
  rw [eval_smul,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.trace_smul,
    Complex.real_smul]

theorem bracket_move (reg : T.Regular) {M : Sq (T.ι × B)} (hm : Compatible T B M)
    (C D : Coeff T O B) : bracket T C (M*D) = bracket T (Mᴴ*C) D := by
  rw [bracket_matrix T reg,bracket_matrix T reg]
  refine sum_congr rfl fun o _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    Matrix.mul_assoc Cᴴ,hm _ (gram_sym reg a b),← Matrix.mul_assoc Cᴴ]

theorem read_congr (reg : T.Regular) {C D : Coeff T O B}
    (he : ∀ U, Iso U → eval T C U = eval T D U)
    {M : Sq (T.ι × B)} (hm : Compatible T B M) : read T C M = read T D M := by
  rw [read_apply T reg,read_apply T reg]
  apply congrArg Complex.re
  calc
    _ = bracket T D (M*C) := bracket_congr T he (fun _ _ => rfl)
    _ = _ := by
      rw [bracket_move reg hm,bracket_move reg hm]
      exact bracket_congr T (fun _ _ => rfl) he

theorem supported_of_eval {m : ℕ} (reg : T.Regular) (C : FrameCoeffs T m) {c : ℝ}
    (he : ∀ U, Iso U → eval T (T.A*C) U = c • eval T C U) :
    Supported T (read T C) c := by
  intro P
  have ha : Compatible T (Fin d) T.A := fun _ hx => T.natural hx
  have h : bracket T (T.A*C) (P*C) = bracket T (c • C) (P*C) :=
    bracket_congr T (fun U hu => by rw [he U hu,eval_smul]) (fun _ _ => rfl)
  rw [read_apply T reg,read_apply T reg,Matrix.mul_assoc,bracket_move reg ha,T.sp.herm,h,
    bracket_smul]
  simp

end Transpose.Paths.Eval
