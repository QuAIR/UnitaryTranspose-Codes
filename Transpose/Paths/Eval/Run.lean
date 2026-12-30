module

public import Transpose.Paths.Eval.Call
public import Transpose.Paths.Eval.Mix
public import Transpose.Paths.Eval.Move

@[expose] public section

/-! A protocol induces a trajectory of compatible readouts. The
analytical conjugate input is part of evaluation, never a query. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval
open Matrix Finset Compiler
variable {d q m n : ℕ} {T : Theory d}

theorem good_of_iso (reg : T.Regular) {C : FrameCoeffs T m}
    (h : ∀ U, Iso U → Iso (eval T C U)) : Good T (read T C) := by
  refine ⟨?_,fun _ hm => read_nonneg T reg C hm⟩
  rw [read_one T reg,power_iso T C h,Fintype.card_fin]

def startCoeffs (A : Frame d m) :
    Matrix (Fin d × Fin d) (Register d m × Fin d) ℂ :=
  Matrix.of fun x r => if x.1 = x.2 then A r.1 r.2 else 0

theorem start_eval (A : Frame d m) (U : Op d) :
    eval (Theory.start d) (startCoeffs A) U = A * bar U := by
  ext o i
  change (∑ a, ∑ x, bar U a x * startCoeffs A (x,i) (o,a)) = _
  simp [startCoeffs, Matrix.mul_apply,mul_comm]

theorem start_eigen (A : Frame d m) :
    originA d * startCoeffs A = (1-(d:ℝ)) • startCoeffs A := by
  have he : ent d * startCoeffs A = (d:ℝ) • startCoeffs A := by
    ext ⟨x,i⟩ ⟨r,a⟩
    by_cases h : x = i <;> simp [Matrix.mul_apply,Fintype.sum_prod_type,ent_apply,
      startCoeffs,h,ite_mul,mul_ite,Complex.real_smul]
  rw [originA,Matrix.sub_mul,Matrix.one_mul,he,sub_smul,one_smul]

theorem initial (A : Frame d m) (ha : Iso A) :
    Reach d 0 (Theory.start d) (read (Theory.start d) (startCoeffs A)) := by
  have reg := Theory.regular_start d
  apply Reach.initial
  · apply good_of_iso reg
    intro U hu
    erw [start_eval]
    exact ha.comp (bar_iso hu)
  · apply supported_of_eval reg
    intro U _
    erw [start_eigen,eval_smul]

theorem transfer (reg : T.Regular) (C : FrameCoeffs T m)
    {A : Matrix (Register d n) (Register d m) ℂ} (ha : Iso A) :
    Transfer T (read T C) (read T.next (mix T.next A (query T C))) := by
  refine ⟨joint T (pre T C),fun _ hm => joint_nonneg T reg _ hm,
    joint_up T reg C,fun Q => ?_⟩
  exact (read_mix T.next reg.next ha (query T C) Q).trans (read_query T reg C Q)

theorem realized {W : Op d → Frame d m} (h : Realizes d q m W) :
    ∃ (T : Theory d) (C : FrameCoeffs T m), T.Regular ∧ Reach d q T (read T C) ∧
      ∀ U, Iso U → eval T C U = W U * bar U := by
  induction h with
  | initial A ha =>
    exact ⟨Theory.start d,startCoeffs A,Theory.regular_start d,initial A ha,fun U _ => start_eval A U⟩
  | @next q m n W prev A ha ih =>
    obtain ⟨T,C,reg,hρ,hc⟩ := ih
    let D : FrameCoeffs T.next n := mix T.next A (query T C)
    have hd (U : Op d) (hu : Iso U) :
        eval T.next D U = A * (forward m U * W U) * bar U := by
      unfold D
      erw [eval_mix,eval_query,hc U hu]
      simp only [Matrix.mul_assoc]
    refine ⟨T.next,D,reg.next,hρ.next (transfer reg C ha) (good_of_iso reg.next ?_),hd⟩
    intro U hu
    rw [hd U hu]
    exact (ha.comp ((forward_iso m hu).comp (prev.iso hu))).comp (bar_iso hu)

end Transpose.Paths.Eval
