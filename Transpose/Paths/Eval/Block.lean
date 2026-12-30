module

public import Transpose.Paths.Eval.Positive

@[expose] public section

/-! A two-path exchange on the whole ambient space. Its identities
hold also when the two projections have high rank. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval
open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

structure Two (S P Q : Sq I) (a : ℝ) : Prop where
  sa : Sᴴ = S
  ss : S*S = 1
  p : Proj P
  q : Proj Q
  orth : P*Q = 0
  relation : S*P-Q*S = a • (P+Q)

namespace Two
variable {S P Q : Sq I} {a : ℝ} (t : Two S P Q a)
include t

theorem reverse : Q*P = 0 := by
  simpa only [conjTranspose_mul,t.q.adj,t.p.adj,conjTranspose_zero] using
    congrArg Matrix.conjTranspose t.orth

theorem sum_proj : Proj (P+Q) := by
  constructor
  · rw [conjTranspose_add,t.p.adj,t.q.adj]
  · rw [Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,t.p.idempotent,t.q.idempotent,
      t.orth,t.reverse,zero_add,add_zero]

theorem left : (P+Q)*P = P := by rw [Matrix.add_mul,t.p.idempotent,t.reverse,add_zero]
theorem right : P*(P+Q) = P := by rw [Matrix.mul_add,t.p.idempotent,t.orth,add_zero]

theorem relation' : P*S-S*Q = a • (P+Q) := by
  simpa only [conjTranspose_sub,conjTranspose_mul,t.sa,t.p.adj,t.q.adj,conjTranspose_smul,
    star_trivial,t.sum_proj.adj] using congrArg Matrix.conjTranspose t.relation

theorem comm : S*(P+Q) = (P+Q)*S := by
  rw [Matrix.mul_add,Matrix.add_mul, sub_eq_iff_eq_add.mp t.relation,
    sub_eq_iff_eq_add.mp t.relation']
  abel

theorem total : S*P*S + S*Q*S = P+Q := by
  rw [← Matrix.add_mul,← Matrix.mul_add,t.comm,Matrix.mul_assoc,t.ss,Matrix.mul_one]

theorem sign_adj : ((P+Q)*S)ᴴ = (P+Q)*S := by
  rw [conjTranspose_mul,t.sa,t.sum_proj.adj,t.comm]

theorem sign_sq : (P+Q)*S*((P+Q)*S) = P+Q := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc S,t.comm, Matrix.mul_assoc _ S S,t.ss,
    Matrix.mul_one,t.sum_proj.idempotent]

theorem sign_left : (P+Q)*S*(P+Q) = (P+Q)*S := by
  rw [Matrix.mul_assoc,t.comm,← Matrix.mul_assoc,t.sum_proj.idempotent]

theorem sign_right : (P+Q)*((P+Q)*S) = (P+Q)*S := by
  rw [← Matrix.mul_assoc,t.sum_proj.idempotent]

theorem mixed : (P+Q)*S*P = (P+Q)*S + a • (P+Q) - P*((P+Q)*S) := by
  rw [← t.comm,Matrix.mul_assoc,t.left,t.comm,← Matrix.mul_assoc P,t.right,
    Matrix.add_mul,sub_eq_iff_eq_add.mp t.relation]
  abel

theorem first : S*P*S = Q + a • ((P+Q)*S) := by
  rw [sub_eq_iff_eq_add.mp t.relation,Matrix.add_mul,Matrix.smul_mul,
    Matrix.mul_assoc Q,t.ss,Matrix.mul_one,add_comm]

theorem second : S*Q*S = P - a • ((P+Q)*S) := by
  have hf := t.total
  rw [t.first] at hf
  refine add_left_cancel (hf.trans ?_)
  abel

end Two
end Transpose.Paths.Eval
