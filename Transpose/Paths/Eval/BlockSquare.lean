module

public import Transpose.Paths.Eval.Block

@[expose] public section

/-! Cayley–Hamilton on the two-path space, with no choice of basis
inside either path and no division by the trace. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval
open Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

def penalty (S P Q : Sq I) (a x y u v : ℝ) :=
  ((x-u)-(y-v)) • P + (y-v) • (P+Q) + ((u-v)*a) • ((P+Q)*S)

namespace Two
variable {S P Q : Sq I} {a : ℝ} (t : Two S P Q a) (x y u v : ℝ)
include t

theorem penalty_eq :
    penalty S P Q a x y u v = (x • P+y • Q) - (u • (S*Q*S)+v • (S*P*S)) := by
  rw [t.first,t.second,penalty]
  module

theorem penalty_adj : (penalty S P Q a x y u v)ᴴ = penalty S P Q a x y u v := by
  simp only [penalty,conjTranspose_add,conjTranspose_smul,star_trivial,t.sign_adj,
    t.p.adj,t.q.adj]

theorem penalty_left : (P+Q)*penalty S P Q a x y u v = penalty S P Q a x y u v := by
  rw [penalty,Matrix.mul_add,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_smul,t.left,t.sign_right,t.sum_proj.idempotent]

theorem penalty_right : penalty S P Q a x y u v*(P+Q) = penalty S P Q a x y u v := by
  simpa only [conjTranspose_mul,t.penalty_adj,t.sum_proj.adj] using
    congrArg Matrix.conjTranspose (t.penalty_left x y u v)

theorem characteristic :
    (penalty S P Q a x y u v)ᴴ * penalty S P Q a x y u v =
    (x+y-(u+v)) • penalty S P Q a x y u v -
      ((x-u)*(y-v)-(x-y)*(u-v)*a^2) • (P+Q) := by
  rw [t.penalty_adj,penalty]
  generalize hr : P+Q = R
  generalize hl : R*S = L
  have hrr : R*R=R := hr ▸ t.sum_proj.idempotent
  have hrp : R*P=P := hr ▸ t.left
  have hpr : P*R=P := hr ▸ t.right
  have hll : L*L=R := by rw [← hl,← hr,t.sign_sq]
  have hrl : R*L=L := by rw [← hl,← hr,t.sign_right]
  have hlr : L*R=L := by rw [← hl,← hr,t.sign_left]
  have hlp : L*P=L+a • R-P*L := by rw [← hl,← hr,t.mixed]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,t.p.idempotent,
    hrr,hrp,hpr,hll,hrl,hlr,hlp]
  module

end Two
end Transpose.Paths.Eval
