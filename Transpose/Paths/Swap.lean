module

public import Transpose.Model.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Algebra of the two possible orders of two successive additions.
The operators are on the entire ambient tensor power. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix

abbrev Sq (ι : Type) := Matrix ι ι ℂ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Proj (P : Sq ι) : Prop where
  adj : Pᴴ = P
  idempotent : P * P = P

structure Exchange (A B S : Sq ι) : Prop where
  hermA : Aᴴ = A
  hermB : Bᴴ = B
  adj : Sᴴ = S
  invol : S*S = 1
  comm : A*B = B*A
  rule : B*S = S*A+1

variable {A B S P Q : Sq ι} {a b : ℝ}

theorem Exchange.other (e : Exchange A B S) : S*B = A*S+1 := by
  have h := congrArg Matrix.conjTranspose e.rule
  simpa only [conjTranspose_mul, conjTranspose_add, conjTranspose_one,
    e.adj, e.hermA, e.hermB] using h

omit [DecidableEq ι] in
theorem adj_val {T : Sq ι} (ht : Tᴴ = T) (hp : Proj P) (hv : T * P = a • P) :
    P*T = a • P := by
  have h := congrArg Matrix.conjTranspose hv
  simpa only [conjTranspose_mul, ht, hp.adj, conjTranspose_smul, star_trivial] using h

structure Joint (A B P : Sq ι) (a b : ℝ) : Prop extends Proj P where
  first : A*P = a • P
  second : B*P = b • P

omit [DecidableEq ι] in
theorem sep {T : Sq ι} (ht : Tᴴ = T) (hp : Proj P)
    (ha : T * P = a • P) (hb : T * Q = b • Q) (hn : a ≠ b) : P*Q = 0 := by
  have h := Matrix.mul_assoc P T Q
  rw [adj_val ht hp ha, hb, Matrix.smul_mul, Matrix.mul_smul] at h
  exact (smul_eq_zero.mp (show (a-b) • (P*Q) = 0 by rw [sub_smul, h, sub_self])).resolve_left
    (sub_ne_zero.mpr hn)

/-- The swap restricted to one history has the inverse signed content gap. -/
theorem Exchange.diag_mul (e : Exchange A B S) (p : Joint A B P a b) :
    (b-a) • (P*S*P) = P := by
  have h := congrArg (fun T => P*T*P) e.rule
  change P*(B*S)*P = P*(S*A+1)*P at h
  rw [← Matrix.mul_assoc P B, adj_val e.hermB p.toProj p.second,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
    p.idempotent, ← Matrix.mul_assoc P S, Matrix.mul_assoc (P*S) A, p.first,
    Matrix.mul_smul] at h
  rw [sub_smul, h, add_sub_cancel_left]

theorem Exchange.distinct (e : Exchange A B S) (p : Joint A B P a b) (hp : P ≠ 0) :
    b ≠ a := by
  intro h
  apply hp
  simpa only [h, sub_self, zero_smul] using (e.diag_mul p).symm

theorem Exchange.diag (e : Exchange A B S) (p : Joint A B P a b) :
    P*S*P = (b-a)⁻¹ • P := by
  by_cases h : P = 0
  · simp [h]
  have hn := sub_ne_zero.mpr (e.distinct p h)
  exact (inv_smul_eq_iff₀ hn).mpr (e.diag_mul p).symm |>.symm

def across (S P : Sq ι) (a b : ℝ) := S*P - (b-a)⁻¹ • P

theorem Exchange.across_A (e : Exchange A B S) (p : Joint A B P a b) :
    A * across S P a b = b • across S P a b := by
  by_cases hz : P = 0
  · simp [across, hz]
  have hn := sub_ne_zero.mpr (e.distinct p hz)
  have hr : A*S = S*B-1 := by rw [e.other, add_sub_cancel_right]
  rw [across, Matrix.mul_sub, ← Matrix.mul_assoc, hr, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_assoc, p.second, Matrix.mul_smul, Matrix.mul_smul, p.first]
  have he : b * (b-a)⁻¹ = 1 + (b-a)⁻¹ * a := by field_simp; ring
  rw [smul_sub, smul_smul b, he, add_smul, one_smul, smul_smul]
  abel

theorem Exchange.across_B (e : Exchange A B S) (p : Joint A B P a b) :
    B * across S P a b = a • across S P a b := by
  by_cases hz : P = 0
  · simp [across, hz]
  have hn := sub_ne_zero.mpr (e.distinct p hz)
  rw [across, Matrix.mul_sub, ← Matrix.mul_assoc, e.rule, Matrix.add_mul,
    Matrix.one_mul, Matrix.mul_assoc, p.first, Matrix.mul_smul, Matrix.mul_smul, p.second]
  have he : (b-a)⁻¹ * b = 1 + a * (b-a)⁻¹ := by field_simp; ring
  rw [smul_sub, smul_smul, he, add_smul, one_smul, smul_smul]
  abel

theorem Exchange.across_norm (e : Exchange A B S) (p : Joint A B P a b) :
    (across S P a b)ᴴ * across S P a b = (1 - ((b-a)⁻¹)^2) • P := by
  unfold across
  rw [conjTranspose_sub, conjTranspose_mul, p.adj, e.adj, conjTranspose_smul, p.adj,
      star_trivial, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, p.idempotent,
      Matrix.mul_assoc P S (S*P), ← Matrix.mul_assoc S S, e.invol, Matrix.one_mul,
      p.idempotent, e.diag p, ← Matrix.mul_assoc P S P, e.diag p]
  module

end Transpose.Paths
