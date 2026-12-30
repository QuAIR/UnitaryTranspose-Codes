module

public import Transpose.Paths.Splitting

@[expose] public section

/-! Orthogonal history blocks for an arbitrary Hermitian exchange pair. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Finset Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B S : Sq ι}

namespace Exchange
variable (e : Exchange A B S) (s : Split A) (t : Split B)

include e in
theorem adjacent_support {a b : ℝ} (h : b ≠ a) :
    s.p b * S * s.p a = across S (s.p a * t.p b) a b := by
  have hab : s.p b * s.p a = 0 := s.orth h
  have hc : (s.p b * S * s.p a) * t.p b = s.p b * S * s.p a := by
    have hh : B * (s.p a * S * s.p b) = b • (s.p a * S * s.p b) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, s.commutes _ e.comm.symm,
        Matrix.mul_assoc (s.p a) B, e.rule, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
        s.orth h.symm, add_zero, ← Matrix.mul_assoc, Matrix.mul_assoc (s.p a * S) A,
        s.act, Matrix.mul_smul]
    have hg := congrArg Matrix.conjTranspose (t.select hh)
    simp only [conjTranspose_mul, (s.proj a).adj, (s.proj b).adj, (t.proj b).adj,
      e.adj, ← Matrix.mul_assoc] at hg
    exact hg
  have p := joint_of_split s t e.comm a b
  have h1 := s.select (e.across_A p)
  rw [across, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc (s.p b) (s.p a), hab,
    Matrix.zero_mul, smul_zero, sub_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc] at h1
  exact h1

include e in
theorem crossing {a b : ℝ} (h : b ≠ a) :
    s.p a * S * s.p b * S * s.p a = (1 - ((b-a)⁻¹)^2) • (s.p a * t.p b) := by
  have hh := e.across_norm (joint_of_split s t e.comm a b)
  rw [← e.adjacent_support s t h, conjTranspose_mul, conjTranspose_mul, e.adj,
    (s.proj a).adj, (s.proj b).adj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc (s.p a*S) (s.p b) (s.p b), (s.proj b).idempotent] at hh
  exact hh

include e in
theorem first_diagonal (a : ℝ) :
    s.p a * S * s.p a = ∑ b ∈ t.support, (b-a)⁻¹ • (s.p a * t.p b) := by
  have hl (b : ℝ) :
      s.p a * S * s.p a * t.p b = (b-a)⁻¹ • (s.p a * t.p b) := by
    have p := joint_of_split s t e.comm a b
    have he := e.across_A p
    have hz : s.p a * across S (s.p a * t.p b) a b = 0 := by
      by_cases h : a = b
      · have h0 : s.p a * t.p b = 0 := by
          by_contra hn
          exact e.distinct p hn h.symm
        simp [across, h0]
      exact sep e.hermA (s.proj a) (s.act a) he h
    rw [across, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc (s.p a) (s.p a),
      (s.proj a).idempotent, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sub_eq_zero] at hz
    exact hz
  simp_rw [← hl]
  rw [← Matrix.mul_sum, t.total, Matrix.mul_one]

include e in
theorem block_formula (a b : ℝ) :
    S * (s.p a * t.p b) =
      (b-a)⁻¹ • (s.p a * t.p b) + s.p b * S * s.p a - (if a = b then s.p a * S * s.p a else 0) := by
  by_cases h : a = b
  · subst b
    have hz : s.p a * t.p a = 0 := by
      by_contra hn
      exact e.distinct (joint_of_split s t e.comm a a) hn rfl
    simp [hz]
  rw [ite_eq_right h, sub_zero, e.adjacent_support s t (Ne.symm h), across]
  abel

end Exchange
end Transpose.Paths
