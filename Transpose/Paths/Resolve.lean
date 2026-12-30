module

public import Transpose.Paths.Partial

@[expose] public section

/-! Finite spectral sums. Identities of rational functions are used
outside finite exceptional sets of real numbers. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset Filter Topology
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B S : Sq ι}

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem up_smul (a : ℝ) (X : Sq ι) : up κ (a • X) = a • up κ X := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases h : k = l <;> simp [h]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem up_sub (X Y : Sq ι) : up κ (X-Y) = up κ X - up κ Y := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases h : k = l <;> simp [h]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem up_sum {α : Type} (s : Finset α) (F : α → Sq ι) :
    up κ (∑ a ∈ s, F a) = ∑ a ∈ s, up κ (F a) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases h : k = l <;> simp [Matrix.sum_apply,h]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem last_add (X Y : Sq (ι × κ)) : last (X+Y) = last X + last Y := by
  ext
  simp [Finset.sum_add_distrib]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem last_sub (X Y : Sq (ι × κ)) : last (X-Y) = last X - last Y := by
  ext
  simp [Finset.sum_sub_distrib]

namespace Split
variable (s : Split A)

def res (z : ℝ) : Sq ι := ∑ a ∈ s.support, (z-a)⁻¹ • s.p a

theorem inverse {z : ℝ} (h : z ∉ s.support) : (z • (1 : Sq ι)-A)*s.res z = 1 := by
  calc
    _ = ∑ a ∈ s.support, s.p a := by
      rw [res, Matrix.mul_sum]
      apply sum_congr rfl
      intro a ha
      have hn : z ≠ a := by rintro rfl; contradiction
      rw [Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, s.act,
        ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr hn)]
    _ = _ := s.total

theorem commute_res (z : ℝ) (hc : B*A = A*B) : B*s.res z = s.res z*B := by
  rw [res, Matrix.mul_sum, Matrix.sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Matrix.mul_smul, s.commutes a hc, Matrix.smul_mul]

theorem act_res (z a : ℝ) : s.res z * s.p a = (z-a)⁻¹ • s.p a := by
  rw [res, Matrix.sum_mul, sum_eq_single a]
  · rw [Matrix.smul_mul, (s.proj a).idempotent]
  · intro b _ hn
    rw [Matrix.smul_mul, s.orth hn, smul_zero]
  · intro hn
    simp [s.absent hn]

theorem res_act (z a : ℝ) : s.p a * s.res z = (z-a)⁻¹ • s.p a := by
  rw [s.commute_res _ (by rw [adj_val s.herm (s.proj a) (s.act a), s.act]), s.act_res]

def liftBy (κ : Type) [Fintype κ] [DecidableEq κ] : Split (up κ A) where
  p := fun a => up κ (s.p a)
  support := s.support
  herm := by rw [up_adj,s.herm]
  proj := fun a => ⟨by rw [up_adj, (s.proj a).adj],
    by rw [← up_mul, (s.proj a).idempotent]⟩
  act := fun a => by rw [← up_mul,s.act, up_smul]
  total := by rw [← up_sum,s.total,up_one]

@[simp] theorem liftBy_p (a : ℝ) : (s.liftBy κ).p a = up κ (s.p a) := rfl
@[simp] theorem liftBy_support : (s.liftBy κ).support = s.support := rfl
@[simp] theorem liftBy_res (z : ℝ) : (s.liftBy κ).res z = up κ (s.res z) := by
  simp only [res, liftBy_support, liftBy_p, up_sum, up_smul]

end Split
namespace Exchange
variable (e : Exchange A B S) (s : Split A) (t : Split B)
include e

theorem res_swap {z : ℝ} (ha : z ∉ s.support) (hb : z ∉ t.support) :
    t.res z * S = (S + t.res z) * s.res z := by
  have h1 : t.res z * (z • (1 : Sq ι)-B) = 1 := by
    rw [← t.commute_res _ (by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]), t.inverse hb]
  have h2 : S * (z • (1 : Sq ι)-A) = (z • (1 : Sq ι)-B)*S+1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, e.rule]
    abel
  calc
    _ = t.res z * S * ((z • (1 : Sq ι)-A)*s.res z) := by rw [s.inverse ha, Matrix.mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (t.res z) S, h2, Matrix.mul_add,
        ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_one]

theorem compressed {z : ℝ} (ha : z ∉ s.support) (hb : z ∉ t.support) (a : ℝ) :
    s.p a * t.res z =
      s.p a * (S * s.res z * S) * s.p a +
      ((z-a)⁻¹)^2 • (s.p a * S * s.p a + s.p a * t.res z) := by
  have hc : s.p a * t.res z = t.res z * s.p a :=
    t.commute_res _ (s.commutes _ e.comm.symm).symm
  have hp : s.p a * t.res z * s.p a = s.p a * t.res z := by
    rw [hc, Matrix.mul_assoc, (s.proj a).idempotent]
  have h1 : t.res z = S * s.res z * S + t.res z * s.res z * S := by
    rw [← Matrix.add_mul, ← Matrix.add_mul, ← e.res_swap s t ha hb,
      Matrix.mul_assoc, e.invol, Matrix.mul_one]
  have h2 : s.p a * (t.res z * s.res z * S) * s.p a =
      ((z-a)⁻¹)^2 • (s.p a * S * s.p a + s.p a * t.res z) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc (t.res z) (s.p a),
      s.res_act, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← hc,
      Matrix.mul_assoc (s.p a) (t.res z), e.res_swap s t ha hb, Matrix.mul_assoc,
      Matrix.mul_assoc (S+t.res z), s.act_res, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, smul_smul, sq]
  calc
    _ = s.p a * t.res z * s.p a := hp.symm
    _ = _ := by
      conv_lhs => arg 1; arg 2; rw [h1]
      rw [Matrix.mul_add, Matrix.add_mul, h2]

end Exchange
end Transpose.Paths
