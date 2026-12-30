module

public import Transpose.Paths.Polar
public import Transpose.Paths.UnitCircle

@[expose] public section

/-! The generator seen by rank-one phases determines which matrices
commute with the spectral projections. All sums are finite. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset
open scoped Kronecker
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def turn (P : Sq κ) (z : ℂ) : Sq κ := 1 - P + z • P

omit [Fintype κ] in
@[simp] theorem turn_one (P : Sq κ) : turn P 1 = 1 := by simp [turn]

theorem turn_iso {P : Sq κ} {z : ℂ} (p : Proj P) (hz : UnitPhase z) :
    Iso (turn P z) := by
  unfold Iso turn
  rw [conjTranspose_add,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,p.adj,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,p.idempotent,sub_self,sub_zero,Matrix.mul_smul,
    Matrix.sub_mul,Matrix.one_mul,p.idempotent,sub_self,smul_zero, add_zero,
    Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_one,p.idempotent,sub_self,smul_zero,zero_add,
    Matrix.smul_mul,Matrix.mul_smul,p.idempotent,smul_smul,show star z*z=1 from hz,
    one_smul,sub_add_cancel]

def block (M : Sq (ι × κ)) (a b : ι) : Sq κ := Matrix.of fun i j => M (a,i) (b,j)
def gen (M : Sq (ι × κ)) (P : Sq κ) : Sq ι :=
  Matrix.of fun a b => pair (block M a b) P

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem gen_apply (M : Sq (ι × κ)) (P : Sq κ) (a b : ι) :
    gen M P a b = ∑ i, ∑ j, P i j * M (a,j) (b,i) := rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem gen_sub (M N : Sq (ι × κ)) (P : Sq κ) :
    gen (M-N) P = gen M P - gen N P := by
  ext i j
  simp only [gen_apply,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]

omit [DecidableEq ι] in
theorem gen_left (X : Sq ι) (M : Sq (ι × κ)) (P : Sq κ) :
    gen (up κ X * M) P = X * gen M P := by
  ext a b
  rw [gen_apply, Matrix.mul_apply]
  simp only [up_left,gen_apply,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

omit [DecidableEq ι] in
theorem gen_right (M : Sq (ι × κ)) (X : Sq ι) (P : Sq κ) :
    gen (M * up κ X) P = gen M P * X := by
  ext a b
  rw [gen_apply, Matrix.mul_apply]
  simp only [up_right,gen_apply,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem gen_separates {M : Sq (ι × κ)} (h : ∀ P, Line P → gen M P = 0) : M = 0 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have hh : block M a b = 0 := pair_separates _ fun P hp =>
    congrArg (fun X : Sq ι => X a b) (h P hp)
  exact congrArg (fun T : Sq κ => T i j) hh

/-- Multiplication by z removes the possible negative exponent from the
analytical conjugate input. Repeated exponents are allowed. -/
structure Modes (R : Sq κ → Sq ι) (A : Sq (ι × κ)) (P : Sq κ) (n : ℕ) where
  idx : Type
  [fin : Fintype idx]
  k : idx → ℕ
  amp : idx → Sq ι
  bound : ∀ i, k i ≤ n
  total : ∑ i, amp i = 1
  eig : ∀ i, amp i * gen A P = (k i:ℂ) • amp i
  eval : ∀ z : ℂ, UnitPhase z → z • R (turn P z) = ∑ i, z^(k i) • amp i

attribute [instance] Modes.fin

namespace Modes
variable {R : Sq κ → Sq ι} {A : Sq (ι × κ)} {P : Sq κ} {n : ℕ} (m : Modes R A P n)
include m

theorem first : gen A P = ∑ i, (m.k i:ℂ) • m.amp i := by
  simp_rw [← m.eig]
  rw [← Matrix.sum_mul,m.total,Matrix.one_mul]

theorem natural {X : Sq ι} (hx : ∀ z : ℂ, UnitPhase z →
    X * R (turn P z) = R (turn P z) * X) : X * gen A P = gen A P * X := by
  ext a b
  rw [m.first,Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Matrix.sum_apply]
  simp only [Matrix.mul_smul,Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  apply wave_first m.k (fun i => (X * m.amp i) a b) (fun i => (m.amp i * X) a b)
  intro z hz
  have he : X * (z • R (turn P z)) = (z • R (turn P z)) * X := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hx z hz]
  rw [m.eval z hz, Matrix.mul_sum, Matrix.sum_mul] at he
  have hh := congrArg (fun T : Sq ι => T a b) he
  simpa only [Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply,smul_eq_mul] using hh

theorem eigen_phase {X : Sq ι} {c : ℕ} (h : gen A P * X = (c:ℂ) • X)
    {z : ℂ} (hz : UnitPhase z) : (z • R (turn P z))*X = z^c • X := by
  rw [m.eval z hz, Matrix.sum_mul]
  have he : ∀ i, z^(m.k i) • m.amp i * X = z^c • (m.amp i * X) := by
    intro i
    rw [Matrix.smul_mul]
    by_cases hi : m.k i = c
    · rw [hi]
    have hh := Matrix.mul_assoc (m.amp i) (gen A P) X
    rw [m.eig, h, Matrix.smul_mul, Matrix.mul_smul] at hh
    have hs : m.amp i * X = 0 := by
      have hu : ((m.k i : ℂ)-c) • (m.amp i*X) = 0 := by rw [sub_smul, hh, sub_self]
      exact (smul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hi))
    simp [hs]
  simp_rw [he]
  rw [← Finset.smul_sum, ← Matrix.sum_mul,m.total,Matrix.one_mul]

end Modes
end Transpose.Paths
