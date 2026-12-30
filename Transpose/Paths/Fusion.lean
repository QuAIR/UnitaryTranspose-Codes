module

public import Transpose.Paths.Modes

@[expose] public section

/-! Appending a single tensor factor. The same known flip controls
the generator recursion and the two-path exchange. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset
open scoped Kronecker
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {R : Sq κ → Sq ι} {A : Sq (ι × κ)} {P : Sq κ} {n : ℕ}

def fuse (A : Sq (ι × κ)) : Sq ((ι × κ) × κ) :=
  swap ι κ * up κ A * swap ι κ + swap ι κ

def extend (R : Sq κ → Sq ι) (U : Sq κ) : Sq (ι × κ) := R U ⊗ₖ U

theorem fuse_adjoint (ha : Aᴴ = A) : (fuse A)ᴴ = fuse A := by
  rw [fuse,conjTranspose_add,conjTranspose_mul,conjTranspose_mul,swap_adj,up_adj,ha,
    Matrix.mul_assoc]

theorem fuse_swap (A : Sq (ι × κ)) :
    fuse A * swap ι κ = swap ι κ * up κ A + 1 := by
  rw [fuse,Matrix.add_mul, Matrix.mul_assoc, swap_swap, Matrix.mul_one]

theorem swap_comm (X : Sq ι) (U : Sq κ) :
    swap ι κ * ((X ⊗ₖ U) ⊗ₖ U) = ((X ⊗ₖ U) ⊗ₖ U) * swap ι κ := by
  ext ⟨⟨a,i⟩,j⟩ ⟨⟨b,k⟩,l⟩
  simp [flipIdx,Matrix.kroneckerMap_apply]
  ring

omit [DecidableEq ι] in
theorem up_comm (X Y : Sq ι) (U : Sq κ) (hh : X * Y = Y * X) :
    up κ X * (Y ⊗ₖ U) = (Y ⊗ₖ U) * up κ X := by
  rw [up,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one,hh]

theorem fuse_comm (X : Sq ι) (U : Sq κ) (h : A * (X ⊗ₖ U) = (X ⊗ₖ U) * A) :
    fuse A * ((X ⊗ₖ U) ⊗ₖ U) = ((X ⊗ₖ U) ⊗ₖ U) * fuse A :=
  (Commute.add_left ((Commute.mul_left ((Commute.mul_left (swap_comm X U)
    (up_comm A _ U h))) (swap_comm X U))) (swap_comm X U)).eq

theorem gen_fuse (A : Sq (ι × κ)) (P : Sq κ) :
    gen (fuse A) P = up κ (gen A P) + (1 : Sq ι) ⊗ₖ P := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [gen_apply,Matrix.add_apply,up_apply,gen_apply]
  simp only [fuse, Matrix.add_apply, swap_right, swap_left, flipIdx,up_apply,
    Matrix.kroneckerMap_apply, mul_add, Finset.sum_add_distrib]
  by_cases ha : a=b <;> by_cases hi : i=j <;>
    simp [swap,flipIdx,Matrix.one_apply,ha,hi,mul_ite]
  · rw [sum_eq_single j]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  · rw [sum_eq_single i]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · simp

theorem eigen_lift (M D : Sq ι) (P Q : Sq κ) (a b : ℂ)
    (hx : M*D = a • M) (hy : Q*P = b • Q) :
    (M ⊗ₖ Q) * (up κ D + (1 : Sq ι) ⊗ₖ P) = (a+b) • (M ⊗ₖ Q) := by
  rw [Matrix.mul_add, up, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.mul_one,hx,hy]
  ext ⟨x,i⟩ ⟨y,j⟩
  simp [Matrix.kroneckerMap_apply]
  ring

def Modes.next (m : Modes R A P n) (hp : Line P) :
    Modes (extend R) (fuse A) P (n+1) where
  idx := m.idx ⊕ m.idx
  k := Sum.elim m.k (fun i => m.k i + 1)
  amp := Sum.elim (fun i => m.amp i ⊗ₖ (1-P)) (fun i => m.amp i ⊗ₖ P)
  bound := by
    rintro (i|i)
    · exact (m.bound i).trans n.le_succ
    · exact Nat.succ_le_succ (m.bound i)
  total := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr, ← Finset.sum_add_distrib, ← Matrix.kronecker_add,
      sub_add_cancel]
    change ∑ i, up κ (m.amp i) = 1
    rw [← up_sum,m.total,up_one]
  eig := by
    rintro (i|i)
    · rw [gen_fuse]
      simpa using eigen_lift (m.amp i) (gen A P) P (1-P) (m.k i) 0 (m.eig i)
        (by rw [Matrix.sub_mul,Matrix.one_mul,hp.idempotent,sub_self,zero_smul])
    · rw [gen_fuse]
      simpa using eigen_lift (m.amp i) (gen A P) P P (m.k i) 1 (m.eig i)
        (by rw [hp.idempotent,one_smul])
  eval := by
    intro z hz
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr, ← Finset.sum_add_distrib]
    ext ⟨a,i⟩ ⟨b,j⟩
    have he := congrArg (fun M : Sq ι => M a b) (m.eval z hz)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at he
    rw [extend,Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,mul_comm]
    dsimp only
    rw [mul_comm _ z, ← mul_assoc, he, Finset.sum_mul, Matrix.sum_apply]
    apply sum_congr rfl
    intro k _
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      turn,smul_eq_mul, pow_succ,Matrix.sub_apply]
    ring

end Transpose.Paths
