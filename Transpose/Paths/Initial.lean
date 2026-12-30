module

public import Transpose.Paths.Modes

@[expose] public section

/-! Initial analytical conjugate input. The lifted generator is
I - |Ω⟩⟨Ω| with the unnormalized maximally entangled vector. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset Compiler
open scoped Kronecker
variable {d : ℕ}

def omegaVec (d : ℕ) : Fin d × Fin d → ℂ :=
  fun x => if x.1=x.2 then 1 else 0

def ent (d : ℕ) := vecMulVec (omegaVec d) (star (omegaVec d))
def originA (d : ℕ) := (1 : Sq (Fin d × Fin d)) - ent d

@[simp] theorem omega_star : star (omegaVec d) = omegaVec d := by
  funext x
  simp [omegaVec]

theorem ent_apply (i j k l : Fin d) :
    ent d (i,j) (k,l) = (if i=j then 1 else 0) * (if k=l then 1 else 0) := by
  simp only [ent,vecMulVec_apply,omega_star,omegaVec]

@[simp] theorem ent_adj : (ent d)ᴴ = ent d := outer_adj _

@[simp] theorem ent_sq : ent d * ent d = (d:ℝ) • ent d := by
  rw [ent, outer_square, ← Complex.coe_smul]
  congr 1
  simp [omegaVec,dotProduct,Fintype.sum_prod_type]

@[simp] theorem last_ent : last (ent d) = 1 := by
  ext i j
  simp [ent_apply,Matrix.one_apply]

theorem bar_mul (U V : Op d) : bar (U*V) = bar U * bar V := Matrix.map_mul (f := starRingEnd ℂ)
theorem bar_adj (U : Op d) : bar Uᴴ = (bar U)ᴴ := by ext; simp [bar]

@[simp] theorem bar_one : bar (1 : Op d) = 1 :=
  Matrix.map_one _ (star_zero _) (star_one _)

theorem bar_iso {U : Op d} (hU : Iso U) : Iso (bar U) := by
  unfold Iso at *
  rw [← bar_adj, ← bar_mul, hU,bar_one]

theorem iso_reverse {U : Op d} (hU : Iso U) : U*Uᴴ = 1 := by
  exact mul_eq_one_comm.mp hU

theorem orbit_left {U : Op d} (hU : Iso U) :
    (bar U ⊗ₖ U) *ᵥ omegaVec d = omegaVec d := by
  ext ⟨i,j⟩
  have ht : (U*Uᴴ) j i = (1 : Op d) j i := by rw [iso_reverse hU]
  rw [Matrix.mul_apply] at ht
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,omegaVec, bar, mul_ite,
    Matrix.one_apply,Matrix.kroneckerMap_apply,mul_comm,eq_comm] using ht

theorem orbit_right {U : Op d} (hU : Iso U) :
    omegaVec d ᵥ* (bar U ⊗ₖ U) = omegaVec d := by
  ext ⟨i,j⟩
  have ht : (Uᴴ*U) i j = (1 : Op d) i j := by rw [show Uᴴ*U=1 from hU]
  rw [Matrix.mul_apply] at ht
  simpa [Matrix.vecMul,dotProduct,Fintype.sum_prod_type,omegaVec,bar,ite_mul,
    Matrix.one_apply,Matrix.kroneckerMap_apply] using ht

theorem origin_comm {U : Op d} (hU : Iso U) :
    originA d * (bar U ⊗ₖ U) = (bar U ⊗ₖ U) * originA d := by
  rw [originA,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,ent,
    Matrix.vecMulVec_mul, Matrix.mul_vecMulVec,omega_star,orbit_right hU,orbit_left hU]

theorem origin_generator {P : Op d} (hp : Line P) :
    gen (originA d) P = 1 - Pᵀ := by
  ext i j
  rw [originA,gen_sub,Matrix.sub_apply,gen_apply,gen_apply]
  have h : ∑ k, P k k = 1 := hp.unit
  by_cases hij : i = j <;>
    simp [Matrix.one_apply,ent_apply,hij,mul_ite,h]

theorem origin_turn {P : Op d} (hp : Line P) {z : ℂ} (hz : UnitPhase z) :
    z • bar (turn P z) = Pᵀ + z • ((1 : Op d) - Pᵀ) := by
  ext i j
  have h : star (P i j) = P j i := by
    rw [← Matrix.conjTranspose_apply, hp.adj]
  have h1 : star ((1:Op d) i j) = (1:Op d) i j := by simp [Matrix.one_apply]
  simp only [turn,bar,Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.add_apply,Matrix.sub_apply,transpose_apply,star_add,star_sub,star_mul,h,h1]
  have hh : z * star z = 1 := (mul_comm _ _).trans hz
  linear_combination P j i * hh

def originModes {P : Op d} (hp : Line P) : Modes bar (originA d) P 1 where
  idx := Bool
  k := fun b => if b then 1 else 0
  amp := fun b => if b then 1-Pᵀ else Pᵀ
  bound := by intro i; cases i <;> decide
  total := by simp
  eig := by
    have h : Pᵀ*Pᵀ = Pᵀ := by rw [← Matrix.transpose_mul,hp.idempotent]
    intro i
    cases i <;> simp [origin_generator hp, Matrix.sub_mul, Matrix.mul_sub,h]
  eval := by
    intro z hz
    simp [origin_turn hp hz,add_comm]

end Transpose.Paths
