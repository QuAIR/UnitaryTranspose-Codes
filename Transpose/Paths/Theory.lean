module

public import Transpose.Paths.Initial
public import Transpose.Paths.Fusion

@[expose] public section

/-! The ambient actions start with the conjugate representation. This is
an analytical index of the input, with no oracle access. Each new tensor
factor is one ordinary forward copy of the unknown unitary. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset Compiler
open scoped Kronecker

structure Theory (d : ℕ) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  degree : ℕ
  R : Op d → Sq ι
  A : Sq (ι × Fin d)
  sp : Split A
  modes : ∀ {P : Op d}, Line P → Modes R A P degree
  unit : ∀ {U}, Iso U → Iso (R U)
  one : R 1 = 1
  mul : ∀ U V, R (U*V) = R U * R V
  adj : ∀ U, R Uᴴ = (R U)ᴴ
  covar : ∀ {U}, Iso U → A * (R U ⊗ₖ U) = (R U ⊗ₖ U) * A
attribute [instance] Theory.fin Theory.dec

namespace Theory
variable {d : ℕ} (T : Theory d)

def Sym (X : Sq T.ι) := ∀ U, Iso U → X * T.R U = T.R U * X

theorem natural {X : Sq T.ι} (hx : T.Sym X) :
    up (Fin d) X * T.A = T.A * up (Fin d) X := by
  apply sub_eq_zero.mp
  apply gen_separates
  intro P hp
  rw [gen_sub,gen_left,gen_right, sub_eq_zero]
  exact (T.modes hp).natural fun _ hz => hx _ (turn_iso hp.toProj hz)

theorem natural_p {X : Sq T.ι} (hx : T.Sym X) (a : ℝ) :
    up (Fin d) X * T.sp.p a = T.sp.p a * up (Fin d) X :=
  T.sp.commutes a (T.natural hx)

def start (d : ℕ) : Theory d where
  ι := Fin d
  degree := 1
  R := bar
  A := originA d
  sp := Classical.choice (split_exists (by simp [originA]))
  modes := originModes
  unit := bar_iso
  one := bar_one
  mul := bar_mul
  adj := bar_adj
  covar := origin_comm

def next : Theory d where
  ι := T.ι × Fin d
  degree := T.degree + 1
  R := extend T.R
  A := fuse T.A
  sp := Classical.choice (split_exists (fuse_adjoint T.sp.herm))
  modes := fun hp => (T.modes hp).next hp
  unit := by
    intro U hu
    unfold Iso extend
    rw [conjTranspose_kronecker, ← mul_kronecker_mul,show Uᴴ*U=1 from hu,
      show (T.R U)ᴴ*T.R U = 1 from T.unit hu,one_kronecker_one]
  one := by rw [extend,T.one,one_kronecker_one]
  mul := by intro U V; rw [extend,extend,extend,T.mul,mul_kronecker_mul]
  adj := by intro U; rw [extend,extend,conjTranspose_kronecker,T.adj]
  covar := fun {_} hu => fuse_comm _ _ (T.covar hu)

theorem exchange : Exchange (up (Fin d) T.A) T.next.A (swap T.ι (Fin d)) where
  hermA := by rw [up_adj,T.sp.herm]
  hermB := T.next.sp.herm
  adj := swap_adj
  invol := swap_swap
  comm := T.next.natural (X := T.A) (fun _ hu => T.covar hu)
  rule := fuse_swap T.A

theorem up_sym {X : Sq T.ι} (hx : T.Sym X) : T.next.Sym (up (Fin d) X) :=
  fun U hU => up_comm X _ U (hx U hU)

theorem p_sym (a : ℝ) : T.next.Sym (T.sp.p a) :=
  fun _ hU => (T.sp.commutes a (T.covar hU).symm).symm

theorem swap_sym : T.next.next.Sym (swap T.ι (Fin d)) :=
  fun U _ => swap_comm (T.R U) U

theorem Sym.mul {T : Theory d} {X Y : Sq T.ι} (hx : T.Sym X) (hy : T.Sym Y) :
    T.Sym (X*Y) := fun U h => (Commute.mul_left (hx U h) (hy U h)).eq

theorem Sym.smul {T : Theory d} {X : Sq T.ι} (hx : T.Sym X) (a : ℝ) :
    T.Sym (a • X) := by
  intro U h
  rw [Matrix.smul_mul,Matrix.mul_smul,hx U h]

theorem Sym.star {T : Theory d} {X : Sq T.ι} (hx : T.Sym X) : T.Sym Xᴴ := by
  intro U h
  have hu : Iso Uᴴ := by rw [Iso,conjTranspose_conjTranspose,iso_reverse h]
  simpa only [conjTranspose_mul,T.adj,conjTranspose_conjTranspose]
    using congrArg Matrix.conjTranspose (hx Uᴴ hu).symm

end Theory
end Transpose.Paths
