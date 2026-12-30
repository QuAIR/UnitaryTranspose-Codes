module

public import Transpose.Paths.Eval.Expand

@[expose] public section

/-! Real-linear functionals on observables. Their positivity is needed
only on the commutant of the row-pair matrices. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval
open Matrix Finset
variable {d : ℕ} {I A O B : Type} [Fintype I] [Fintype A] [Fintype O] [Fintype B]
  [DecidableEq B]

def tally (Z : I → I → Sq A) (C : Matrix A (O × I) ℂ) : Sq A →ₗ[ℝ] ℝ where
  toFun P := (∑ o, ∑ a, ∑ b, (Cᴴ * Z a b * (P * C)) (o,a) (o,b)).re
  map_add' := by
    intro P Q
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.add_apply,Finset.sum_add_distrib,
      Complex.add_re]
  map_smul' := by
    intro r P
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,← Finset.smul_sum]
    simp [Complex.real_smul]

theorem tally_square (Z : I → I → Sq A) (C : Matrix A (O × I) ℂ) (M : Sq A)
    (hm : ∀ a b, Z a b * Mᴴ = Mᴴ * Z a b) :
    tally Z C (Mᴴ*M) = (∑ o, ∑ a, ∑ b,
      ((M*C)ᴴ * Z a b * (M*C)) (o,a) (o,b)).re := by
  change (∑ o, ∑ a, ∑ b, (Cᴴ * Z a b * (Mᴴ*M*C)) (o,a) (o,b)).re = _
  apply congrArg Complex.re
  refine sum_congr rfl fun o _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [conjTranspose_mul, Matrix.mul_assoc Mᴴ M, ← Matrix.mul_assoc _ Mᴴ,
    Matrix.mul_assoc Cᴴ (Z a b), hm, ← Matrix.mul_assoc Cᴴ]

variable (T : Theory d)

def read (C : Coeff T O B) : Sq (T.ι × B) →ₗ[ℝ] ℝ :=
  tally (fun a b => up B (Gram T a b)) C

def Compatible (B : Type) [Fintype B] [DecidableEq B] (M : Sq (T.ι × B)) : Prop :=
  ∀ X, T.Sym X → up B X * M = M * up B X

def Compatible₂ (M : Sq ((T.ι × Fin d) × Fin d)) : Prop :=
  ∀ X, T.Sym X → up (Fin d) (up (Fin d) X) * M = M * up (Fin d) (up (Fin d) X)

theorem Compatible.adj {T : Theory d} {M : Sq (T.ι × B)} (hm : Compatible T B M) :
    Compatible T B Mᴴ := by
  intro X hx
  simpa only [conjTranspose_mul,up_adj,conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose (hm Xᴴ hx.star).symm

theorem Compatible₂.adj {T : Theory d} {M : Sq ((T.ι × Fin d) × Fin d)}
    (hm : Compatible₂ T M) : Compatible₂ T Mᴴ := by
  intro X hx
  simpa only [conjTranspose_mul,up_adj,conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose (hm Xᴴ hx.star).symm

variable (reg : T.Regular)
include reg

theorem read_apply (C : Coeff T O B) (P : Sq (T.ι × B)) :
    read T C P = (bracket T C (P*C)).re := by
  rw [bracket_matrix T reg]
  rfl

theorem read_one (C : Coeff T O B) : read T C 1 = power T C := by
  rw [read_apply T reg,Matrix.one_mul,power]

theorem read_square (C : Coeff T O B) {M : Sq (T.ι × B)} (hm : Compatible T B M) :
    read T C (Mᴴ*M) = power T (M*C) := by
  rw [power,bracket_matrix T reg]
  exact tally_square _ _ _ fun a b => hm.adj _ (gram_sym reg a b)

theorem read_nonneg (C : Coeff T O B) {M : Sq (T.ι × B)} (hm : Compatible T B M) :
    0 ≤ read T C (Mᴴ*M) := by
  rw [read_square T reg C hm]
  exact power_nonneg _ _

theorem read_proj (C : Coeff T O B) {M : Sq (T.ι × B)} (hm : Compatible T B M)
    (hp : Proj M) : read T C M = power T (M*C) := by
  simpa only [hp.adj,hp.idempotent] using read_square T reg C hm

end Transpose.Paths.Eval
