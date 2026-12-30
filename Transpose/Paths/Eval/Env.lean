module

public import Transpose.Paths.Eval.Move
public import Transpose.Compiler.Embed

@[expose] public section

/-! At an exact endpoint, one fixed diagonal entry recovers polynomial
coefficients for the environment. Tensoring those coefficients with
the identity gives a representative of the same evaluated state. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval
open Matrix Finset Compiler
variable {d m : ℕ} (T : Theory d)

abbrev EnvCoeffs (m : ℕ) := Matrix T.ι (Fin m × T.ι) ℂ

def diagonalEnv (C : FrameCoeffs T m) (k : Fin d) : EnvCoeffs T m :=
  Matrix.of fun x r => C (x,k) ((r.1,k),r.2)

def lifted (E : EnvCoeffs T m) : FrameCoeffs T m :=
  Matrix.of fun x r => if x.2 = r.1.2 then E x.1 (r.1.1,r.2) else 0

theorem diagonal_lifted (C : FrameCoeffs T m) (k : Fin d) (U : Op d)
    (r : Fin m) (j i : Fin d) :
    eval T (lifted T (diagonalEnv T C k)) U (r,j) i =
      if i = j then eval T C U (r,k) k else 0 := by
  by_cases h : i = j <;> simp [eval_apply,lifted,diagonalEnv,h]

theorem target_bar {U : Op d} (hu : Iso U) (e : Fin m → ℂ) :
    target U e * bar U = env d e := by
  have hh : Uᵀ * bar U = 1 := mul_eq_one_comm.mp (bar_right hu)
  rw [← env_target, Matrix.mul_assoc,hh,Matrix.mul_one]

theorem exact_lifted {W : Op d → Frame d m} {C : FrameCoeffs T m}
    (hc : ∀ U, Iso U → eval T C U = W U * bar U)
    (he : Exact .free W) (k : Fin d) :
    ∀ U, Iso U → eval T C U = eval T (lifted T (diagonalEnv T C k)) U := by
  intro U hu
  obtain ⟨e,_,hw⟩ := he U hu
  ext ⟨r,j⟩ i
  rw [diagonal_lifted,hc U hu,hw,target_bar hu]
  simp [env,Matrix.one_apply,eq_comm]

def blockAt (P : Sq (T.ι × Fin d)) (j : Fin d) : Sq T.ι :=
  Matrix.of fun x y => P (x,j) (y,j)

theorem last_blocks (P : Sq (T.ι × Fin d)) : last P = ∑ j, blockAt T P j := by
  ext x y
  simp [blockAt]

theorem lifted_entry (E : EnvCoeffs T m) (P : Sq (T.ι × Fin d)) (G : Sq T.ι)
    (r : Fin m) (j : Fin d) (a b : T.ι) :
    ((lifted T E)ᴴ * up (Fin d) G * (P * lifted T E)) ((r,j),a) ((r,j),b) =
    (Eᴴ * G * (blockAt T P j * E)) (r,a) (r,b) := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, lifted, blockAt,ite_mul,mul_ite]

theorem lifted_read (E : EnvCoeffs T m) (P : Sq (T.ι × Fin d)) :
    read T (lifted T E) P = tally (Gram T) E (last P) := by
  rw [last_blocks,map_sum]
  change (∑ r : Register d m, ∑ a, ∑ b,
    ((lifted T E)ᴴ * up (Fin d) (Gram T a b) * (P * lifted T E)) (r,a) (r,b)).re =
    ∑ j, (∑ r, ∑ a, ∑ b, (Eᴴ * Gram T a b * (blockAt T P j * E)) (r,a) (r,b)).re
  rw [Fintype.sum_prod_type,sum_comm,Complex.re_sum]
  simp_rw [lifted_entry]

end Transpose.Paths.Eval
