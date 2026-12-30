module

public import Transpose.Paths.Eval.Env

@[expose] public section

/-! Partial trace of a compatible observable gives the endpoint
environment functional. No assumption on the dependence of the
environment on the oracle is required. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval
open Matrix Finset Compiler
variable {d m : ℕ} {T : Theory d}

theorem compatible_one (T : Theory d) : Compatible T (Fin d) 1 := by
  intro X _
  rw [Matrix.one_mul,Matrix.mul_one]

theorem compatible_up {M : Sq T.ι} (h : ∀ X, T.Sym X → X*M = M*X) :
    Compatible T (Fin d) (up (Fin d) M) := by
  intro X hx
  rw [← up_mul,← up_mul,h X hx]

theorem free_lifted (hd : 0 < d) (reg : T.Regular) {C : FrameCoeffs T m}
    (hρ : Good T (read T C)) (E : EnvCoeffs T m)
    (h : ∀ U, Iso U → eval T C U = eval T (lifted T E) U) : Free T (read T C) := by
  let μ := tally (Gram T) E
  have eq (P : Sq (T.ι × Fin d)) (hp : Compatible T (Fin d) P) : read T C P = μ (last P) :=
    (read_congr reg h hp).trans (lifted_read T E P)
  have hu (X : Sq T.ι) : μ (last (up (Fin d) X)) = (d:ℝ) * μ X := by
    rw [last_up,Fintype.card_fin,map_smul,smul_eq_mul]
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨μ,?_,?_,eq⟩
  · apply mul_left_cancel₀ hd'.ne'
    rw [← hu,up_one,← eq _ (compatible_one T),hρ.mass,mul_one]
  · intro M hm
    have hn := read_nonneg T reg (lifted T E) (compatible_up hm)
    rw [up_adj,← up_mul,lifted_read] at hn
    exact nonneg_of_mul_nonneg_right (by rwa [← hu]) hd'

theorem free_of_exact (hd : 0 < d) (reg : T.Regular)
    {W : Op d → Frame d m} {C : FrameCoeffs T m}
    (hρ : Good T (read T C)) (hc : ∀ U, Iso U → eval T C U = W U * bar U)
    (he : Exact .free W) : Free T (read T C) :=
  free_lifted hd reg hρ _ (exact_lifted T hc he ⟨0,hd⟩)

end Transpose.Paths.Eval
