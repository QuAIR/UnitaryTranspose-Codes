module

public import Transpose.Paths.Eval.Interface
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Positivity on the joint commutant controls the symmetrized cross
terms. The real-linear functional itself need not be symmetric. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval
open Matrix
variable {d : ℕ}

abbrev JointMat (T : Theory d) := Sq ((T.ι × Fin d) × Fin d)
def Positive₂ (T : Theory d) (σ : JointMat T →ₗ[ℝ] ℝ) :=
  ∀ M, Compatible₂ T M → 0 ≤ σ (Mᴴ*M)

variable {T : Theory d} {P Q : JointMat T}

theorem Compatible₂.add (hp : Compatible₂ T P) (hq : Compatible₂ T Q) :
    Compatible₂ T (P+Q) := by
  intro X hx
  rw [Matrix.mul_add, Matrix.add_mul, hp _ hx, hq _ hx]

theorem Compatible₂.mul (hp : Compatible₂ T P) (hq : Compatible₂ T Q) :
    Compatible₂ T (P*Q) := fun X hx => (Commute.mul_right (hp X hx) (hq X hx)).eq

theorem Compatible₂.smul (hp : Compatible₂ T P) (c : ℝ) :
    Compatible₂ T (c • P) := by
  intro X hx
  rw [Matrix.mul_smul,Matrix.smul_mul,hp _ hx]

theorem compatible_swap (T : Theory d) : Compatible₂ T (swap T.ι (Fin d)) := by
  intro X _
  ext ⟨⟨a,i⟩,j⟩ ⟨⟨b,k⟩,l⟩
  rw [swap_left,swap_right]
  simp only [flipIdx,up_apply]
  split <;> split <;> rfl

theorem cross_bound {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ t : ℝ, 0 ≤ A+t*C+t^2*B) : |C| ≤ 2*Real.sqrt (A*B) := by
  have hh : C^2 ≤ 4*A*B := by
    rcases hb.eq_or_lt with hz|hp
    · subst B
      by_cases hc : C = 0
      · simp [hc]
      have hh := h (-(A+1)/C)
      rw [div_mul_cancel₀ _ hc,mul_zero] at hh
      linarith
    · have hh := h (-C/(2*B))
      field_simp at hh
      linarith
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (mul_nonneg ha hb)]
  linarith

namespace Positive₂
variable {σ : JointMat T →ₗ[ℝ] ℝ} (hσ : Positive₂ T σ)
include hσ

theorem proj (hp : Proj P) (cp : Compatible₂ T P) : 0 ≤ σ P := by
  simpa only [hp.adj,hp.idempotent] using hσ P cp

theorem schwarz (cp : Compatible₂ T P) (cq : Compatible₂ T Q) :
    |σ (Pᴴ*Q+Qᴴ*P)| ≤ 2 * Real.sqrt (σ (Pᴴ*P) * σ (Qᴴ*Q)) := by
  refine cross_bound (hσ P cp) (hσ Q cq) ?_
  intro t
  have h := hσ _ (cp.add (cq.smul t))
  simp only [conjTranspose_add,conjTranspose_smul,star_trivial,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,map_add,map_smul,smul_eq_mul] at h ⊢
  linarith

end Positive₂
end Transpose.Paths.Eval
