module

public import Transpose.Paths.Route.Basic

@[expose] public section

/-! Explicit query witnesses. The extra marked column is moved past the
query column by a swap. No assumption on the input representation is needed. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Compiler Matrix Finset
open scoped Kronecker
variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] {d : ℕ}

private def stored (R : Op d → Sq α) (M : Matrix (α × Fin d) γ ℂ)
    (U : Op d) : Matrix (α × γ) (Fin d) ℂ :=
  Matrix.of fun x i => ∑ a, R U x.1 a * M (a,i) x.2

omit [DecidableEq α] in
private theorem exchange_sums (f : α → γ → α → α → ℂ) :
    (∑ x, ∑ y, ∑ a, ∑ b, f x y a b) = ∑ a, ∑ b, ∑ x, ∑ y, f x y a b := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s := (univ : Finset (α × γ))) (t := (univ : Finset (α × α)))
      (f := fun x y => f x.1 x.2 y.1 y.2))

omit [DecidableEq α] in
private theorem gram_stored (R : Op d → Sq α) (M : Matrix (α × Fin d) γ ℂ) :
    gram (stored R M) = bare R (M*Mᴴ) := by
  funext U V
  ext i j
  rw [bare_apply]
  simp only [gram, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    stored, Matrix.of_apply, star_sum, star_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [exchange_sums]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

private def ready (R : Op d → Sq α) (M : Matrix ((α × Fin d) × Fin d) γ ℂ)
    (U : Op d) : Matrix ((α × γ) × Fin d) (Fin d) ℂ :=
  Matrix.of fun x i => ∑ a, R U x.1.1 a * M ((a,i),x.2) x.1.2

private def flatten (M : Matrix ((α × Fin d) × Fin d) γ ℂ) :
    Matrix (α × Fin d) (γ × Fin d) ℂ :=
  Matrix.of fun a x => M (a,x.2) x.1

omit [DecidableEq α] in
private theorem gram_ready (R : Op d → Sq α) (M : Matrix ((α × Fin d) × Fin d) γ ℂ) :
    gram (ready R M) = bare R (last (M * Mᴴ)) := by
  have hm : last (M * Mᴴ) = flatten M * (flatten M)ᴴ := by
    ext a b
    simp only [last_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      flatten, Matrix.of_apply]
    rw [sum_comm]
  rw [hm, ← gram_stored]
  funext U V
  ext i j
  rw [gram, gram, Matrix.mul_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv (Equiv.prodAssoc α γ (Fin d)) _ _ fun _ => rfl

private theorem gram_called (R : Op d → Sq α) (M : Sq ((α × Fin d) × Fin d)) :
    gram (call (ready R M)) =
      bare (fun U => R U ⊗ₖ U) ((swap α (Fin d)*M) * (swap α (Fin d)*M)ᴴ) := by
  let S := swap α (Fin d)
  let γ := (α × Fin d) × Fin d
  let e : (α × γ) × Fin d ≃ (α × Fin d) × γ :=
    ⟨fun x => ((x.1.1,x.2),x.1.2), fun x => ((x.1.1,x.2),x.1.2), fun _ => rfl, fun _ => rfl⟩
  have h (U : Op d) (x : (α × γ) × Fin d) (i : Fin d) :
      call (ready R M) U x i = stored (fun U => R U ⊗ₖ U) (S*M) U (e x) i := by
    rcases x with ⟨⟨a,z⟩,j⟩
    simp only [call, ready, stored, Matrix.of_apply, Fintype.sum_prod_type,
      S, swap_left, flipIdx, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun k _ => ?_
    change U j k * (R U a b * M ((b,i),k) z) = R U a b * U j k * M ((b,i),k) z
    ring
  rw [← gram_stored]
  funext U V
  ext i j
  rw [gram, gram, Matrix.mul_apply, Matrix.mul_apply]
  apply Fintype.sum_equiv e
  intro x
  rw [conjTranspose_apply, h, h, conjTranspose_apply]

theorem route_raw (R : Op d → Sq α) (M : Sq ((α × Fin d) × Fin d)) :
    Step (bare R (last (M * Mᴴ)))
      (bare (fun U => R U ⊗ₖ U) ((swap α (Fin d)*M) * (swap α (Fin d)*M)ᴴ)) := by
  refine Step.of_call (ready R M) ?_ ?_
  · rw [gram_ready]; exact EqOn.refl _
  · rw [gram_called]; exact EqOn.refl _

end Transpose.Paths
