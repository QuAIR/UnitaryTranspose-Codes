module

public import Transpose.Model.Channel

@[expose] public section

/-! Covers arbitrary reference coefficient vectors, as well as any prescribed
normalized reset state in the final memory. -/
noncomputable section
set_option autoImplicit false
namespace Transpose
open Matrix Compiler
variable {d m q : ℕ} {W : Op d → Frame d m} {U : Op d}

/-- The input is specified by its d coordinates in an arbitrary reference
space. No finiteness, choice of reference basis or normalization is needed. -/
theorem exact_with_reference {R : Type*} [AddCommMonoid R] [Module ℂ R]
    {e : Fin m → ℂ} (h : W U = target U e) (ψ : Fin d → R) (a : Fin m) (i : Fin d) :
    (∑ j, W U (a,i) j • ψ j) = e a • ∑ j, Uᵀ i j • ψ j := by
  rw [h,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [target,Matrix.of_apply,Matrix.transpose_apply,mul_smul]

theorem reset_to (hw : Realizes d q m W) (hr : Exact .reset W)
    {f : Fin m → ℂ} (hf : Normalized f) :
    ∃ V, Realizes d q m V ∧ ∀ U : Op d, Iso U →
      ∃ z : ℂ, star z * z = 1 ∧ V U = target U (z • f) := by
  obtain ⟨e,he,hh⟩ := hr
  obtain ⟨A,ha,h⟩ := transport_unitary (fun _ : Unit => e) (fun _ => f)
    (fun _ _ => Eq.trans (show star e ⬝ᵥ e = 1 from he)
      (show star f ⬝ᵥ f = 1 from hf).symm)
  have hg : A *ᵥ e = f := h ()
  refine ⟨_,post hw (widen_iso d ha),?_⟩
  intro U hu
  obtain ⟨z,hz,heq⟩ := hh U hu
  refine ⟨z,hz,?_⟩
  rw [heq,←env_target,←Matrix.mul_assoc,widen_env,mulVec_smul,hg,env_target]

theorem feasible_reset_iff (hd : 0 < d) :
    Feasible .reset d q ↔ ∃ (m : ℕ) (hm : 0 < m) (W : Op d → Frame d m),
      Realizes d q m W ∧ ∀ U : Op d, Iso U →
      ∃ z : ℂ, star z * z = 1 ∧ W U = target U (z • basisEnv ⟨0,hm⟩) := by
  constructor
  · rintro ⟨m,V,hv,he⟩
    have hp := memory_nonempty hd hv
    exact ⟨m,hp,reset_to hv he (norm_basisEnv ⟨0,hp⟩)⟩
  · rintro ⟨m,hp,V,hv,he⟩
    exact ⟨m,V,hv,basisEnv ⟨0,hp⟩,norm_basisEnv _,he⟩

theorem feasible_free_iff (hd : 0 < d) :
    Feasible .free d q ↔ ∃ (m : ℕ) (W : Op d → Frame d m), Realizes d q m W ∧
      ∀ U : Op d, Iso U → ∀ X, data (W U) X = Uᵀ * X * bar U := by
  constructor
  · rintro ⟨m,V,hv,he⟩
    exact ⟨m,V,hv,(exact_free_iff hd hv).mp he⟩
  · rintro ⟨m,V,hv,he⟩
    exact ⟨m,V,hv,(exact_free_iff hd hv).mpr he⟩

end Transpose
