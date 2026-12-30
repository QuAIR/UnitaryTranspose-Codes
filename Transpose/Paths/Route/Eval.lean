module

public import Transpose.Paths.Route.Action
public import Transpose.Paths.Eval.Value

@[expose] public section

/-! The reset endpoint is supported on a single spectral value of the
interaction, as an identity after evaluation on the unitary group. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval
open Matrix Finset
variable {d q m : ℕ} {T : Theory d} {O : Type}

def entry (T : Theory d) (C : Coeff T O (Fin d)) (o : O) (i : Fin d) :
    Sq T.ι →ₗ[ℂ] ℂ where
  toFun R := ∑ a, ∑ x, R a x * C (x,i) (o,a)
  map_add' := by
    intro X Y
    simp only [Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro z X
    simp only [Matrix.smul_apply,smul_eq_mul, RingHom.id_apply,Finset.mul_sum,mul_assoc]

theorem entry_eq (T : Theory d) (C : Coeff T O (Fin d)) (o : O) (i : Fin d) (U : Op d) :
    entry T C o i (T.R U) = eval T C U o i := rfl

theorem eval_moment (T : Theory d) (C : Coeff T O (Fin d)) (o : O) (i : Fin d) (U : Op d) :
    eval T (T.A * C) U o i =
      ∑ j, momentMatrix T.A (T.translate (entry T C o j) U) i j := by
  simp only [eval_apply,Matrix.mul_apply,Fintype.sum_prod_type, Finset.mul_sum,
    momentMatrix,Matrix.of_apply,Theory.translate,LinearMap.coe_mk,AddHom.coe_mk,entry,
    Finset.sum_mul, mul_assoc]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs =>
    arg 2
    ext j
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]

theorem phase_action (h : T.Central q) (hd : 0 < d) (C : Coeff T O (Fin d))
    (F : Sq T.ι →ₗ[ℂ] ℂ) (hf : ∀ U, Iso U → UnitPhase (F (T.R U)))
    (hw : ∀ o i, ∃ w : ℂ, ∀ U, Iso U → eval T C U o i = w * F (T.R U)) :
    ∃ k : ℕ, d*k+1=d+q ∧ ∀ U, Iso U → eval T (T.A*C) U = (k:ℝ) • eval T C U := by
  obtain ⟨k,hk,hk'⟩ := h.phase hd F hf
  refine ⟨k,hk,?_⟩
  intro U hu
  ext o i
  have hm (j : Fin d) : momentMatrix T.A (T.translate (entry T C o j) U) =
      ((k:ℂ) * eval T C U o j) • (1 : Op d) := by
    obtain ⟨w,he⟩ := hw o j
    exact moment_scalar (G := entry T C o j) hu (fun P hp => (hk' U P hu hp).1) (w := w) he
  rw [eval_moment]
  simp [hm,Matrix.one_apply,Complex.real_smul]

theorem reset_action (h : T.Central q) (hd : 0 < d) {C : FrameCoeffs T m}
    {e : Fin m → ℂ} {z : Op d → ℂ} (he : Normalized e)
    (hz : ∀ U, Iso U → UnitPhase (z U))
    (hc : ∀ U, Iso U → eval T C U =
      Matrix.of (fun x i => z U * e x.1 * (if x.2=i then 1 else 0))) :
    ∃ k : ℕ, d*k+1=d+q ∧ ∀ U, Iso U → eval T (T.A*C) U = (k:ℝ) • eval T C U := by
  obtain ⟨r,hr⟩ : ∃ r, e r ≠ 0 := by
    by_contra! hn
    simp [Normalized,hn] at he
  let i : Fin d := ⟨0,hd⟩
  let F := (e r)⁻¹ • entry T C (r,i) i
  have hf (U : Op d) (hu : Iso U) : F (T.R U) = z U := by
    change (e r)⁻¹ * eval T C U (r,i) i = z U
    rw [hc U hu,Matrix.of_apply,ite_eq_left rfl,mul_one,mul_comm (z U),inv_mul_cancel_left₀ hr]
  apply phase_action h hd C F (fun U hu => by rw [hf U hu]; exact hz U hu)
  intro o j
  refine ⟨e o.1 * (if o.2=j then 1 else 0),?_⟩
  intro U hu
  rw [hc U hu,Matrix.of_apply,hf U hu]
  ring

end Transpose.Paths.Eval
