module

public import Transpose.Paths.Route.Gram
public import Transpose.Paths.Route.Move

@[expose] public section

/-! The two orders of two additions interfere according to the signed
two-by-two swap matrix, with no interference between the outgoing flags. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Compiler Matrix Finset
open scoped Kronecker ComplexOrder
variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}
variable {R : Op d → Sq α} {P Q : Sq (α × Fin d)}
variable {L L' T : Sq ((α × Fin d) × Fin d)} {s s' δ β : ℝ}

omit [DecidableEq α] in
theorem edge_last (R : Op d → Sq α) (hs : last L = s • P) (hs0 : s ≠ 0) :
    ((d:ℝ)/(trace L).re) • bare R (last L) = edge R P := by
  rw [trace_of_last hs, hs, bare_smul, smul_smul, edge, mul_comm s, ← div_div,
    div_mul_cancel₀ _ hs0]

theorem route_single (hL : Proj L) (hs : last L = s • P) (hs0 : s ≠ 0)
    (ha : swap α (Fin d) * L = δ • L) (ha2 : δ^2 = 1) :
    Step (edge R P) (edge (fun U => R U ⊗ₖ U) L) := by
  have hn := (Complex.nonneg_iff.mp hL.nonneg_trace).1
  have h := (route_raw R L).smul (r := (d:ℝ)/(trace L).re)
    (div_nonneg (Nat.cast_nonneg _) hn)
  rw [hL.adj, hL.idempotent, edge_last R hs hs0, ha, Matrix.conjTranspose_smul,
    star_trivial,hL.adj, Matrix.smul_mul, Matrix.mul_smul, hL.idempotent, smul_smul,
    ← sq, ha2, one_smul] at h
  exact h

private theorem mix_gram {ι : Type} [Fintype ι] [DecidableEq ι]
    {L L' T : Sq ι} (hL : Proj L) (hT : Tᴴ*T=L) (hT' : T*Tᴴ=L') (x y : ℝ) :
    (x • L + y • T) * (x • L + y • T)ᴴ =
      x^2 • L + y^2 • L' + (x*y) • (T+Tᴴ) := by
  have ht := support_of_gram hL hT
  have ha := congrArg Matrix.conjTranspose ht
  rw [conjTranspose_mul,hL.adj] at ha
  simp only [conjTranspose_add,conjTranspose_smul,star_trivial,hL.adj,
    Matrix.add_mul,Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hL.idempotent,
    ht,ha,hT']
  module

private theorem mix_before (R : Op d → Sq α) (hL : Proj L)
    (hs : last L = s • P) (hs' : last L' = s' • Q) (hs0 : s ≠ 0) (hs0' : s' ≠ 0)
    (hT : Tᴴ*T=L) (hT' : T*Tᴴ=L') (ht0 : last T=0) (x y : ℝ) :
    ((d:ℝ)/(trace L).re) • bare R (last ((x • L + y • T) * (x • L + y • T)ᴴ)) =
    x^2 • edge R P + y^2 • edge R Q := by
  have he : trace L = trace L' := by rw [← hT, ← hT', trace_mul_comm]
  rw [mix_gram hL hT hT']
  simp only [last_add, last_smul, route_last_adj, ht0, conjTranspose_zero, add_zero,
    smul_zero, bare_add, bare_smul, smul_add]
  rw [smul_comm ((d:ℝ)/(trace L).re), edge_last R hs hs0, he,
    smul_comm ((d:ℝ)/(trace L').re), edge_last R hs' hs0']

private theorem mix_after {R' : Op d → Sq (α × Fin d)} (hL : Proj L)
    (hT : Tᴴ*T=L) (hT' : T*Tᴴ=L') (ht : EqOn (bare R' T) 0)
    (hta : EqOn (bare R' Tᴴ) 0) (x y : ℝ) :
    EqOn (((d:ℝ)/(trace L).re) • bare R' ((x • L + y • T) * (x • L + y • T)ᴴ))
      (y^2 • edge R' L' + x^2 • edge R' L) := by
  have he : trace L = trace L' := by rw [← hT, ← hT', trace_mul_comm]
  rw [mix_gram hL hT hT']
  intro U V hu hv
  simp only [bare_add, bare_smul, Pi.smul_apply, Pi.add_apply, ht U V hu hv, hta U V hu hv,
    Pi.zero_apply, add_zero, smul_zero, edge, he]
  rw [smul_add, add_comm, smul_comm _ (y^2), smul_comm _ (x^2)]

theorem route_pair (hP : Proj P) (_hQ : Proj Q) (ho : P*Q = 0)
    (hR : ∀ U, Iso U → (R U ⊗ₖ U) * P = P * (R U ⊗ₖ U))
    (hL : Proj L) (hPL : up (Fin d) P * L = L) (hQL : up (Fin d) Q * L' = L')
    (hs : last L = s • P) (hs' : last L' = s' • Q) (hs0 : s ≠ 0) (hs0' : s' ≠ 0)
    (hT : Tᴴ*T=L) (hT' : T*Tᴴ=L') (ht0 : last T=0)
    (ha : swap α (Fin d) * L = δ • L + β • T)
    (hb : swap α (Fin d) * T = β • L - δ • T) (x y : ℝ) :
    Step (x^2 • edge R P + y^2 • edge R Q)
      ((β*x-δ*y)^2 • edge (fun U => R U ⊗ₖ U) L' +
       (δ*x+β*y)^2 • edge (fun U => R U ⊗ₖ U) L) := by
  have hn := (Complex.nonneg_iff.mp hL.nonneg_trace).1
  have h := (route_raw R (x • L + y • T)).smul (r := (d:ℝ)/(trace L).re)
    (div_nonneg (Nat.cast_nonneg _) hn)
  have hm : swap α (Fin d) * (x • L + y • T) =
      (δ*x+β*y) • L + (β*x-δ*y) • T := by
    rw [Matrix.mul_add, Matrix.mul_smul,Matrix.mul_smul,ha,hb]
    module
  rw [mix_before R hL hs hs' hs0 hs0' hT hT' ht0, hm] at h
  obtain ⟨ht,hta⟩ := route_off (R := fun U => R U ⊗ₖ U) hP ho hR hL hPL hQL hT hT'
  exact h.congr (EqOn.refl _) (mix_after hL hT hT' ht hta _ _)

end Transpose.Paths
