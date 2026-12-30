module

public import Transpose.Paths.Eval.BlockSquare

@[expose] public section

/-! The local dual constraint is sufficient on the full ambient space.
If the trace vanishes, positivity and Cauchy force a zero expectation. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval.Positive₂
open Matrix
variable {d : ℕ} {T : Theory d} {σ : JointMat T →ₗ[ℝ] ℝ}
variable (hσ : Positive₂ T σ)
include hσ

theorem positive_of_square {D R : JointMat T} {b c : ℝ}
    (hr : Proj R) (cr : Compatible₂ T R) (cd : Compatible₂ T D) (hd : Dᴴ = D)
    (hl : R*D=D) (hu : D*R=D) (hs : Dᴴ*D = b • D - c • R)
    (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ σ D := by
  have hn := hσ D cd
  have hr' := hσ.proj hr cr
  have ht : σ (Dᴴ*D) = b*σ D-c*σ R := by rw [hs,map_sub,map_smul,map_smul]; rfl
  rcases hb.eq_or_lt with h0|hp
  · rw [← h0,zero_mul] at ht
    have hz : σ (Dᴴ*D) = 0 := by linarith [mul_nonneg hc hr']
    have hx := hσ.schwarz cd cr
    rw [hz,zero_mul,Real.sqrt_zero,mul_zero,hd,hr.adj,hl,hu,map_add] at hx
    linarith [neg_le_abs (σ D + σ D)]
  · exact nonneg_of_mul_nonneg_right (by linarith [mul_nonneg hc hr']) hp

theorem dual {P Q : JointMat T} {g x y u v : ℝ}
    (hp : Proj P) (hq : Proj Q) (ho : P*Q = 0)
    (cp : Compatible₂ T P) (cq : Compatible₂ T Q)
    (he : swap T.ι (Fin d)*P - Q*swap T.ι (Fin d) = g⁻¹ • (P+Q))
    (hg : 1 < g) (htr : 0 ≤ x+y-(u+v))
    (hdet : (x-y)*(u-v) ≤ g^2*((x-u)*(y-v))) :
    u*σ (swap T.ι (Fin d)*Q*swap T.ι (Fin d)) +
      v*σ (swap T.ι (Fin d)*P*swap T.ι (Fin d)) ≤ x*σ P + y*σ Q := by
  let S := swap T.ι (Fin d)
  have t : Two S P Q g⁻¹ := ⟨swap_adj,swap_swap,hp,hq,ho,he⟩
  have cr := cp.add cq
  have cd : Compatible₂ T (penalty S P Q g⁻¹ x y u v) :=
    ((cp.smul _).add (cr.smul _)).add ((cr.mul (compatible_swap T)).smul _)
  have hc : 0 ≤ (x-u)*(y-v) - (x-y)*(u-v)*(g⁻¹)^2 := by
    have hg' : 0 < g := by linarith
    apply sub_nonneg.mpr
    refine le_trans (mul_le_mul_of_nonneg_right hdet (sq_nonneg _)) ?_
    rw [mul_comm (g^2),mul_assoc,← mul_pow,mul_inv_cancel₀ hg'.ne',one_pow,mul_one]
  have h := hσ.positive_of_square t.sum_proj cr cd (t.penalty_adj x y u v)
    (t.penalty_left x y u v) (t.penalty_right x y u v)
    (t.characteristic x y u v) htr hc
  rw [t.penalty_eq,map_sub,map_add,map_add] at h
  simpa only [map_smul,smul_eq_mul,S] using sub_nonneg.mp h

end Transpose.Paths.Eval.Positive₂
