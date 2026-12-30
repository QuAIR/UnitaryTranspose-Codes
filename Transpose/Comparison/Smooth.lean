module

public import Transpose.Comparison.Cube
public import Transpose.Comparison.Drift
public import Transpose.Comparison.Gap

@[expose] public section

/-! Theorem 13. Comparison on the required interval, with dimension-free
finite-step loss 128/θ². The same formula works in every dimension. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paper
open Real Weak Robin.Bridge
variable {n i j : ℕ} {r : Marks} {a b θ : ℝ}

private theorem drift_root (θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a*b) + 6*faceScale θ ≤ √((a+drift θ)*(b+drift θ)) := by
  refine (add_le_add_right (drift_margin θ) _).trans ?_
  simpa only [one_mul,mul_one,Real.sqrt_one] using
    gm_mix zero_le_one (drift_nonneg θ) ha hb zero_le_one zero_le_one

private theorem score_cross_forward (h : 0 < θ) (hu : θ ≤ 1)
    (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) (ht : 0 ≤ r j-r i) :
    (score θ n r j - score θ n r i)^2 ≤
      K (r j-r i)^2 * (response θ n r i j * response θ n r j i) := by
  have hd := faceScale_pos h
  have ha := ((P_nice hi).slope_unit hd j r).1
  have hb := ((P_nice hj).slope_unit hd i r).1
  have he := averaged_error hd (faceScale_le_one h hu) hi hj hij ht
  have hh := pow_le_pow_left₀ (abs_nonneg _)
    (he.trans (mul_le_mul_of_nonneg_left (drift_root θ ha hb) (K_nonneg ht))) 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (mul_nonneg
    (add_nonneg ha (drift_nonneg θ)) (add_nonneg hb (drift_nonneg θ)))] at hh
  rw [score,score,response,response,← sub_div,add_sub_add_right_eq_sub,
    sub_sub_sub_cancel_right,div_pow,div_mul_div_comm,← sq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (sq_nonneg _)

/-- The drift cancels in the score difference and increases both responses.
No strict ordering of the marks is required. -/
theorem score_cross (h : 0 < θ) (hu : θ ≤ 1) (r : Marks)
    (hi : i ≤ n) (hj : j ≤ n) :
    (score θ n r j - score θ n r i)^2 ≤
      (exp (r j-r i) + exp (-(r j-r i)) - 2) *
        (response θ n r i j * response θ n r j i) := by
  rw [← K_sq]
  by_cases hij : i = j
  · subst j
    simp [K]
  rcases le_total (r i) (r j) with he | he
  · exact score_cross_forward h hu hi hj hij (sub_nonneg.mpr he)
  rw [sub_sq_comm,show r j-r i = -(r i-r j) by ring,K_neg,neg_sq,
    mul_comm (response θ n r i j)]
  exact score_cross_forward h hu hj hi (Ne.symm hij) (sub_nonneg.mpr he)

/-- Explicit witnesses with price 4+θ and radius 2/θ. -/
def regularized (h : 0 < θ) (hu : θ ≤ 1) : CubeSmooth (4+θ) (2/θ) where
  P := score θ
  J := response θ
  A := 0
  C := 128/θ^2
  Cge := by
    rw [le_div_iff₀ (sq_pos_of_pos h)]
    linarith only [pow_le_one₀ h.le hu (n := 2)]
  low {n} r {i} hi hr := (score_price h hu hi hr).1
  high {n} r {i} hi hr := (score_price h hu hi hr).2
  unit {n} r {i j} hi _ := response_unit h hi r j
  cross {n} r {i j} hi hj := score_cross h hu r hi hj
  change {n} r {i j} hi hj := by
    rw [pow_zero,mul_one]
    exact response_change h hi hj r
  drop {n} r s {i j} hi hj he hle := by
    rw [pow_zero,mul_one]
    exact score_drop h hi hj he hle

/-- Theorem 13, with the constants part of the conclusion. -/
theorem cube_comparison (h : 0 < θ) (hu : θ ≤ 1) :
    ∃ S : CubeSmooth (4+θ) (2/θ), S.A = 0 ∧ S.C = 128/θ^2 :=
  ⟨regularized h hu,rfl,rfl⟩

end Transpose.Paper
