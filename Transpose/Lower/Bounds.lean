module

public import Transpose.Comparison.Smooth
public import Transpose.Lower.Reset
public import Transpose.Lower.Environment
public import Transpose.Endpoints.Optimum

@[expose] public section

/-! Both discrete lower estimates use the same comparison on the cube
of radius twice the natural logarithm of the dimension. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Lower
open Real
variable {d q : ℕ}

theorem comparison (H : Large d) :
    ∃ S : CubeSmooth (4+1/log d) (2*log d), S.A = 0 ∧ S.C = 128/(1/log d)^2 := by
  have hu := (div_le_one H.lp).mpr H.one
  have h := Paper.cube_comparison (one_div_pos.mpr H.lp) hu
  rw [show 2 / (1/log d) = 2 * log d by rw [div_eq_mul_inv,one_div,inv_inv]] at h
  exact h

/-- The reset lower estimate for each feasible query count. -/
theorem reset (hd : 2 ≤ d) (hl : 100 ≤ log d) (hf : Feasible .reset d q) :
    (d:ℝ)*(1/2*log d - 2*log (log d) - 14) ≤ (q:ℝ) := by
  have H : Large d := ⟨hd,hl⟩
  obtain ⟨S,ha,hc⟩ := comparison H
  exact H.reset_of_comparison S ha hc hf

/-- The variable-environment lower estimate for each feasible query count. -/
theorem free (hd : 2 ≤ d) (hl : 100 ≤ log d) (hf : Feasible .free d q) :
    (d:ℝ)*(1/4*log d - 7/4*log (log d) - 22) ≤ (q:ℝ) := by
  have H : Large d := ⟨hd,hl⟩
  obtain ⟨S,ha,hc⟩ := comparison H
  exact H.free_of_comparison S ha hc hf

theorem reset_ratio (hd : 2 ≤ d) (hl : 100 ≤ log d) (hf : Feasible .reset d q) :
    1/2*log d - 2*log (log d) - 14 ≤ (q:ℝ)/d := by
  rw [le_div_iff₀ (Large.real_pos ⟨hd,hl⟩),mul_comm]
  exact reset hd hl hf

theorem free_ratio (hd : 2 ≤ d) (hl : 100 ≤ log d) (hf : Feasible .free d q) :
    1/4*log d - 7/4*log (log d) - 22 ≤ (q:ℝ)/d := by
  rw [le_div_iff₀ (Large.real_pos ⟨hd,hl⟩),mul_comm]
  exact free hd hl hf

/-- Both attained minima satisfy the lower bounds of Appendix C for ln d ≥ 100. -/
theorem lower_explicit (d : ℕ) (hd : 2 ≤ d) (hl : 100 ≤ log d) :
    (d:ℝ)*(1/2*log d - 2*log (log d) - 14) ≤ (queries .reset d:ℝ) ∧
    (d:ℝ)*(1/4*log d - 7/4*log (log d) - 22) ≤ (queries .free d:ℝ) :=
  ⟨reset hd hl (queries_spec .reset hd).1, free hd hl (queries_spec .free hd).1⟩

end Transpose.Lower
