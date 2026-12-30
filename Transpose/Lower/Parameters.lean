module

public import Transpose.Comparison.Cube
public import Transpose.Lower.Free.SmoothSize
public import Transpose.Lower.Reset.SmoothError
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Global budget for both discrete comparisons. The padding is a real
number. No rounding of the logarithmic coordinates is required. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Lower
open Cells LowFree Real

/-- Width of the buffer at a singularity of the log-odds coordinate. -/
def margin (d : ℕ) : ℝ := 8192 * (log d)^4

/-- Number of stored coordinates is the index bound plus one. -/
def cost {c r : ℝ} (S : CubeSmooth c r) (n : ℕ) : ℝ := S.C * ((n:ℝ)+1)^S.A

/-- Conditions shared by the two lower bounds, independent of circuit cost. -/
structure Large (d : ℕ) : Prop where
  hd : 2 ≤ d
  hl : 100 ≤ log d

namespace Large
variable {d : ℕ} (H : Large d)
include H

theorem pos : 0 < d := by have := H.hd; omega
theorem real_pos : 0 < (d:ℝ) := by exact_mod_cast H.pos
theorem lp : 0 < log d := by linarith only [H.hl]
theorem one : 1 ≤ log d := by linarith only [H.hl]
theorem log_le : 2 ≤ log d := by linarith only [H.hl]
theorem loglog : 0 ≤ log (log d) := Real.log_nonneg H.one

/-- The tangent line to log at 100 dominates log X for every X > 0. -/
theorem log_power : (log d)^17 ≤ (d:ℝ) := by
  have hp := H.lp
  have h := log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ)<100))
  rw [log_div hp.ne' (by norm_num)] at h
  have hm := log_le_log (by norm_num : (0:ℝ) < 100) (by norm_num : (100:ℝ) ≤ 2^7)
  rw [Real.log_pow] at hm
  rw [← Real.log_le_log_iff (by positivity : 0 < (log d)^17) H.real_pos,Real.log_pow]
  norm_num at hm ⊢
  linarith only [H.hl,h,hm,Real.log_two_lt_d9]

omit H in
/-- Height bounds survive even the auxiliary increment at a horizontal edge.
Its output need not be sorted. -/
theorem increment_height {h : Columns} {j : ℕ} (v : Valid d h)
    (hj : h j < d) (i : ℕ) : grow h j i ≤ d := by
  by_cases hi : i = j
  · rw [hi,grow_self]
    omega
  rw [grow_ne _ hi]
  exact v.le i

theorem margin_ge : 2 ≤ margin d := by
  have h : 1 ≤ (log d)^4 := one_le_pow₀ H.one
  unfold margin
  linarith only [h]

theorem margin_pos : 0 < margin d := by linarith only [H.margin_ge]

theorem log_margin : log (margin d) ≤ 4*log (log d)+10 := by
  have hp := H.lp
  rw [margin,show (8192:ℝ) = 2^13 by norm_num,
    log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
  norm_num
  linarith only [Real.log_two_lt_d9]

theorem log_successor : log (margin d + 1) ≤ log (margin d)+1 := by
  have hp := H.margin_pos
  have h := log_le_log (by positivity : 0 < margin d+1)
    (show margin d+1 ≤ 2*margin d by linarith only [H.margin_ge])
  rw [Real.log_mul (by norm_num) hp.ne'] at h
  linarith only [h,Real.log_two_lt_d9]

theorem margin_cap : margin d ≤ cap d 3 := by
  have hp := H.lp
  have h : (8192:ℝ) ≤ (log d)^10 :=
    le_trans (by norm_num : (8192:ℝ) ≤ 100^10)
      (pow_le_pow_left₀ (by norm_num) H.hl 10)
  rw [cap,le_div_iff₀ (by positivity),margin,mul_assoc,←pow_add]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (log d)^(4+3))).trans ?_
  rw [← pow_add]
  exact H.log_power

theorem margin_le : margin d ≤ M d := H.margin_cap.trans (cap_le_M H.pos H.log_le (by decide))

theorem ratio : 1+2*M d/cap d 3 ≤ eps d * margin d := by
  have hd := H.real_pos
  have hp := H.lp
  have h : 2*M d/cap d 3 = 2*(log d)^2 := by
    rw [M,cap]
    field_simp
  rw [h,eps,margin]
  field_simp
  nlinarith only [H.one,sq_nonneg (log d-1)]

theorem ep : 0 < eps d := by have := H.lp; unfold eps; positivity

theorem small : eps d ≤ 1/64 := by
  rw [eps,div_le_div_iff₀ (by have := H.lp; positivity) (by norm_num)]
  nlinarith [H.hl]

theorem budget_eq {c r : ℝ} (S : CubeSmooth c r) (ha : S.A = 0)
    (hc : S.C = 128/(1/log d)^2) (n : ℕ) :
    64 * cost S n = eps d * margin d := by
  have hp := H.lp
  rw [cost,ha,pow_zero,mul_one,hc,eps,margin]
  field_simp
  ring

theorem budget {c r : ℝ} (S : CubeSmooth c r) (ha : S.A = 0)
    (hc : S.C = 128/(1/log d)^2) (n : ℕ) :
    LowReset.Budget (cost S n) (margin d) (eps d) := by
  refine ⟨?_,H.ep,H.small.trans (by norm_num),(H.budget_eq S ha hc n).le⟩
  rw [cost,ha,pow_zero,mul_one]
  exact S.Cge

end Large
end Transpose.Lower
