module

public import Transpose.Lower.Free.Count
public import Transpose.Cells.EvaluateEndpoint
public import Transpose.Cells.Comparison

@[expose] public section

/-! A pointwise lower estimate on the legal marks implies an unconditional
expectation estimate at every shape. The charge can depend on the query
budget but does not count all open columns at a terminal shape. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells.LowFree
open Finset
variable {d q i : ℕ} {h : Columns} {V : Potential}

theorem content_pos (v : Valid d h) (i : ℕ) {L : ℝ} (hL : 0 < L) :
    0 < (d:ℝ) + L + ct h i := by
  have hm : (h i:ℝ) ≤ d := by exact_mod_cast v.le i
  unfold ct
  linarith [Nat.cast_nonneg (α := ℝ) i]

theorem endpoint (hd : 0 < d) (v : Level d q h) {L R F : ℝ} (hL : 0 < L)
    (hV : ∀ i, Legal d h i →
      min (Real.log ((d:ℝ)+L+ct h i)) R - F ≤ V h i) :
    R - Real.exp R / d - F ≤ payout V d q h := by
  let x (j : ℕ) := (d:ℝ) + L + ct h j
  have hx : ∀ i ≤ q+1, d + ct h i ≤ x i := by
    intro i _
    unfold x
    linarith
  have hp : ∀ i ≤ q+1, 0 < x i := fun i _ => content_pos v.toValid i hL
  have hu := prob_log_cap hd v.toValid v.width hx hp R
  have hl : R - Real.exp R / d - F ≤
      ∑ i ∈ range (q+2), prob d h (q+1) i * (min (Real.log (x i)) R - F) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,← sum_mul,prob_sum hd v.sorted v.width,one_mul]
    exact sub_le_sub_right hu _
  refine hl.trans (sum_le_sum fun i hi => ?_)
  have hi' : i ≤ q+1 := Nat.le_of_lt_succ (mem_range.mp hi)
  by_cases hlegal : Legal d h i
  · exact mul_le_mul_of_nonneg_left (hV i hlegal) (prob_nonnegative v.toValid hi')
  rw [prob_zero v.toValid hlegal hi',zero_mul,zero_mul]

def Bridge (d q A B : ℕ) (C η : ℝ) : Prop :=
  ∃ V : Potential, Dual d q V ∧
    V (seed d) 0 ≤ Real.log (pad d A) + C + η * Real.log d ∧
    ∀ {h i}, Level d q h → Legal d h i →
      min (Real.log ((d:ℝ) + pad d A + ct h i)) (Real.log (cap d B)) -
        (4+η)*((count d q:ℝ)+1) - C - η * Real.log d ≤ V h i

end Transpose.Cells.LowFree
