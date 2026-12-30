module

public import Transpose.Lower.Endpoint

@[expose] public section

/-! Apply the terminal comparison at the actual weights of the circuit.
The lower estimate therefore applies without a width hypothesis and
without specifying any particular terminal parent or legal mark. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Lower.Large
open Cells LowFree Real
variable {d q : ℕ} {c : ℝ} (H : Large d)
include H

theorem free_step (S : CubeSmooth c (2*log d))
    (ha : S.A = 0) (hc : S.C = 128/(1/log d)^2) (hprice : 0 ≤ c)
    (hf : Feasible .free d q) (hq : (q:ℝ) ≤ scale d) :
    log d ≤ c*((q:ℝ)/d) + log (margin d) + 3*log (log d) + 6*c + 52 := by
  obtain ⟨a,v,hp⟩ := (H.dual S (H.budget S ha hc (count d q))).free H.hd hf
  have ht := endpoint (V := adjusted S d q)
    (F := c*((count d q:ℝ)+1) + 18) (R := log (cap d 3))
    H.pos v H.margin_pos (fun i _ => H.final S hq v i)
  rw [Real.exp_log (cap_pos H.pos H.log_le 3),log_cap H.pos H.log_le] at ht
  have hu := (div_le_one H.real_pos).mpr (cap_le H.pos H.log_le 3)
  have hh := mul_le_mul_of_nonneg_left (count_le H.pos H.log_le hq) hprice
  norm_num at ht
  linarith only [H.initial S hq,hh,hu,ht,hp]

/-- Variable-environment bound for any feasible count. -/
theorem free_of_comparison
    (S : CubeSmooth (4+1/log d) (2*log d)) (ha : S.A = 0) (hc : S.C = 128/(1/log d)^2)
    (hf : Feasible .free d q) :
    (d:ℝ)*(1/4*log d - 7/4*log (log d) - 22) ≤ (q:ℝ) := by
  rcases le_or_gt (q:ℝ) (scale d) with hq|hq
  · have hp := H.lp
    have h1 := H.free_step S ha hc (by positivity) hf hq
    have h3 : 1/log d*((q:ℝ)/d) ≤ 1 := by
      rw [←mul_div_right_comm,div_le_iff₀ hp,one_mul,one_mul,div_le_iff₀ H.real_pos,mul_comm]
      exact hq
    have h4 : 6 * (1/log d) ≤ 1 := by
      rw [←mul_div_assoc,div_le_iff₀ hp]; linarith only [H.hl]
    rw [mul_comm,←le_div_iff₀ H.real_pos]
    linarith only [h1,H.log_margin,h3,h4]
  exact (mul_le_mul_of_nonneg_left
    (show 1/4*log d-7/4*log (log d)-22 ≤ log d by
      linarith only [H.lp,H.loglog]) H.real_pos.le).trans hq.le

end Transpose.Lower.Large
