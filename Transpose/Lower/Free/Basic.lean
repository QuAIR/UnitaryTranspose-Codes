module

public import Transpose.Lower.Free.Charge

@[expose] public section

/-! The free-endpoint lower bound follows from comparisons with arbitrarily
small leading losses. Neither the constants nor the cutoffs need be uniform
in the prescribed loss. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells.LowFree
open Filter

theorem logloss (K C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, K * Real.log (Real.log d) + C ≤ η * Real.log d := by
  have ht : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := (Real.isLittleO_log_id_atTop.const_mul_left K).add
    (Asymptotics.isLittleO_const_id_atTop C)
  filter_upwards [ht.eventually (he.bound hη), ht.eventually (eventually_ge_atTop 0)]
    with d hd hl
  change ‖K * Real.log (Real.log d) + C‖ ≤ η * ‖Real.log d‖ at hd
  rw [Real.norm_of_nonneg hl,Real.norm_eq_abs] at hd
  exact (le_abs_self _).trans hd

theorem lower (hb : ∀ η : ℝ, 0 < η → ∃ (A B : ℕ) (C : ℝ),
    ∀ᶠ d : ℕ in atTop, ∀ q : ℕ, (q:ℝ) ≤ scale d → Bridge d q A B C η) :
    Lower .free (1/4) := by
  intro ε hε
  obtain ⟨A,B,C,hc⟩ := hb ε hε
  have ht : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),ht.eventually (eventually_ge_atTop 2),
      logloss ((A:ℝ)+B) (2*C+25+6*ε) hε,hc] with d hd hl he hb' q hf
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rcases le_total (q:ℝ) (scale d) with hq|hq
  · have hu := (hb' q hq).bound hd hl hf hq hε.le
    have hh : (1/4-ε)*Real.log d ≤ (q:ℝ)/d := by linarith
    rw [scale,mul_comm (d:ℝ),← mul_assoc]
    exact (le_div_iff₀ hp).mp hh
  · refine le_trans ?_ hq
    exact mul_le_of_le_one_left (mul_nonneg hp.le (by linarith : 0 ≤ Real.log d))
      (by linarith)

end Transpose.Cells.LowFree
