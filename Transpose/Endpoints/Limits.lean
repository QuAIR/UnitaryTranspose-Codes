module

public import Transpose.Endpoints.Rates

@[expose] public section

/-! Squeeze the attained costs along the full sequence of integer dimensions.
Both use the same integer bracket for the cube root of the natural logarithm. -/
noncomputable section
set_option autoImplicit false
namespace Transpose
open Filter Real
open scoped Topology

theorem exists_log_cube_cut (d : ℕ) : ∃ n : ℕ, log d < ((n:ℝ)+1)^3 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (log d)
  exact ⟨m,by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3]⟩

/-- Integer part of the cube root of log d, defined by its upper cut. -/
def bracket (d : ℕ) : ℕ := Nat.find (exists_log_cube_cut d)

theorem bracket_spec {d : ℕ} (hd : 2 ≤ d) :
    (bracket d:ℝ)^3 ≤ log d ∧ log d < ((bracket d:ℝ)+1)^3 := by
  refine ⟨?_,Nat.find_spec (exists_log_cube_cut d)⟩
  by_cases h : bracket d = 0
  · simpa only [h,Nat.cast_zero,zero_pow (by decide : 3 ≠ 0)] using
      (log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast (show 1 ≤ d by omega)))
  have hl : bracket d - 1 < Nat.find (exists_log_cube_cut d) :=
    show bracket d - 1 < bracket d by omega
  have hmin := Nat.find_min (exists_log_cube_cut d) hl
  rw [Nat.cast_sub (show 1 ≤ bracket d by omega),Nat.cast_one,sub_add_cancel] at hmin
  exact le_of_not_gt hmin

theorem log_dimension : Tendsto (fun d : ℕ => log d) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem bracket_atTop : Tendsto bracket atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro k
  filter_upwards [eventually_ge_atTop 2,log_dimension.eventually
    (eventually_ge_atTop ((k:ℝ)^3))] with d hd hx
  by_contra! h
  have hs : (bracket d:ℝ)+1 ≤ k := by exact_mod_cast (show bracket d+1 ≤ k from h)
  exact (bracket_spec hd).2.not_ge ((pow_le_pow_left₀ (by positivity) hs 3).trans hx)

theorem bracket_error :
    Tendsto (fun d : ℕ => (bracket d:ℝ)/log d) atTop (𝓝 0) := by
  have ht : Tendsto (fun d => (bracket d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp bracket_atTop
  have hu : Tendsto (fun d => ((bracket d:ℝ)^2)⁻¹) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,inv_pow,zero_pow (by decide : 2 ≠ 0)] using ht.inv_tendsto_atTop.pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with d hd
    have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d from hd)
    exact div_nonneg (by positivity) (log_pos hd').le
  · filter_upwards [eventually_ge_atTop 2,bracket_atTop.eventually (eventually_ge_atTop 1)]
      with d hd hn
    have ha : (1:ℝ) < d := by exact_mod_cast (show 1 < d from hd)
    have hp : 0 < (bracket d:ℝ) := by exact_mod_cast (show 0 < bracket d from hn)
    change (bracket d:ℝ)/log d ≤ ((bracket d:ℝ)^2)⁻¹
    rw [← one_div,div_le_div_iff₀ (log_pos ha) (by positivity)]
    linarith only [(bracket_spec hd).1]

theorem iterated_log_error :
    Tendsto (fun d : ℕ => log (log d) / log d) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_dimension

/-- A common normalization lemma, with an explicit error on each side. -/
theorem limit_of_bounds {q : ℕ → ℕ} {c L B H : ℝ}
    (hb : ∀ᶠ d : ℕ in atTop,
      (d:ℝ)*(c*log d-L*log (log d)-B) ≤ (q d:ℝ) ∧
      (q d:ℝ) ≤ c*scale d + H*d*bracket d) :
    Tendsto (fun d : ℕ => (q d:ℝ)/((d:ℝ)*log d)) atTop (𝓝 c) := by
  have hl : Tendsto (fun d : ℕ => c - L*(log (log d)/log d) - B*(log d)⁻¹)
      atTop (𝓝 c) := by
    simpa using ((tendsto_const_nhds (x := c)).sub (iterated_log_error.const_mul L)).sub
      (log_dimension.inv_tendsto_atTop.const_mul B)
  have hu : Tendsto (fun d : ℕ => c + H*((bracket d:ℝ)/log d)) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add (bracket_error.const_mul H)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 2,hb] with d hd h
    have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d from hd)
    have hp := log_pos hd'
    apply (le_div_iff₀ (scale_pos_dim hd)).mpr
    refine le_trans (le_of_eq ?_) h.1
    unfold scale
    field_simp
  · filter_upwards [eventually_ge_atTop 2,hb] with d hd h
    have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d from hd)
    have hp := log_pos hd'
    apply (div_le_iff₀ (scale_pos_dim hd)).mpr
    refine h.2.trans (le_of_eq ?_)
    unfold scale
    field_simp

theorem estimates :
    ∀ᶠ d : ℕ in atTop,
      ((d:ℝ)*(1/2*log d-2*log (log d)-14) ≤ (queries .reset d:ℝ) ∧
        (queries .reset d:ℝ) ≤ 1/2*scale d + 100000000000*d*bracket d) ∧
      ((d:ℝ)*(1/4*log d-7/4*log (log d)-22) ≤ (queries .free d:ℝ) ∧
        (queries .free d:ℝ) ≤ 1/4*scale d + 50000000002*d*bracket d) := by
  filter_upwards [eventually_ge_atTop 2,bracket_atTop.eventually
    (eventually_ge_atTop 1000000)] with d hd hn
  exact estimates_at hd hn (bracket_spec hd).1 (bracket_spec hd).2

theorem reset_limit :
    Tendsto (fun d : ℕ => (queries .reset d:ℝ) / ((d:ℝ) * log d))
      atTop (𝓝 (1/2:ℝ)) :=
  limit_of_bounds (L := 2) (B := 14) (H := 100000000000) (estimates.mono fun _ h => h.1)

theorem free_limit :
    Tendsto (fun d : ℕ => (queries .free d:ℝ) / ((d:ℝ) * log d))
      atTop (𝓝 (1/4:ℝ)) :=
  limit_of_bounds (L := 7/4) (B := 22) (H := 50000000002) (estimates.mono fun _ h => h.2)

theorem cost_ratio :
    Tendsto (fun d : ℕ => (queries .reset d:ℝ) / (queries .free d:ℝ))
      atTop (𝓝 (2:ℝ)) := by
  have hc := reset_limit.div free_limit (by norm_num)
  rw [show ((1:ℝ)/2)/(1/4) = 2 by norm_num] at hc
  apply hc.congr'
  filter_upwards [eventually_ge_atTop 2] with d hd
  exact div_div_div_cancel_right₀ (scale_pos_dim hd).ne' _ _

end Transpose
