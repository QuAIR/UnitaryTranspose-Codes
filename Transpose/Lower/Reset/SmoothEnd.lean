module

public import Transpose.Lower.Reset.SmoothBand

@[expose] public section

/-! A logarithmic power of padding controls the regularity costs.
At each endpoint the total scalar correction is at most twelve. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.LowReset
open Cells Real Finset Filter

variable {d k i : ℕ} {L c : ℝ} {h : Columns}

theorem smooth_budget (S : Smooth c) (hl : 4 ≤ log d)
    (hc : 64*S.C*2^S.A ≤ log d) (hk : (k:ℝ) ≤ 1 + log d) :
    Budget (cost S k) ((log d)^(S.A+3)) (1/(log d)^2) := by
  have hp : 0 < log d := by linarith
  have hC : 0 ≤ S.C := by linarith only [S.Cge]
  constructor
  · exact one_le_mul_of_one_le_of_one_le S.Cge (one_le_pow₀ (by simp))
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hk' : (k:ℝ)+1 ≤ 2*log d := by linarith
  have h₀ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hk' S.A) (show 0 ≤ 64*S.C by positivity)
  rw [mul_pow] at h₀
  have h₁ := mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le S.A)
  have he : 1 / (log d)^2 * (log d)^(S.A+3) = log d * (log d)^S.A := by
    rw [pow_add]
    field_simp
  rw [he]
  unfold cost
  linarith only [h₀,h₁]

private theorem log_ratio (hd : 1 ≤ (d:ℝ)) (hl : 4 ≤ log d)
    {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hu : x ≤ y + 2*d) :
    log x - log y ≤ 2*log d := by
  have hd' : 0 < (d:ℝ) := by linarith
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have h₀ : x/y ≤ 3*d := by
    rw [div_le_iff₀ hy']
    nlinarith
  rw [← log_div hx'.ne' hy'.ne']
  refine (log_le_log (div_pos hx' hy') h₀).trans ?_
  rw [log_mul (by norm_num) hd'.ne']
  linarith only [hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

theorem pos_absolute (hd : 1 ≤ (d:ℝ)) (hl : 4 ≤ log d)
    (hk : (k:ℝ) ≤ 1 + log d) (hL : 1 ≤ L) (hh : h i ≤ d) (hi : i ≤ k) :
    |pos d k L h i| ≤ 2*log d := by
  have hi' : (i:ℝ) ≤ k := by exact_mod_cast hi
  have hh' : (h i:ℝ) ≤ d := by exact_mod_cast hh
  have hk' : (k:ℝ) ≤ d := by
    linarith only [hk,log_le_sub_one_of_pos (show 0 < (d:ℝ) by linarith)]
  have hx : 1 ≤ left d L h i := by unfold left ct; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hy := hL.trans (right_ge hi h L)
  rw [pos,log_div (by linarith) (by linarith),abs_le]
  have h₁ : right k L h i ≤ left d L h i + 2*d := by
    unfold left right ct
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have h₂ : left d L h i ≤ right k L h i + 2*d := by
    unfold left right ct
    linarith [Nat.cast_nonneg (α := ℝ) (h i)]
  exact ⟨by linarith only [log_ratio hd hl hy hx h₁],log_ratio hd hl hx hy h₂⟩

theorem total_charge (hd : 1 ≤ (d:ℝ)) (hl : 4 ≤ log d)
    (hk : (k:ℝ) ≤ 1 + log d) (hL : 1 ≤ L) (hh : ∀ i, h i ≤ d) :
    |3*(1/(log d)^2)*(∑ i ∈ range (k+1), pos d k L h i)| ≤ 12 := by
  have hp : 0 < log d := by linarith
  have hs : |∑ i ∈ range (k+1), pos d k L h i| ≤ 4*(log d)^2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (s := range (k+1)) (fun i hi =>
      pos_absolute hd hl hk hL (hh i) (Nat.le_of_lt_succ (mem_range.mp hi)))).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right
      (show (k:ℝ)+1 ≤ 2*log d by linarith) hp.le]
  rw [abs_mul,abs_of_pos (by positivity : 0 < 3*(1/(log d)^2))]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans (le_of_eq ?_)
  field_simp
  norm_num

theorem smooth_endpoints (S : Smooth c) : BandEndpoints (S.A+3) 12 (c-4) := by
  have ht : Tendsto (fun d : ℕ => log d) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ), ht.eventually (eventually_ge_atTop (4:ℝ)),
    ht.eventually (eventually_ge_atTop (64*S.C*2^S.A)), eventually_ge_atTop (2:ℕ)]
    with d hd hl hc hd₂ q k _ hq hk he
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hk' := k_le hd₂ hq he
  have hb := smooth_budget S hl hc hk'
  let L := (log d)^(S.A+3)
  have hL : 1 ≤ L := one_le_pow₀ (by linarith)
  refine ⟨test S d k L (1/(log d)^2),test_band S hb _ _,?_,?_⟩
  · have hs : ∀ i, seed d i ≤ d := by intro i; unfold seed; split <;> omega
    exact add_le_add (S.high _ (Nat.zero_le k)) (le_of_abs_le (total_charge hd' hl hk' hL hs))
  have hr : ∀ i, rect d k i ≤ d := by intro i; unfold rect; split <;> omega
  have h₁ := S.low (pos d k L (rect d k)) (le_refl k)
  have h₂ := (abs_le.mp (total_charge hd' hl hk' hL hr)).1
  unfold test
  dsimp [L] at *
  linarith only [h₁,h₂]

end Transpose.LowReset
