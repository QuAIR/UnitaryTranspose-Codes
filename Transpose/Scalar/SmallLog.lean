module

public import Transpose.Scalar.Data
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Small
open Real
variable {δ p : ℝ}

theorem log_two : log 2 ≤ 7/10 := by
  have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 7/10) 5
  norm_num [Finset.sum_range_succ,Nat.factorial_succ] at h
  exact (log_le_iff_le_exp (by norm_num)).mpr (by linarith)

theorem perturb (hd : 0 ≤ δ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hc : |(1-2*p)*(2*A p)| ≤ 1/4) :
    |F δ p - ((1/2)*log (p/(1-p)) + (1-2*p))| ≤ δ/4 := by
  unfold F
  have hh := mul_nonneg hp (sub_nonneg.mpr hp')
  have hb : 1 ≤ B δ p := by unfold B A;linarith [mul_nonneg hd hh]
  have hb' : 0 < B δ p := by linarith
  rw [add_sub_add_left_eq_sub,abs_le]
  obtain ⟨h1,h2⟩ := abs_le.mp hc
  have g1 := mul_le_mul_of_nonneg_right h1 hd
  have g2 := mul_le_mul_of_nonneg_right h2 hd
  have g3 := mul_le_mul_of_nonneg_right hb hd
  unfold B at g3
  rw [le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hb',div_le_iff₀ hb']
  unfold B
  constructor <;> linarith only [g1,g2,g3]

theorem log_at (p : ℝ) (n : ℕ) (he : p/(1-p) = (2^n:ℝ)⁻¹) :
    log (p/(1-p)) = -(n:ℝ)*log 2 := by
  rw [he,log_inv,log_pow,neg_mul]

theorem weighted (hd : 0 ≤ δ) :
    -4*F δ (1/33)+85*F δ (1/9)-357*F δ (1/3)+340*F δ (2/3)-64*F δ (8/9)
      ≤ -25+220*δ := by
  have h1 := abs_le.mp (perturb hd (p := 1/33) (by norm_num) (by norm_num) (by norm_num [A]))
  have h2 := abs_le.mp (perturb hd (p := 1/9) (by norm_num) (by norm_num) (by norm_num [A]))
  have h3 := abs_le.mp (perturb hd (p := 1/3) (by norm_num) (by norm_num) (by norm_num [A]))
  have h4 := abs_le.mp (perturb hd (p := 2/3) (by norm_num) (by norm_num) (by norm_num [A]))
  have h5 := abs_le.mp (perturb hd (p := 8/9) (by norm_num) (by norm_num) (by norm_num [A]))
  rw [log_at (1/33) 5 (by norm_num)] at h1
  rw [log_at (1/9) 3 (by norm_num)] at h2
  rw [log_at (1/3) 1 (by norm_num)] at h3
  rw [show (2/3:ℝ)/(1-2/3) = 2 by norm_num] at h4
  rw [show (8/9:ℝ)/(1-8/9) = 2^3 by norm_num,log_pow] at h5
  push_cast at h1 h2 h3 h5
  linarith only [h1.1,h2.2,h3.1,h4.2,h5.1,log_two,hd]

end Transpose.Robin.Small
