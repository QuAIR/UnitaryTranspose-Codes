module

public import Transpose.Comparison.Weak.Toll

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

theorem K_neg (t : ℝ) : K (-t) = -K t := by
  simp [K,neg_div]

theorem K_sq (t : ℝ) : K t ^ 2 = exp t + exp (-t) - 2 := by
  have ha : exp (t/2)*exp (t/2) = exp t := by rw [← exp_add,add_halves]
  have hb : exp (-(t/2))*exp (-(t/2)) = exp (-t) := by
    rw [← exp_add,← neg_add,add_halves]
  have hc : exp (t/2)*exp (-(t/2)) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  unfold K
  linarith only [ha,hb,hc]

theorem K_cubic (hu : 0 ≤ u) :
    u/2 + u^3/48 + u^5/3840 ≤ K u := by
  have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ u/2 by linarith) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at hs
  have ht := Real.exp_le_one_iff.mpr (show -(u/2) ≤ 0 by linarith)
  unfold K
  linarith only [hs,ht,sq_nonneg u,show 0 ≤ u^4 by positivity]

theorem K_le (hu : 0 ≤ u) : u ≤ 2*K u := by
  linarith only [K_cubic hu,show 0 ≤ u^3 by positivity,show 0 ≤ u^5 by positivity]

theorem K_nonneg (hu : 0 ≤ u) : 0 ≤ K u := by linarith only [hu,K_le hu]

theorem exp_half (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hx : u ≤ δ) : exp (u/2) ≤ 1+δ := by
  have hh : δ/2 < 1 := by linarith
  refine (exp_le_exp.mpr (div_le_div_of_nonneg_right hx (by norm_num : (0:ℝ) ≤ 2))).trans
    ((Real.exp_bound_div_one_sub_of_interval (by positivity) hh).trans ?_)
  rw [div_le_iff₀ (by linarith : 0 < 1-δ/2)]
  nlinarith

theorem K_small (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hx : |u| ≤ δ) : |K u| ≤ 2*δ := by
  have hp := exp_half hd hd' (abs_le.mp hx).2
  have hn := exp_half hd hd' (show -u ≤ δ by linarith [(abs_le.mp hx).1])
  rw [neg_div] at hn
  unfold K
  rw [abs_le]
  constructor <;> linarith only [hp,hn,Real.add_one_le_exp (u/2),
    Real.add_one_le_exp (-(u/2)),hd,(abs_le.mp hx).1,(abs_le.mp hx).2]

theorem K_delta (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hx : |u| ≤ δ) (ht : 0 ≤ a) :
    |K (u+a)-K u| ≤ (1+δ)*K a := by
  have hp := exp_half hd hd' (abs_le.mp hx).2
  have hn := exp_half hd hd' (show -u ≤ δ by linarith [(abs_le.mp hx).1])
  rw [neg_div] at hn
  have ha := Real.one_le_exp_iff.mpr (show 0 ≤ a/2 by linarith)
  have hb := Real.exp_le_one_iff.mpr (show -(a/2) ≤ 0 by linarith)
  have he : K (u+a)-K u =
      exp (u/2)*(exp (a/2)-1)+exp (-(u/2))*(1-exp (-(a/2))) := by
    unfold K
    rw [add_div,neg_add,exp_add,exp_add]
    ring
  rw [he,abs_of_nonneg (add_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.mpr ha))
    (mul_nonneg (exp_pos _).le (sub_nonneg.mpr hb)))]
  unfold K
  linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hb)]

theorem K_product (hd : 0 ≤ δ) (hd' : δ ≤ 1) (ht : 0 ≤ a) (hx : |u| ≤ δ)
    {w y z L : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (hl : 1 ≤ L)
    (hy : |w-y| ≤ L*δ) (hz : |w-z| ≤ L*a) :
    |K (u+a)*w - K u*z| ≤ K a*(y+7*L*δ) := by
  have hk := K_nonneg ht
  have hp : 0 ≤ L := by linarith
  rw [show K (u+a)*w-K u*z = (K (u+a)-K u)*w+K u*(w-z) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hw,abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (K_delta hd hd' hx ht) hw)
    (mul_le_mul (K_small hd hd' hx) hz (abs_nonneg _) (by positivity))).trans ?_
  have hh : w+δ*w ≤ y+2*L*δ := by
    linarith only [(abs_le.mp hy).2,mul_le_mul_of_nonneg_right hw' hd,
      mul_le_mul_of_nonneg_right hl hd]
  linarith only [mul_le_mul_of_nonneg_left hh hk,
    mul_le_mul_of_nonneg_left (K_le ht) (show 0 ≤ δ*L by positivity),
    show 0 ≤ K a*L*δ by positivity]

end Transpose.Weak
