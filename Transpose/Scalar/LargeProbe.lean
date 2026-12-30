module

public import Transpose.Scalar.LargePoly

@[expose] public section

/-! The fixed depth witness at midpoint sigmoid coordinate 13/20.
The second inequality is Jensen with the tangent taken at the tied-pair mass. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Transpose.Robin.Large
open Real
variable {I : Finset ℕ} {v : ℕ → ℝ} {δ u s p x w z : ℝ}

theorem proj_pos (hx : 0 < x) (hx' : x ≤ 43/50) : 0 < proj x (3/10) := by
  have hx1 : 0 < 1-x := by linarith
  unfold proj
  positivity

theorem depth0 (h : Data I v δ (left x) (left w)) (hx : 1/2 ≤ x) (hx' : x ≤ 43/50) :
    (probe0 x-cap x-1/100)*(x+3/10)/2 - δ*loss0 x ≤
    (right (3/10)-left x)*D I v δ (left x) (right (3/10)) := by
  have hx0 : 0 < x := by linarith
  have hp := proj_pos hx0 hx'
  have hr : 0 < 1-x := by linarith
  have ha : P δ (left x)/(1+proj x (3/10)) =
      2*P δ (left x)*(x+3/10)/((1+x)*(1+3/10)) := by
    unfold proj
    norm_num
    field_simp
    ring
  have hb : probe0 x-δ*((x+3/10)/(6*(1+x)*(1+3/10))) ≤
      X I v (proj x (3/10)) := by
    refine le_trans ?_ (X_simple h hp)
    rw [ha]
    unfold probe0
    field_simp
    linarith only [P_simple h.hd hx0.le (by linarith)]
  have hh : probe0 x-cap x-1/100 - δ*((x+3/10)/(6*(1+x)*(1+3/10))+e x+e (3/10)) ≤
      D I v δ (left x) (right (3/10)) := by
    unfold D
    rw [k_right]
    linarith only [hb,f_cap hx0.le hx',f_probe,
      F_diff h.hd hx0.le (by linarith) (by norm_num : (0:ℝ) ≤ 3/10) (by norm_num)]
  rw [show right (3/10) - left x = (x+3/10)/2 by unfold right left; ring]
  unfold loss0
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ x+3/10 by positivity)]

theorem support_exact (hx : 0 < x) (hx' : x ≤ 43/50) :
    slope1 x*(x*(1+x-x^2)/4+proj x (3/10)*(x^2/2)) = x^2/2 := by
  have hp := probeDen hx hx'
  unfold slope1 proj
  set val := 2*x+3/10-x^3 with hval
  set fac := x+3/10 with hfac
  have hf : 0 < fac := by unfold fac; positivity
  field_simp
  unfold val fac
  ring

theorem lower1 (h : Data I v δ (left x) (left w)) (hx : 31/50 ≤ x) (hx' : x ≤ 43/50) :
    probe1 x-δ*(slope1 x*(1-x^2)*(3*x^2-1)/2) ≤ X I v (proj x (3/10)) := by
  have hx0 : 0 < x := by linarith
  have hp := proj_pos hx0 hx'
  have ht := probeDen hx0 hx'
  have hb : 0 < slope1 x := by unfold slope1; positivity
  have hq := Q_simple h.hd h.hd' (by linarith : 1/2 ≤ x) (by linarith)
  have hqn : 0 ≤ x*(1+x-x^2)/4 := by
    have ht : 0 ≤ 1+x-x^2 := by nlinarith
    positivity
  have hb0 : 0 ≤ 2*slope1 x-(slope1 x)^2*proj x (3/10) := by
    have ha : slope1 x*proj x (3/10) ≤ 1 := by
      apply le_of_mul_le_mul_right _ (show 0 < x^2/2 by positivity)
      linarith only [support_exact hx0 hx',mul_nonneg hb.le hqn]
    nlinarith
  have hb1 : slope1 x*(x^2/2) = probe1 x := by
    unfold slope1 probe1
    rw [div_mul_eq_mul_div]
    congr 1
    ring
  have hzp : 0 ≤ 1-x^2 := by nlinarith
  have hzn : 0 ≤ 3*x^2-1 := by nlinarith
  have hδ := h.hd
  have ht0 : 0 ≤ δ*(1-x^2)*(3*x^2-1)*slope1 x^2*proj x (3/10) := by positivity
  refine le_trans ?_ (Jensen h (b := slope1 x) hp)
  linarith only [ht0,hb1,mul_le_mul_of_nonneg_left hq (sq_nonneg (slope1 x)),
    mul_le_mul_of_nonneg_left (P_sharp h.hd hx (by linarith)) hb0,
    congrArg (fun y => slope1 x*y) (support_exact hx0 hx')]

theorem depth1 (h : Data I v δ (left x) (left w)) (hx : 31/50 ≤ x) (hx' : x ≤ 43/50) :
    (probe1 x-cap x-1/100)*(x+3/10)/2 - δ*loss1 x ≤
    (right (3/10)-left x)*D I v δ (left x) (right (3/10)) := by
  have hx0 : 0 < x := by linarith
  have hh : probe1 x-cap x-1/100 - δ*(slope1 x*(1-x^2)*(3*x^2-1)/2+e x+e (3/10)) ≤
      D I v δ (left x) (right (3/10)) := by
    unfold D
    rw [k_right]
    linarith only [lower1 h hx hx',f_cap hx0.le hx',f_probe,
      F_diff h.hd hx0.le (by linarith) (by norm_num : (0:ℝ) ≤ 3/10) (by norm_num)]
  rw [show right (3/10) - left x = (x+3/10)/2 by unfold right left; ring]
  unfold loss1
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ x+3/10 by positivity)]

end Transpose.Robin.Large
