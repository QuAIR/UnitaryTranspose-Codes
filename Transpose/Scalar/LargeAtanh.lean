module

public import Transpose.Scalar.LargeCoord
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! A rational upper bound for atanh(x) - x on the interval used by the endpoint proof. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Transpose.Robin.Large
open Real
variable {I : Finset ℕ} {v : ℕ → ℝ} {δ u s p x w z : ℝ}

def den (x : ℝ) := 40-50*x^2+13*x^4
def num (x : ℝ) := x^3*(280-182*x^2+x^4)
def cap (x : ℝ) := num x/(21*den x)
def rough (x : ℝ) := (5-2*x^2)/(15*(1-x^2))

theorem den_pos (hx : 0 ≤ x) (h1 : x ≤ 43/50) : 0 < den x := by
  unfold den
  nlinarith [sq_nonneg (x^2)]

theorem deriv_f (hx : 0 ≤ x) (h1 : x ≤ 43/50) :
    HasDerivAt f (x^2/(1-x^2)) x := by
  have h2 : 0 < 1 - x := by linarith
  have h3 : 0 < 1+x := by positivity
  have h4 : 0 < 1-x^2 := by nlinarith
  have ha := (hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id' x)
  have hb := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)
  have hd := (ha.div hb h2.ne').log (show (1+x)/(1-x) ≠ 0 by positivity)
  unfold f
  convert (hd.div_const 2).sub (hasDerivAt_id' x) using 1
  norm_num [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  field_simp
  ring

theorem deriv_cap (hx : 0 ≤ x) (h1 : x ≤ 43/50) :
    HasDerivAt (fun y => cap y - f y)
      (x^8*(248-298*x^2-13*x^4)/(7*(1-x^2)*(den x)^2)) x := by
  have hi := hasDerivAt_id' x
  have h2 := hi.pow 2
  have h3 := hi.pow 3
  have h4 := hi.pow 4
  have hp : 0 < 1-x^2 := by nlinarith
  have hd := den_pos hx h1
  have hd2 : (21:ℝ)*den x ≠ 0 := by positivity
  have hn := h3.mul (((hasDerivAt_const x (280:ℝ)).sub (h2.const_mul 182)).add h4)
  have hdv := (((hasDerivAt_const x (40:ℝ)).sub (h2.const_mul 50)).add
    (h4.const_mul 13)).const_mul 21
  unfold cap num den at *
  have hh : 0 < 40-x^2*50+x^4*13 := by linarith only [hd]
  have ha : 0 < 40-x^2*50+13*x^4 := by linarith only [hd]
  have hb : 0 < 40-50*x^2+x^4*13 := by linarith only [hd]
  convert (hn.div hdv hd2).sub (deriv_f hx h1) using 1
  norm_num [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  field_simp
  ring

theorem f_cap (hx : 0 ≤ x) (h1 : x ≤ 43/50) : f x ≤ cap x := by
  let g := fun y => cap y - f y
  have hd : ∀ y ∈ Set.Icc (0:ℝ) (43/50), DifferentiableAt ℝ g y :=
    fun _ hy => (deriv_cap hy.1 hy.2).differentiableAt
  have hm : MonotoneOn g (Set.Icc (0:ℝ) (43/50)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) (43/50))
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableWithinAt)
    intro y hy
    have hg := interior_subset hy
    obtain ⟨hy0,hy1⟩ := (show 0 ≤ y ∧ y ≤ 43/50 from hg)
    have h2 : y^2 ≤ (43/50:ℝ)^2 := by nlinarith
    have h4 := pow_le_pow_left₀ (sq_nonneg y) h2 2
    have ha : 0 ≤ 248-298*y^2-13*y^4 := by linarith
    have hb : 0 ≤ 1-y^2 := by linarith
    rw [(deriv_cap hy0 hy1).deriv]
    positivity
  have h0 : g 0 = 0 := by simp [g,cap,num,f]
  have ht := hm (show (0:ℝ) ∈ Set.Icc 0 (43/50) by norm_num)
    (show x ∈ Set.Icc (0:ℝ) (43/50) from ⟨hx,h1⟩) hx
  exact sub_nonneg.mp (h0.symm.le.trans ht)

theorem f_rough (hw : 0 ≤ w) (hw' : w ≤ x) (hx : x ≤ 43/50) :
    f w ≤ w^3 * rough x := by
  have hw1 := hw'.trans hx
  have hd := den_pos hw hw1
  have h1 : 0 < 1-w^2 := by nlinarith
  have h2 : 0 < 1-x^2 := by nlinarith
  refine (f_cap hw hw1).trans (le_trans (b := w^3 * rough w) ?_ ?_)
  · unfold cap num rough
    field_simp
    unfold den
    linarith only [mul_nonneg (pow_nonneg hw 7) (show 0 ≤ 720-531*w^2 by linarith)]
  · apply mul_le_mul_of_nonneg_left _ (pow_nonneg hw 3)
    unfold rough
    field_simp
    nlinarith

theorem cap_probe : cap (3/10) < 1/100 := by
  norm_num [cap,num,den]

theorem f_probe : f (3/10) ≤ 1/100 :=
  (f_cap (by norm_num : (0:ℝ) ≤ 3/10) (by norm_num)).trans cap_probe.le

end Transpose.Robin.Large
