module

public import Transpose.Lower.Free.SmoothSize

@[expose] public section

/-! Rounding a smooth test to a finite one-cell inequality. Both derivative
weights are enlarged by the same uniform amount before charging the credit. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells.LowFree
open Real Finset
variable {c : ℝ} {S : Smooth c} {d q m i j : ℕ} {h : Columns}

namespace Round
variable {a b e w z t A B D L x y u v g : ℝ}

structure Approx (e t T a w : ℝ) : Prop where
  low : a*w+13*e*(w+t) ≤ T
  high : T ≤ a*w+19*e*(w+t)

theorem approx (he : 0 ≤ e) (he' : e ≤ 1/64) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hD : 0 ≤ D) (hL : 0 < L) (hd : 4*D ≤ e*L)
    (hw : 0 ≤ w) (hw' : w ≤ 1/L) (ht' : t ≤ 1/L) (hu : 0 ≤ u) (hu' : |u-w| ≤ e*(w+t))
    (hstep : |x-a*u| ≤ D*u^2) :
    Approx e t (x+16*e*(u+t)) a w := by
  have hu₀ := (abs_le.mp hu').2
  have hδ : u ≤ 2*(w+t) := by
    linarith only [hu₀,ht,mul_le_mul_of_nonneg_right
      (show e ≤ 1 by linarith) (show 0 ≤ w+t by positivity)]
  have hδ' : D*u^2 ≤ e*(w+t) := by
    have h₀ : D*u ≤ e/2 := by
      have h₁ : u ≤ 2/L := by
        have hg := mul_le_mul_of_nonneg_right (show e ≤ 1/2 by linarith)
          (show 0 ≤ w+t by positivity)
        rw [show 2/L = 2*(1/L) by ring]
        linarith only [hu₀,hg,ht',hw']

      refine (mul_le_mul_of_nonneg_left h₁ hD).trans ?_
      rw [← mul_div_assoc,div_le_iff₀ hL]
      linarith
    linarith only [mul_le_mul_of_nonneg_right h₀ hu,
      mul_le_mul_of_nonneg_left hδ he]
  have ha₀ : |(a+16*e)*(u-w)| ≤ 2*(e*(w+t)) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ a+16*e)]
    exact mul_le_mul (by linarith) hu' (abs_nonneg _) (by norm_num)
  have h₁ := abs_le.mp (hstep.trans hδ')
  have h₂ := abs_le.mp ha₀
  constructor <;> linarith

theorem Approx.upper (H : Approx e t A a w) (he : e ≤ 1/64) (ht : 0 ≤ t)
    (ha : a ≤ 1) (hw : 0 ≤ w) : A ≤ 2*(w+t) := by
  linarith only [H.high,ht,hw,mul_le_mul_of_nonneg_right ha hw,
    mul_le_mul_of_nonneg_right he (show 0 ≤ w+t by positivity)]

private theorem compare (H : Approx e t A a w) (I : Approx e t B b z)
    (he : 0 ≤ e) (he' : e ≤ 1/64) (ht : 0 ≤ t)
    (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hw : 0 ≤ w) (_hz : 0 ≤ z) (hg : 1 ≤ g)
    (hr : max w z ≤ (1+e*g)*min w z)
    (hc : a-b ≤ e*g) : A-B ≤ 2*g*(6*e)*max (w+t) (z+t) := by
  have hg₀ : 0 ≤ g := by linarith
  have ht₀ : w ≤ max w z + t := by linarith [le_max_left w z]
  have hn : 0 ≤ max w z + t := hw.trans ht₀
  have ha : (a-b)*w ≤ e*g*(max w z+t) :=
    mul_le_mul hc ht₀ hw (by positivity)
  have hm : w-z ≤ e*g*(max w z+t) := by
    have h₀ : min w z ≤ max w z + t := (min_le_left _ _).trans ht₀
    linarith only [hr,min_le_right w z,le_max_left w z,
      mul_le_mul_of_nonneg_left h₀ (show 0 ≤ e*g by positivity)]
  have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ b+13*e by positivity)
  have hi := mul_le_mul_of_nonneg_right (show b+13*e ≤ 2 by linarith)
    (show 0 ≤ e*g*(max w z+t) by positivity)
  have hj := mul_le_mul_of_nonneg_left (le_max_left w z) he
  have hk := mul_le_mul_of_nonneg_left hg (show 0 ≤ e*(max w z+t) by positivity)
  rw [max_add_add_right]
  linarith only [H.high,I.low,ha,hh,hi,hj,hk,show 0 ≤ e*g*(max w z+t) by positivity]

theorem pair (H : Approx e t (x-u) a w) (I : Approx e t (y-v) b z)
    (he : 0 ≤ e) (he' : e ≤ 1/64) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hg : 1 ≤ g)
    (hr : max w z ≤ (1+e*g)*min w z)
    (hc : |a-b| ≤ e*g) (hs : (y-x)^2 ≤ g^2*((a*w)*(b*z))) :
    PairBound g x y u v := by
  have hg₀ : 0 ≤ g := by linarith
  refine PairBound.of_regular (mul_nonneg ha hw) (mul_nonneg hb hz)
    (add_nonneg hw ht) (add_nonneg hz ht) (by positivity : 0 ≤ 6*e) hg₀ ?_ ?_ hs ?_
    (H.upper he' ht ha' hw) (I.upper he' ht hb' hz) ?_
  · linarith only [H.low,show 0 ≤ e*(w+t) by positivity]
  · linarith only [I.low,show 0 ≤ e*(z+t) by positivity]
  · rw [max_add_add_right,min_add_add_right]
    have hn := le_min hw hz
    linarith only [hr,show 0 ≤ e*g*(min w z) by positivity,
      show 0 ≤ e*g*t by positivity]
  · apply abs_sub_le_iff.mpr
    refine ⟨compare H I he he' ht hb hb' hw hz hg hr (abs_sub_le_iff.mp hc).1,?_⟩
    rw [max_comm]
    exact compare I H he he' ht ha ha' hz hw hg (by rwa [max_comm,min_comm])
      (abs_sub_le_iff.mp hc).2

end Round
end Transpose.Cells.LowFree
