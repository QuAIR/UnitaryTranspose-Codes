module

public import Transpose.Lower.Reset.SmoothPos

@[expose] public section

/-! Uniform scalar estimates for transferring a smooth comparison to
the band. The constants are independent of the diagram and dimension. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.LowReset

structure Budget (D L ε : ℝ) : Prop where
  one : 1 ≤ D
  pos : 0 < ε
  small : ε ≤ 1/8
  large : 64*D ≤ ε*L

namespace Budget
variable {D L ε a b x y g t w z u : ℝ}

theorem two (h : Budget D L ε) : 2 ≤ L := by
  apply (mul_le_mul_iff_right₀ h.pos).mp
  linarith only [h.small,h.one,h.large]

theorem pad (h : Budget D L ε) : 1 ≤ ε/4*L := by
  linarith only [h.large,h.one]

theorem derivative (h : Budget D L ε) (hg : 0 ≤ g) (ht : L*t ≤ 2*g)
    (hab : |a-b| ≤ D*t) : |a-b| ≤ ε/4 * g := by
  have hl : 0 < L := by linarith only [h.two]
  have hd : 0 ≤ D := by linarith only [h.one]
  apply (mul_le_mul_iff_right₀ hl).mp
  linarith only [mul_le_mul_of_nonneg_left hab hl.le,mul_le_mul_of_nonneg_left ht hd,
    mul_le_mul_of_nonneg_right h.large hg,mul_nonneg hd hg]

theorem error (h : Budget D L ε) (hw : 0 ≤ w) (hlw : L*w ≤ 2)
    (hu : 0 ≤ u) (her : L*|u-w| ≤ 2*w)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : |x-a*u| ≤ D*u^2) :
    |x + 3*ε*u - (a+3*ε)*w| ≤ ε/4*w := by
  have hl : 0 < L := by linarith only [h.two]
  have hd : 0 ≤ D := by linarith only [h.one]
  have hu' : u ≤ 2*w := by
    linarith only [mul_le_mul_of_nonneg_right h.two (abs_nonneg (u-w)),her,le_abs_self (u-w)]
  have hl' : L*u ≤ 4 := by linarith only [hlw,mul_le_mul_of_nonneg_left hu' hl.le]
  have ha₀ : |(a+3*ε)*(u-w)| ≤ 2*|u-w| := by
    rw [abs_mul,abs_of_nonneg (by linarith only [ha,h.pos] : 0 ≤ a+3*ε)]
    exact mul_le_mul_of_nonneg_right (by linarith only [ha',h.small]) (abs_nonneg _)
  rw [show x + 3*ε*u - (a+3*ε)*w = x-a*u+(a+3*ε)*(u-w) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hx ha₀).trans ?_)
  apply (mul_le_mul_iff_right₀ hl).mp
  have h₀ : L*u^2 ≤ 8*w := by
    linarith only [mul_le_mul_of_nonneg_right hl' hu, hu']
  linarith only [mul_le_mul_of_nonneg_left h₀ hd, her, mul_le_mul_of_nonneg_right h.large hw,
    mul_le_mul_of_nonneg_right h.one hw,hw]

theorem bounds (h : Budget D L ε) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (he : |x-(a+3*ε)*w| ≤ ε/4*w) :
    0 ≤ x ∧ (a+2*ε)*w ≤ x ∧ x ≤ 2*w := by
  have h₀ := (abs_le.mp he)
  have h₁ := mul_nonneg h.pos.le hw
  have h₂ := mul_le_mul_of_nonneg_right h.small hw
  constructor
  · linarith only [h₀.1,h₁,mul_nonneg ha hw]
  exact ⟨by linarith only [h₀.1,h₁], by linarith only [h₀.2,h₂,mul_le_mul_of_nonneg_right ha' hw,hw]⟩

theorem diff (h : Budget D L ε) (hw : 0 ≤ w) (_hz : 0 ≤ z) (hg : 1 ≤ g)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hc : |a-b| ≤ ε/4 * g)
    (hr : max w z ≤ (1+ε/4*g)*min w z)
    (hx : |x-(a+3*ε)*w| ≤ ε/4*w) (hy : |y-(b+3*ε)*z| ≤ ε/4*z) :
    |x-y| ≤ 2*g*ε*max w z := by
  have he := h.pos.le
  have hg₀ : 0 ≤ g := by linarith
  have hm : 0 ≤ max w z := hw.trans (le_max_left _ _)
  have ht : |w-z| ≤ ε/4*g*max w z := by
    have hu := mul_le_mul_of_nonneg_left (show min w z ≤ max w z from min_le_max)
      (show 0 ≤ ε/4*g by positivity)
    rcases le_total w z with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      rw [max_eq_right h,min_eq_left h] at hr hu
      rw [max_eq_right h]
      linarith only [hr,hu]
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    rw [max_eq_left h,min_eq_right h] at hr hu
    rw [max_eq_left h]
    linarith only [hr,hu]
  have ht' : |(b+3*ε)*(w-z)| ≤ 2*(ε/4*g*max w z) := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ b+3*ε)]
    exact mul_le_mul (by linarith only [hb',h.small]) ht (abs_nonneg _) (by norm_num)
  have hc' : |(a-b)*w| ≤ ε/4*g*max w z := by
    rw [abs_mul,abs_of_nonneg hw]
    exact mul_le_mul hc (le_max_left _ _) hw (by positivity)
  have hu : ε/4*max w z ≤ ε/4*g*max w z := by
    linarith only [mul_le_mul_of_nonneg_left hg (mul_nonneg he hm)]
  have hx' := hx.trans (mul_le_mul_of_nonneg_left (le_max_left w z) (show 0 ≤ ε/4 by positivity))
  have hy' := hy.trans (mul_le_mul_of_nonneg_left (le_max_right w z) (show 0 ≤ ε/4 by positivity))
  rw [abs_le] at ht' hc' hx' hy' ⊢
  constructor <;> linarith only [ht'.1,ht'.2,hc'.1,hc'.2,hx'.1,hx'.2,hy'.1,hy'.2,hu,
    mul_nonneg he hm]

end Budget
end Transpose.LowReset
