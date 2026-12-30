module

public import Transpose.Comparison.Robin.Mean

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Mean
variable {δ u s m : ℝ}

def area (t : ℝ) := t^2 - 2/3*t^3

theorem area_eq (u s : ℝ) : massLB u s = area (1-s)-area u := by
  unfold area massLB A
  ring

theorem area_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    area x ≤ area y := by
  have h1 := h.trans hy
  have h2 := hx.trans h
  have h3 := mul_le_mul_of_nonneg_left h1 hx
  have h4 := mul_le_mul_of_nonneg_left hy h2
  have h5 := mul_le_mul_of_nonneg_left h1 h2
  have h6 := mul_le_mul_of_nonneg_left hy hx
  have h7 : 0 ≤ 3*(x+y)-2*(x^2+x*y+y^2) := by linarith
  unfold area
  linarith only [mul_nonneg (sub_nonneg.mpr h) h7]

theorem area_sub {x : ℝ} (hu : 0 < u) (hus : u ≤ s) (hs : s ≤ x) (hx : x ≤ 1/2) :
    massLB x x ≤ massLB u s := by
  rw [area_eq,area_eq]
  exact sub_le_sub (area_mono (by linarith) (by linarith) (by linarith))
    (area_mono hu.le (by linarith) (by linarith))

theorem bar_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hy' : y < 1/2) :
    (x-y^2)*(A y-x)/x ≤ (1/5)*massLB y y := by
  have ha := Apos hy (show y < 1 by linarith)
  have hp : 0 < 1+4*A y := by positivity
  have h1 := sq_nonneg (x-2*y*A y)
  have h2 := mul_nonneg ha.le (sq_nonneg (y-2*x))
  have h3 : (x-y^2)*(A y-x)/x ≤ y*(1-2*y)^2/(1+4*A y) := by
    apply (div_le_div_iff₀ hx hp).mpr
    unfold A at h1 h2 ⊢
    linarith only [h1,h2]
  apply h3.trans
  apply (div_le_iff₀ hp).mpr
  have h4 : 15*y*(1-2*y) ≤ (1+4*A y)*(1+2*A y) := by
    unfold A
    linarith only [sq_nonneg (y-3/16),sq_nonneg (y*(1-y)),sq_nonneg (y)]
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1-2*y by linarith)
  unfold massLB A at *
  linarith only [h5]

theorem bar_compare {x y t a b r : ℝ}
    (hx : 0 < x) (hxy : x < y) (hr : 0 ≤ r) (ha : 0 < a)
    (ea : a = x - r*x^2) (eb : b = y - r*y^2) :
    (y-x)/x*(x - t^2 - r/3*(2*x+y)^2) ≤ (a-t^2)*(b-a)/a := by
  have h1 : 0 < 1-r*x := by
    apply pos_of_mul_pos_right _ hx.le
    linarith
  have hy := hx.trans hxy
  have h2 : 0 ≤ (1-r*x)*(x^2+x*y+y^2)/3+y*t^2 := by positivity
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hx ha,ea,eb]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hr hx.le)
    (sub_nonneg.mpr hxy.le)) h2]

theorem rho_small (hd : 0 ≤ δ) (hu : 0 < u) (hus : u < s)
    (hs : s < 1/2) (he : R δ u < R δ s)
    (hm : massLB u s ≤ m) (ht : 0 < cost δ u s m) : ρ δ < 1/5 := by
  have hu' : u < 1 := by linarith
  have hs' : s < 1 := by linarith
  have hL := Lpos hd (hu.trans hus) hs'
  have hL' := (Lhalf hd (hu.trans hus) hs').mpr hs
  have hx := Apos (Lpos hd hu hu') (Lone hd hu hu')
  have hc := bar_compare (t := L δ s) (Rpos hd hu hu') he (rhoPos hd) hx
    (ident hd hu hu') (ident hd (hu.trans hus) hs')
  have hB := hc.trans (bar_bound hx hL hL')
  have hM := (area_sub hu hus.le (Lge hd (hu.trans hus) hs) hL'.le).trans hm
  by_contra! hh
  have hp : 0 ≤ m := by
    have hw := correction hu.le (hu.trans hus).le (by linarith) hs.le
    apply le_trans _ hm
    exact mul_nonneg (by linarith) (by linarith)
  unfold cost bracket at ht
  linarith only [hB,ht,hM,mul_le_mul_of_nonneg_right hh hp]

theorem delta_small (hd : 0 ≤ δ) (h : ρ δ < 1/5) : δ ≤ 1/8 := by
  unfold ρ at h
  rw [div_lt_iff₀ (by positivity)] at h
  by_contra! he
  nlinarith

theorem rho_lb (hd : 0 ≤ δ) (hd' : δ ≤ 1/8) : 5/3*δ ≤ ρ δ := by
  unfold ρ
  rw [le_div_iff₀ (by positivity)]
  have hn : 5/3*(1+δ)^2 ≤ 2+δ := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hn hd]
end Transpose.Robin.Mean
