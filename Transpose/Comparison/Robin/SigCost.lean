module

public import Transpose.Comparison.Robin.SigIntegral
public import Transpose.Comparison.Robin.Reduction

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig

open Mean in
theorem cost_nonpos {δ u s m : ℝ} (hd : 0 ≤ δ) (hu : 0 < u)
    (hs : 0 < s) (hus : u < 1-s) (he : R δ s ≤ R δ u)
    (hm : R δ u ^ 2 - R δ s ^ 2 ≤ m) : cost δ u s m ≤ 0 := by
  have hu1 : u < 1 := by linarith
  have hs1 : s < 1 := by linarith
  have hsu : s ≤ u := by
    by_contra! h
    have hx : 0 < R δ s - R δ u := by
      rw [Rdiff hd hu hu1 hs hs1,
        show A s - A u = (s-u)*(1-u-s) by unfold A; ring]
      exact div_pos (mul_pos (by positivity) (mul_pos (sub_pos.mpr h) (by linarith)))
        (mul_pos (Bpos hd hs hs1) (Bpos hd hu hu1))
    exact (not_lt.mpr he) (sub_pos.mp hx)
  have hl : L δ s ≤ L δ u := by
    rcases hsu.eq_or_lt with rfl|h
    · exact le_rfl
    exact (Lmono hd hs h hu1).le
  have hr : L δ u < 1-L δ s := by
    rw [← Lflip hd hs hs1]
    exact Lmono hd hu hus (by linarith)
  have hlp := Lpos hd hs hs1
  have hA : L δ s ^ 2 ≤ A (L δ u) := by
    rw [sq,A]
    exact mul_le_mul hl (by linarith) hlp.le (hlp.le.trans hl)
  have hp := Rpos hd hu hu1
  have hq := Rpos hd hs hs1
  have hm' : 0 ≤ (R δ u - R δ s) * (2*R δ u+R δ s) :=
    mul_nonneg (sub_nonneg.mpr he) (by positivity)
  have hb : 0 ≤ bracket δ u s + ρ δ * R δ u * (R δ u + R δ s) := by
    rw [ident hd hu hu1] at hA
    unfold bracket
    linarith only [hA,mul_nonneg (rhoPos hd) hm']
  have hc := mul_nonneg (sub_nonneg.mpr he) hb
  unfold cost
  rw [sub_nonpos, div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith only [hc, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (rhoPos hd)) hp.le]

theorem axis_flip (a b z : ℝ) :
    Mean.R (eps a b) (1-p (mid a b) z) = axis a b z := by
  unfold axis Mean.R B
  rw [Mean.Aflip]

def charge (a b x y : ℝ) :=
  Mean.cost (eps a b) (p (mid a b) x) (1-p (mid a b) y) (area a b x y)

theorem charge_eq (a b x y : ℝ) :
    J a b y - J a b x + 8*c a b ^ 2*g a b x * (∫ z in x..y, g a b z) =
      -(8*g a b x) * charge a b x y := by
  have hd := eps_nonneg a b
  have hu := p_pos (mid a b) x
  have hu' := p_lt (mid a b) x
  have hv := p_pos (mid a b) y
  have hv' := p_lt (mid a b) y
  have c0 := c_pos a b
  have gx := g_pos a b x
  have hr : axis a b y / axis a b x = g a b y / g a b x := by
    rw [axis_eq,axis_eq]
    field_simp
  have hh := Mean.expand hd hu hu' (sub_pos.mpr hv') (show 1-p (mid a b) y < 1 by linarith)
    (area a b x y)
  rw [Mean.Lflip hd hv hv',axis_flip] at hh
  change _ - axis a b y / axis a b x * _ - _ = charge a b x y at hh
  rw [hr] at hh
  rw [J_eq,J_eq,←hh]
  unfold axis
  rw [show 8*c a b ^ 2*g a b x * (∫ z in x..y, g a b z) =
      8*g a b x*(c a b ^ 2*(∫ z in x..y, g a b z)) by ring,mass_eq]
  field_simp
  ring

theorem on_loss {a b x y : ℝ} (hxy : x < y) (h : 0 < charge a b x y) :
    eps a b ≤ 1/8 ∧ p (mid a b) x < 1-p (mid a b) y ∧
      (1-p (mid a b) y)^2 < A (p (mid a b) x) ∧
      charge a b x y ≤ Robin.T (p (mid a b) x) (1-p (mid a b) y) -
        eps a b * κ (p (mid a b) x) (1-p (mid a b) y) := by
  have hd := eps_nonneg a b
  have hu := p_pos (mid a b) x
  have hs := sub_pos.mpr (p_lt (mid a b) y)
  have hl : p (mid a b) x < 1 - (1 - p (mid a b) y) := by
    rw [sub_sub_cancel]
    exact p_strict _ hxy
  have he : Mean.R (eps a b) (p (mid a b) x) < Mean.R (eps a b) (1-p (mid a b) y) := by
    by_contra! hf
    apply (not_le.mpr h)
    apply cost_nonpos hd hu hs hl hf
    rw [axis_flip]
    exact area_slope _ _ hxy.le
  exact Mean.reduction hd hu hs hl he (area_ge _ _ hxy.le) h

end Transpose.Robin.Sig
