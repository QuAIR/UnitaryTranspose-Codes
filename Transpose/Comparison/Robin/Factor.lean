module

public import Transpose.Comparison.Robin.Mean

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Mean

theorem factor {x y : ℝ} (hx : 0 < x) (a b r m : ℝ) (ha : A a = x-r*x^2)
    (hb : A b = y-r*y^2) :
    ((1-a)^2 + r*x^2/3) - y/x*(b^2+r*y^2/3) - (1-b-a+r*m) =
    (y-x)/x*(x-b^2-r/3*(2*x+y)^2)-r*m := by
  unfold A at ha hb
  field_simp
  linarith only [congrArg (fun z => z*x) ha,congrArg (fun z => z*x) hb]

theorem expand {δ u s : ℝ} (hd : 0 ≤ δ) (hu : 0 < u) (hu' : u < 1)
    (hs : 0 < s) (hs' : s < 1) (m : ℝ) :
    ((1-L δ u)^2 + ρ δ*(R δ u)^2/3) -
    R δ s/R δ u*((L δ s)^2+ρ δ*(R δ s)^2/3) -
    (1-L δ s-L δ u+ρ δ*m) = cost δ u s m :=
  factor (Rpos hd hu hu') _ _ _ _ (ident hd hu hu') (ident hd hs hs')

theorem first_half {δ u s m : ℝ} (hd : 0 ≤ δ) (hu : 0 < u)
    (hs : 0 < s) (h : u < 1-s) (hm : 0 ≤ m)
    (he : R δ u < R δ s) (ht : 0 < cost δ u s m) :
    u < s ∧ s < 1/2 ∧ 0 < bracket δ u s := by
  have hu' : u < 1 := by linarith
  have hs' : s < 1 := by linarith
  have hb : 0 < bracket δ u s := by
    unfold cost at ht
    have ha := mul_nonneg (rhoPos hd) hm
    exact pos_of_mul_pos_right (by linarith : 0 < (R δ s - R δ u)/R δ u * bracket δ u s)
      (div_nonneg (sub_nonneg.mpr he.le) (Rpos hd hu hu').le)
  have hus : u < s := by
    have hdif := sub_pos.mpr he
    rw [Rdiff hd hu hu' hs hs'] at hdif
    rw [lt_div_iff₀ (mul_pos (Bpos hd hs hs') (Bpos hd hu hu')),zero_mul] at hdif
    have ha := pos_of_mul_pos_right hdif (by positivity)
    rw [show A s - A u = (s-u)*(1-u-s) by unfold A;ring] at ha
    exact sub_pos.mp (pos_of_mul_pos_left ha (by linarith))
  refine ⟨hus,(Lhalf hd hs hs').mp ?_,hb⟩
  have hx := Rpos hd hu hu'
  have hl := pow_le_pow_left₀ (show 0 ≤ 3*R δ u by positivity)
    (show 3*R δ u ≤ 2*R δ u + R δ s by linarith) 2
  have hg : (L δ s)^2 < 1/4 := by
    unfold bracket at hb
    linarith only [hb, mul_le_mul_of_nonneg_left hl (rhoPos hd),
      mul_nonneg (rhoPos hd) (sq_nonneg (R δ u)),ident hd hu hu',Ale (L δ u)]
  nlinarith [sq_nonneg (L δ s-1/2)]
end Transpose.Robin.Mean
