module

public import Transpose.Comparison.Robin.SigMoment

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig
open Real

variable {n i j : ℕ} {r : Marks} {x y : ℝ}

theorem odds (a z : ℝ) : p a z / (1-p a z) = exp ((z-a)/2) := by
  rw [p, show (z-a)/2 = -((a-z)/2) by ring, exp_neg]
  rw [div_eq_iff (show 1 - 1/(1+exp ((a-z)/2)) ≠ 0 from (sub_pos.mpr (p_lt a z)).ne')]
  field_simp
  ring

theorem k_eq (a : ℝ) (hxy : x < y) :
    k (p a x) (p a y) = 1 / (exp ((y-x)/2)-1) := by
  have he : exp ((y-x)/2) = (p a y/(1-p a y)) / (p a x/(1-p a x)) := by
    rw [odds,odds,←exp_sub];congr 1;ring
  have hn : 0 < exp ((y-x)/2)-1 :=
    sub_pos.mpr (one_lt_exp_iff.mpr (by linarith))
  have hp := sub_pos.mpr (p_strict a hxy)
  have hu := p_pos a x
  have hx := sub_pos.mpr (p_lt a x)
  have hy := sub_pos.mpr (p_lt a y)
  rw [k,div_eq_div_iff hp.ne' hn.ne',he]
  field_simp
  ring

theorem p_sub (a b : ℝ) (hxy : x < y) :
    A (p a x) / (p a x + k (p b x) (p b y)) = p a y - p a x := by
  rw [k_eq b hxy,← k_eq a hxy]
  have hp := sub_pos.mpr (p_strict a hxy)
  have hu := p_pos a x
  have hy := sub_pos.mpr (p_lt a y)
  rw [A,k]
  field_simp
  ring

theorem F_eq (a b z : ℝ) :
    F (eps a b) (p (mid a b) z) = (z-mid a b)/4 + 1 - (p a z+p b z) := by
  have hz := Mean.Bpos (eps_nonneg a b) (p_pos (mid a b) z) (p_lt _ _)
  have ha := p_mean a b z
  rw [F,odds,Real.log_exp, show p a z + p b z =
    2*L (eps a b) (p (mid a b) z) by linarith only [ha], L]
  field_simp
  unfold B
  ring

theorem depth_eq (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) (hxy : x < y) :
    D (spectators n i j) (values r x) (eps (r i) (r j))
      (p (mid (r i) (r j)) x) (p (mid (r i) (r j)) y) =
      (h n r x - h n r y)/4 := by
  have h₁ := split hi hj hij (fun k => p (r k) x)
  have h₂ := split hi hj hij (fun k => p (r k) y)
  rw [D,F_eq,F_eq,h,h,h₁,h₂]
  unfold X W values
  simp_rw [fun a b => p_sub a b hxy]
  rw [Finset.sum_sub_distrib]
  ring

theorem probe {a t : ℝ} (hxy : x < y) (ht : p a x < t) (ht' : t ≤ p a y) :
    ∃ w ∈ Set.Ioc x y, p a w = t := by
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc hxy.le (p_cont a).continuousOn
    (show t ∈ Set.Icc (p a x) (p a y) from ⟨ht.le,ht'⟩)
  exact ⟨w,⟨(p_strict a).lt_iff_lt.mp (he.symm ▸ ht),hw.2⟩,he⟩

theorem toData (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j)
    (hxy : x < y) (he : h n r x = h n r y)
    (hb : ∀ z ∈ Set.Icc x y, h n r z ≤ h n r x) (hx : IsLocalMax (h n r) x)
    (hd : eps (r i) (r j) ≤ 1/8)
    (hs : p (mid (r i) (r j)) x < 1-p (mid (r i) (r j)) y)
    (hs' : (1-p (mid (r i) (r j)) y)^2 < A (p (mid (r i) (r j)) x)) :
    Data (spectators n i j) (values r x) (eps (r i) (r j))
      (p (mid (r i) (r j)) x) (1-p (mid (r i) (r j)) y) := by
  refine ⟨fun k _ => ⟨p_pos _ _,p_lt _ _⟩, eps_nonneg _ _,hd,p_pos _ _,hs,hs',
    mass hi hj hij hx,moment hi hj hij hx,?_,?_⟩
  · intro t ht ht'
    rw [sub_sub_cancel] at ht'
    obtain ⟨w,hw,rfl⟩ := probe hxy ht ht'
    rw [depth_eq hi hj hij hw.1]
    exact div_nonneg (sub_nonneg.mpr (hb _ (Set.Ioc_subset_Icc_self hw))) (by norm_num)
  rw [sub_sub_cancel,depth_eq hi hj hij hxy,he,sub_self,zero_div]

end Transpose.Robin.Sig
