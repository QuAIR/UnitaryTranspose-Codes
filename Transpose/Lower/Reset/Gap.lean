module

public import Transpose.Lower.Reset.Pos
public import Transpose.Cells.RouteDiscrete

@[expose] public section

/-! The continuous and discrete gap scales in a reset band.  Writing
the squared hyperbolic gap as exp t + exp (-t) - 2 avoids square roots
when comparing to products of two cross derivatives. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.LowReset
open Cells Real
variable {d k i j : ℕ} {L ε : ℝ} {h : Columns}

def weight (d k : ℕ) (L : ℝ) (h : Columns) (i : ℕ) :=
  1 / left d L h i + 1 / right k L h i

theorem weight_pos (hL : 0 < L) (v : Valid d h) (hi : i ≤ k) :
    0 < weight d k L h i :=
  add_pos (one_div_pos.mpr (hL.trans_le (left_ge v i L)))
    (one_div_pos.mpr (hL.trans_le (right_ge hi h L)))

private theorem scale_identity {x y g : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < x+g) (hv : 0 < y+g) :
    exp (log ((x+g)/y) - log (x/(y+g))) +
      exp (-(log ((x+g)/y) - log (x/(y+g)))) - 2 =
      g^2 * ((1/x+1/(y+g))*(1/(x+g)+1/y)) := by
  rw [neg_sub, exp_sub,exp_sub,exp_log (div_pos hu hy),exp_log (div_pos hx hv)]
  field_simp
  ring

theorem gap_sq (hL : 0 < L) (v : Valid d h) (hi : i ≤ k) (hj : j ≤ k) :
    exp (pos d k L h j - pos d k L h i) +
      exp (-(pos d k L h j - pos d k L h i)) - 2 =
      (gap h i j)^2 * (weight d k L h i * weight d k L h j) := by
  have he : left d L h j = left d L h i + gap h i j := by unfold left gap; ring
  have hf : right k L h i = right k L h j + gap h i j := by unfold right gap; ring
  unfold pos weight
  rw [he,hf]
  apply scale_identity (hL.trans_le (left_ge v i L)) (hL.trans_le (right_ge hj h L))
  · rw [← he]; exact hL.trans_le (left_ge v j L)
  · rw [← hf]; exact hL.trans_le (right_ge hi h L)

private theorem weight_ratio_aux {x y g : ℝ} (hL : 0 < L) (hx : L ≤ x) (hy : L ≤ y)
    (hg : 0 ≤ g) (he : 1 ≤ ε*L) : 1/x+1/(y+g) ≤ (1+ε*g)*(1/(x+g)+1/y) := by
  have hx' := hL.trans_le hx
  have hy' := hL.trans_le hy
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left (zero_le_one.trans he) hL
  rw [mul_add, mul_one_div, mul_one_div]
  apply add_le_add
  · rw [div_le_div_iff₀ hx' (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right
      (he.trans (mul_le_mul_of_nonneg_left hx hε)) hg]
  rw [div_le_div_iff₀ (by positivity) hy']
  linarith only [hg,mul_nonneg (mul_nonneg hε hg) (show 0 ≤ y+g by positivity)]

theorem weight_ratio (hL : 0 < L) (v : Valid d h) (hij : i < j) (hj : j ≤ k)
    (he : 1 ≤ ε*L) :
    max (weight d k L h j) (weight d k L h i) ≤
      (1+ε*gap h i j) * min (weight d k L h j) (weight d k L h i) := by
  have hg : 0 ≤ gap h i j := (sub_pos.mpr (v.ct_mono hij)).le
  have ha : left d L h j = left d L h i + gap h i j := by unfold left gap; ring
  have hb : right k L h i = right k L h j + gap h i j := by unfold right gap; ring
  have h₁ : weight d k L h i ≤ (1+ε*gap h i j) * weight d k L h j := by
    unfold weight
    rw [ha,hb]
    exact weight_ratio_aux hL (left_ge v i L) (right_ge hj h L) hg he
  have h₂ : weight d k L h j ≤ (1+ε*gap h i j) * weight d k L h i := by
    unfold weight
    rw [ha,hb,add_comm (1/(left d L h i+_)),add_comm (1/left d L h i)]
    exact weight_ratio_aux hL (right_ge hj h L) (left_ge v i L) hg he
  rcases le_total (weight d k L h i) (weight d k L h j) with hi|hi
  · rwa [max_eq_left hi,min_eq_right hi]
  rwa [max_eq_right hi,min_eq_left hi]

/-- One pair of cross derivatives in logarithmic coordinates. -/
structure Regular (d k : ℕ) (L ε : ℝ) (h : Columns) (i j : ℕ)
    (x y u v a b : ℝ) : Prop where
  left_nonneg : 0 ≤ a
  right_nonneg : 0 ≤ b
  cross : (y-x)^2 ≤ (exp (pos d k L h j - pos d k L h i) +
    exp (-(pos d k L h j - pos d k L h i)) - 2) * (a*b)
  left_lower : (a+2*ε)*weight d k L h j ≤ x-u
  right_lower : (b+2*ε)*weight d k L h i ≤ y-v
  left_upper : x-u ≤ 2*weight d k L h j
  right_upper : y-v ≤ 2*weight d k L h i
  change : |(x-u)-(y-v)| ≤ 2*gap h i j*ε*max (weight d k L h j) (weight d k L h i)

theorem Regular.pair {x y u v a b : ℝ} (hr : Regular d k L ε h i j x y u v a b)
    (hL : 0 < L) (hv : Valid d h) (hij : i < j) (hj : j ≤ k) (he : 1 ≤ ε*L) :
    PairBound (gap h i j) x y u v := by
  have hi := hij.le.trans hj
  have hw := (weight_pos hL hv hj).le
  have hz := (weight_pos hL hv hi).le
  have hε := nonneg_of_mul_nonneg_left (zero_le_one.trans he) hL
  have hg : 0 ≤ gap h i j := (sub_pos.mpr (hv.ct_mono hij)).le
  apply PairBound.of_regular (mul_nonneg hr.left_nonneg hw) (mul_nonneg hr.right_nonneg hz)
    hw hz hε hg _ _ _ (weight_ratio hL hv hij hj he)
    hr.left_upper hr.right_upper hr.change
  · rw [← add_mul]; exact hr.left_lower
  · rw [← add_mul]; exact hr.right_lower
  refine hr.cross.trans (le_of_eq ?_)
  rw [gap_sq hL hv hi hj]
  ring

theorem Band.of_regular {q : ℕ} {V : Potential} (hL : 0 < L) (he : 1 ≤ ε*L)
    (hv : ∀ {m h i}, m < q → Level d m h → h k = 0 → i < k →
      Legal d h i → Legal d (grow h i) i → V (grow h i) i ≤ V h i)
    (hp : ∀ {m h i j}, m < q → Level d m h → h k = 0 → i < j → j ≤ k →
      Legal d h i → (Legal d h j ∨ (j = i+1 ∧ h i = h j)) →
      ∃ a b, Regular d k L ε h i j (V h i) (V h j) (V (grow h j) i) (V (grow h i) j) a b) :
    Band d q k V := by
  refine ⟨hv,?_,?_⟩
  · intro m h i hm l hz hik hi ht
    obtain ⟨a,b,hr⟩ := hp hm l hz (Nat.lt_succ_self i) hik hi (.inr ⟨rfl,ht⟩)
    have hgap : gap h i (i+1) = 1 := by
      rw [gap,ct,ct,ht,Nat.cast_succ]
      ring
    have hpair := hr.pair hL l.toValid (Nat.lt_succ_self i) hik he
    rw [hgap] at hpair
    exact hpair.horizontal
  intro m h i j hm l hz hij hi hj
  have hjk := hj.le l.toValid hz
  obtain ⟨a,b,hr⟩ := hp hm l hz hij hjk hi (.inl hj)
  exact hr.pair hL l.toValid hij hjk he

end Transpose.LowReset
