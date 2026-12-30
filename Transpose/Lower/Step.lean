module

public import Transpose.Lower.Clipped

@[expose] public section

/-! The one-step velocity estimate. In a clipped column a move can
have zero displacement. Its nominal velocity is then bounded by the
credit of a query times the regularization parameter. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Lower
open Cells LowFree Real

def decrement (d : ℕ) (h : Columns) (j : ℕ) : ℝ :=
  position d h j - position d (grow h j) j

private theorem log_diff {x y R : ℝ} (hx : 0 < x) (hr : 0 < R) (hy : x ≤ y) :
    let e := log (y / (1+y/R)) - log (x / (1+x/R))
    (y-x)*(R/(y*(R+y))) ≤ e ∧ e ≤ (y-x)*(R/(x*(R+y))) := by
  have hy' := hx.trans_le hy
  have h₀ := Real.log_le_sub_one_of_pos
    (show 0 < (y / (1+y/R))/(x / (1+x/R)) by positivity)
  have h₁ := Real.log_le_sub_one_of_pos
    (show 0 < (x / (1+x/R))/(y / (1+y/R)) by positivity)
  have he₀ : (y / (1+y/R))/(x / (1+x/R)) - 1 = (y-x)*(R/(x*(R+y))) := by
    field_simp
    ring
  have he₁ : (x / (1+x/R))/(y / (1+y/R)) - 1 = -(y-x)*(R/(y*(R+x))) := by
    field_simp
    ring
  rw [Real.log_div (by positivity) (by positivity),he₀] at h₀
  rw [Real.log_div (by positivity) (by positivity),he₁] at h₁
  refine ⟨?_,h₀⟩
  have hh := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hr.le (by positivity : 0 < y*(R+x))
      (mul_le_mul_of_nonneg_left (by linarith : R+x ≤ R+y) hy'.le)) (sub_nonneg.mpr hy)
  linarith

namespace Large
variable {d i j : ℕ} {h : Columns} (H : Large d)
include H

theorem margin_eps : 1 ≤ eps d * margin d := by
  have h := cap_pos H.pos H.log_le 3
  have hm := M_pos H.pos H.log_le
  exact le_trans (le_add_of_nonneg_right (by positivity)) H.ratio

theorem position_gap (v : Valid d h) (hij : i < j) :
    |position d h j - position d h i| ≤ gap h i j / margin d := by
  let x := clippedCoord d h i
  let y := clippedCoord d h j
  have ha := H.margin_pos
  have hc := cap_pos H.pos H.log_le 3
  have hx := H.coord_ge (v.le i)
  have hy := H.coord_ge (v.le j)
  have hxp := ha.trans_le hx
  have hyp := ha.trans_le hy
  have ht := clipped_gap v hij
  have hl := log_diff hxp hc (sub_nonneg.mp ht.1)
  have hn : 0 ≤ position d h j - position d h i :=
    (mul_nonneg ht.1 (H.velocity_pos v j).le).trans hl.1
  rw [abs_of_nonneg hn]
  refine hl.2.trans ?_
  have h₀ : cap d 3 / (x*(cap d 3+y)) ≤ 1 / margin d := by
    rw [div_le_div_iff₀ (by unfold x y; positivity) ha]
    unfold x y
    nlinarith only [mul_le_mul_of_nonneg_left hx hc.le,mul_nonneg hxp.le hyp.le]
  rw [div_eq_mul_one_div (gap h i j)]
  exact mul_le_mul ht.2 h₀ (by positivity) (ht.1.trans ht.2)

theorem delta_bounds (v : Valid d h) (hj : h j < d) :
    0 ≤ decrement d h j ∧
    |decrement d h j - velocity d h j| ≤ eps d * (velocity d h j + credit d) := by
  let x := clippedCoord d (grow h j) j
  let y := clippedCoord d h j
  let W := velocity d h j
  let z := (d:ℝ) + margin d + ct h j
  have he : x = min (z-1) (M d) := by
    unfold x z clippedCoord
    rw [ct_grow,← add_sub_assoc]
  have hf : y = min z (M d) := rfl
  have ha := H.margin_pos
  have hc := cap_pos H.pos H.log_le 3
  have hw : 0 < W := H.velocity_pos v j
  have hx : margin d ≤ x := H.coord_ge (by rw [grow_self]; omega)
  have hy : x ≤ y := by rw [he,hf]; exact min_le_min_right _ (by linarith)
  have hd' := H.pos
  have hcred := H.credit_pos
  have hxp := ha.trans_le hx
  have hyp := hxp.trans_le hy
  have hg : y-x ≤ 1 := by
    rw [he,hf,min_def,min_def]; split_ifs <;> linarith
  have hl := log_diff hxp hc hy
  change (y-x)*W ≤ decrement d h j ∧
    decrement d h j ≤ (y-x)*(cap d 3/(x*(cap d 3+y))) at hl
  have hε := H.ep
  refine ⟨(mul_nonneg (sub_nonneg.mpr hy) hw.le).trans hl.1,abs_sub_le_iff.mpr ⟨?_,?_⟩⟩
  · have h₀ : y ≤ (1+eps d)*x := by
      nlinarith only [hg,H.margin_eps,mul_le_mul_of_nonneg_left hx hε.le]
    have hs : cap d 3 / (x*(cap d 3+y)) ≤ (1+eps d)*W := by
      change _ ≤ (1+eps d)*(cap d 3 / (y*(cap d 3+y)))
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h₀
        (show 0 ≤ cap d 3*(cap d 3+y) by positivity)]
    have hg' := mul_le_of_le_one_left (show 0 ≤ cap d 3/(x*(cap d 3+y)) by positivity) hg
    change decrement d h j - W ≤ eps d * (W + credit d)
    linarith only [hl.2,hg',hs,show 0 ≤ eps d*(credit d) by positivity]
  · change W - decrement d h j ≤ eps d * (W + credit d)
    rcases le_total z (M d) with hz|hz
    · have he' : y-x=1 := by
        rw [he,hf,min_eq_left hz,min_eq_left (by linarith : z-1 ≤ M d)]
        ring
      rw [he',one_mul] at hl
      exact le_trans (sub_nonpos.mpr hl.1) (by positivity)
    have hm := M_pos H.pos H.log_le
    have h₀ : W ≤ eps d * (credit d) := by
      change cap d 3/(y*(cap d 3+y)) ≤ _
      rw [hf,min_eq_right hz]
      refine (div_le_div_of_nonneg_left hc.le (by positivity : 0 < M d * M d)
        (mul_le_mul_of_nonneg_left (by linarith : M d ≤ cap d 3+M d) hm.le)).trans ?_
      have hp := H.log_le
      rw [eps,M,cap,credit]
      field_simp
      norm_num
    linarith only [h₀,(mul_nonneg (sub_nonneg.mpr hy) hw.le).trans hl.1,mul_nonneg hε.le hw.le]

/-- The complete one-step bound of equation (stepfree), including
crossings of the cutoff and increments with no displacement. -/
theorem step_free (v : Valid d h) (hj : h j < d) :
    0 ≤ decrement d h j ∧ decrement d h j ≤ 2 / margin d ∧
    |decrement d h j - velocity d h j| ≤ eps d * (velocity d h j + credit d) := by
  obtain ⟨hn,he⟩ := H.delta_bounds v hj
  have h := mul_le_mul_of_nonneg_right (show eps d ≤ 1/2 by linarith only [H.small])
    (add_nonneg (H.velocity_pos v j).le H.credit_pos.le)
  refine ⟨hn,?_,he⟩
  rw [show 2 / margin d = 2 * (1 / margin d) by ring]
  linarith only [(abs_le.mp he).2,h,H.velocity_le v j,H.credit_le]

end Large
end Transpose.Lower
