module

public import Transpose.Lower.Free.SmoothSize

@[expose] public section

/-! All columns use the same coordinate. A clipped column loses less than
the nominal derivative, an error no larger than the uniform time credit. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells.LowFree
open Real Finset
variable {c : ℝ} {S : Smooth c} {d q m i j : ℕ} {h : Columns}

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

abbrev line (S : Smooth c) (d : ℕ) (h : Columns) : Marks := profile d (padding S) 4 h
abbrev speed (S : Smooth c) (d : ℕ) (h : Columns) (i : ℕ) : ℝ :=
  weight d (padding S) 4 h i
def delta (S : Smooth c) (d : ℕ) (h : Columns) (j : ℕ) : ℝ :=
  line S d h j - line S d (grow h j) j

namespace Ready
variable (H : Ready S d q)
include H

theorem ge {i : ℕ} (hi : h i ≤ d) :
    pad d (padding S) ≤ coord d (padding S) h i := by
  have hc : (h i:ℝ) ≤ d := by exact_mod_cast hi
  apply le_min _ H.pad_le
  unfold ct
  linarith [Nat.cast_nonneg (α := ℝ) i]

theorem speed_pos (v : Valid d h) (i : ℕ) : 0 < speed S d h i :=
  weight_pos H.pos H.log_le v i (padding S) 4

theorem speed_le (v : Valid d h) (i : ℕ) :
    speed S d h i ≤ 1 / pad d (padding S) := by
  have ha := pad_pos H.log_le (padding S)
  have hc := cap_pos H.pos H.log_le 4
  have hx := H.ge (v.le i)
  have hy := ha.trans_le hx
  rw [speed,weight,div_le_div_iff₀ (by positivity) ha]
  nlinarith only [mul_le_mul_of_nonneg_left hx hc.le,sq_nonneg (coord d (padding S) h i)]

theorem line_gap (v : Valid d h) (hij : i < j) :
    |line S d h j - line S d h i| ≤ gap h i j / pad d (padding S) := by
  let x := coord d (padding S) h i
  let y := coord d (padding S) h j
  have ha := pad_pos H.log_le (padding S)
  have hc := cap_pos H.pos H.log_le 4
  have hx := H.ge (v.le i)
  have hy := H.ge (v.le j)
  have hxp := ha.trans_le hx
  have hyp := ha.trans_le hy
  have ht := coord_gap v hij (padding S)
  have hl := log_diff hxp hc (sub_nonneg.mp ht.1)
  have hn : 0 ≤ line S d h j - line S d h i :=
    (mul_nonneg ht.1 (H.speed_pos v j).le).trans hl.1
  rw [abs_of_nonneg hn]
  refine hl.2.trans ?_
  have h₀ : cap d 4 / (x*(cap d 4+y)) ≤ 1 / pad d (padding S) := by
    rw [div_le_div_iff₀ (by unfold x y; positivity) ha]
    unfold x y
    nlinarith only [mul_le_mul_of_nonneg_left hx hc.le,mul_nonneg hxp.le hyp.le]
  rw [div_eq_mul_one_div (gap h i j)]
  exact mul_le_mul ht.2 h₀ (by positivity) (ht.1.trans ht.2)

theorem delta_bounds (v : Valid d h) (hj : h j < d) :
    0 ≤ delta S d h j ∧
    |delta S d h j - speed S d h j| ≤ eps d * (speed S d h j + 1/d) := by
  let x := coord d (padding S) (grow h j) j
  let y := coord d (padding S) h j
  let W := speed S d h j
  let z := (d:ℝ) + pad d (padding S) + ct h j
  have he : x = min (z-1) (M d) := by
    unfold x z coord
    rw [ct_grow,← add_sub_assoc]
  have hf : y = min z (M d) := rfl
  have ha := pad_pos H.log_le (padding S)
  have hc := cap_pos H.pos H.log_le 4
  have hw : 0 < W := H.speed_pos v j
  have hx : pad d (padding S) ≤ x := H.ge (by rw [grow_self]; omega)
  have hy : x ≤ y := by rw [he,hf]; exact min_le_min_right _ (by linarith)
  have hd' := H.pos
  have hxp := ha.trans_le hx
  have hyp := hxp.trans_le hy
  have hg : y-x ≤ 1 := by
    rw [he,hf,min_def,min_def]; split_ifs <;> linarith
  have hl := log_diff hxp hc hy
  change (y-x)*W ≤ delta S d h j ∧
    delta S d h j ≤ (y-x)*(cap d 4/(x*(cap d 4+y))) at hl
  have hε := H.ep
  refine ⟨(mul_nonneg (sub_nonneg.mpr hy) hw.le).trans hl.1,abs_sub_le_iff.mpr ⟨?_,?_⟩⟩
  · have h₀ : y ≤ (1+eps d)*x := by
      nlinarith only [hg,H.pad_eps,mul_le_mul_of_nonneg_left hx hε.le]
    have hs : cap d 4 / (x*(cap d 4+y)) ≤ (1+eps d)*W := by
      change _ ≤ (1+eps d)*(cap d 4 / (y*(cap d 4+y)))
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h₀
        (show 0 ≤ cap d 4*(cap d 4+y) by positivity)]
    have hg' := mul_le_of_le_one_left (show 0 ≤ cap d 4/(x*(cap d 4+y)) by positivity) hg
    change delta S d h j - W ≤ eps d * (W + 1/d)
    linarith only [hl.2,hg',hs,show 0 ≤ eps d*(1/d) by positivity]
  · change W - delta S d h j ≤ eps d * (W + 1/d)
    rcases le_total z (M d) with hz|hz
    · have he' : y-x=1 := by
        rw [he,hf,min_eq_left hz,min_eq_left (by linarith : z-1 ≤ M d)]
        ring
      rw [he',one_mul] at hl
      exact le_trans (sub_nonpos.mpr hl.1) (by positivity)
    have hm := M_pos H.pos H.log_le
    have h₀ : W ≤ eps d * (1/d) := by
      change cap d 4/(y*(cap d 4+y)) ≤ _
      rw [hf,min_eq_right hz]
      refine (div_le_div_of_nonneg_left hc.le (by positivity : 0 < M d * M d)
        (mul_le_mul_of_nonneg_left (by linarith : M d ≤ cap d 4+M d) hm.le)).trans ?_
      have hp := H.log_le
      rw [eps,M,cap]
      field_simp
      norm_num
    linarith only [h₀,(mul_nonneg (sub_nonneg.mpr hy) hw.le).trans hl.1,mul_nonneg hε.le hw.le]

end Ready
end Transpose.Cells.LowFree
