module

public import Transpose.Lower.Reset.Basic
public import Transpose.Comparison.GlobalSmooth

@[expose] public section

/-! Error estimates for one integer step of a logarithmic coordinate.
The argument also applies when the second step of a horizontal move
is only a formal addition to a diagram. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.LowReset
open Cells Real Finset
variable {d k i j : ℕ} {L : ℝ} {h : Columns}

theorem pos_ne (d k : ℕ) (L : ℝ) (h : Columns) (hij : i ≠ j) :
    pos d k L (grow h j) i = pos d k L h i := by
  unfold pos left right
  rw [ct_ne _ hij]

theorem sum_pos_drop (d k : ℕ) (L : ℝ) (h : Columns) (hj : j ≤ k) :
    (∑ i ∈ range (k+1), pos d k L h i) - (∑ i ∈ range (k+1), pos d k L (grow h j) i) =
      pos d k L h j - pos d k L (grow h j) j := by
  rw [← sum_sub_distrib]
  exact sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))
    (fun _ _ hne => by rw [pos_ne _ _ _ _ hne,sub_self])

private theorem log_upper {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y - log x ≤ (y-x) / x := by
  rw [← log_div hy.ne' hx.ne',sub_div,div_self hx.ne']
  exact log_le_sub_one_of_pos (div_pos hy hx)

theorem pos_distance (hL : 0 < L) (v : Valid d h) (hij : i < j) (hj : j ≤ k) :
    L * |pos d k L h j - pos d k L h i| ≤ 2*gap h i j := by
  let g := gap h i j
  have hg : 0 ≤ g := (sub_pos.mpr (v.ct_mono hij)).le
  have hx := left_ge v i L
  have hy := right_ge hj h L
  have hx' := hL.trans_le hx
  have hy' := hL.trans_le hy
  have ha : left d L h j = left d L h i + g := by unfold left g gap; ring
  have hb : right k L h i = right k L h j + g := by unfold right g gap; ring
  rw [pos_log hL v hj, pos_log hL v (hij.le.trans hj), ha, hb]
  have h₁ := log_le_log hx' (le_add_of_nonneg_right hg)
  have h₂ := log_le_log hy' (le_add_of_nonneg_right hg)
  rw [abs_of_nonneg (by linarith only [h₁,h₂])]
  have aux {x : ℝ} (he : L ≤ x) : L*(log (x+g)-log x) ≤ g := by
    have hx₀ := hL.trans_le he
    have h₀ := (le_div_iff₀ hx₀).mp (log_upper hx₀ (show 0 < x+g by positivity))
    have ht := log_le_log hx₀ (le_add_of_nonneg_right hg)
    linarith only [h₀,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr ht)]
  change _ ≤ 2*g
  linarith only [aux hx, aux hy]

theorem weight_small (hL : 0 < L) (v : Valid d h) (hi : i ≤ k) :
    L * weight d k L h i ≤ 2 := by
  unfold weight
  rw [mul_add,mul_one_div,mul_one_div]
  linarith only [(div_le_one (hL.trans_le (left_ge v i L))).mpr (left_ge v i L),
    (div_le_one (hL.trans_le (right_ge hi h L))).mpr (right_ge hi h L)]

private theorem step_log {x y : ℝ} (hL : 2 ≤ L) (hx : L ≤ x) (hy : L ≤ y) :
    let u := log x - log y - (log (x-1) - log (y+1))
    let w := 1/x + 1/y
    0 ≤ u ∧ L * |u-w| ≤ 2*w := by
  have hx₀ : 0 < x := by linarith
  have hy₀ : 0 < y := by linarith
  have hx₁ : 0 < x-1 := by linarith
  have hy₁ : 0 < y+1 := by linarith
  have h₁ := log_upper hx₁ hx₀
  have h₂ := log_upper hx₀ hx₁
  have h₃ := log_upper hy₀ hy₁
  have h₄ := log_upper hy₁ hy₀
  rw [show x-(x-1)=1 by ring] at h₁
  rw [show x-1-x= -1 by ring,neg_div] at h₂
  rw [show y+1-y=1 by ring] at h₃
  rw [show y-(y+1)= -1 by ring,neg_div] at h₄
  have h₅ : L*(1/(x-1) - 1/x) ≤ 2*(1/x) := by
    field_simp
    linarith
  have h₆ : L*(1/y - 1/(y+1)) ≤ 2*(1/y) := by
    field_simp
    linarith
  have h₇ : 0 < L := by linarith
  dsimp
  constructor
  · linarith only [h₂,h₄,one_div_pos.mpr hx₀,one_div_pos.mpr hy₁]
  rcases le_total 0 (log x - log y - (log (x-1) - log (y+1)) - (1/x + 1/y)) with h|h
  · rw [abs_of_nonneg h]
    linarith only [h₅,mul_le_mul_of_nonneg_left h₁ h₇.le,mul_le_mul_of_nonneg_left h₃ h₇.le,
      one_div_pos.mpr hy₀]
  rw [abs_of_nonpos h]
  linarith only [h₆,mul_le_mul_of_nonneg_left h₂ h₇.le,mul_le_mul_of_nonneg_left h₄ h₇.le,
    one_div_pos.mpr hx₀]

theorem step_estimate (hL : 2 ≤ L) (v : Valid d h) (hi : i ≤ k) :
    let u := pos d k L h i - pos d k L (grow h i) i
    let w := weight d k L h i
    0 ≤ u ∧ L * |u-w| ≤ 2*w := by
  have hl := left_ge v i L
  have hr := right_ge hi h L
  have ha : left d L (grow h i) i = left d L h i - 1 := by rw [left,ct_grow,left]; ring
  have hb : right k L (grow h i) i = right k L h i + 1 := by rw [right,ct_grow,right]; ring
  have hL' : 0 < L := by linarith
  dsimp only
  rw [pos_log hL' v hi, pos, ha, hb, log_div (by linarith) (by linarith)]
  exact step_log hL hl hr

end Transpose.LowReset
