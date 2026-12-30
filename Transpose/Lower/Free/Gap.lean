module

public import Transpose.Lower.Free.Profile
public import Transpose.Cells.RouteDiscrete

@[expose] public section

/-! The log coordinate has the exact squared gap identity in the interior.
Truncation can only decrease the left-hand side. The derivative used here
is the derivative of the underlying smooth coordinate at the clipped point.
When a column does not move this cost must be paid by an explicit credit. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells.LowFree
open Real
variable {d A B i j : ℕ} {h : Columns} {ε : ℝ}

def coord (d A : ℕ) (h : Columns) (i : ℕ) : ℝ :=
  min ((d:ℝ)+pad d A+ct h i) (M d)

def weight (d A B : ℕ) (h : Columns) (i : ℕ) : ℝ :=
  cap d B / (coord d A h i * (cap d B + coord d A h i))

theorem coord_pos (hd : 0 < d) (hl : 2 ≤ log d) (v : Valid d h) (i A : ℕ) :
    0 < coord d A h i :=
  lt_min (content_pos v i (pad_pos hl A)) (M_pos hd hl)

theorem weight_pos (hd : 0 < d) (hl : 2 ≤ log d) (v : Valid d h) (i A B : ℕ) :
    0 < weight d A B h i := by
  have hx := coord_pos hd hl v i A
  have hr := cap_pos hd hl B
  unfold weight
  positivity

theorem coord_gap (v : Valid d h) (hij : i < j) (A : ℕ) :
    0 ≤ coord d A h j - coord d A h i ∧
    coord d A h j - coord d A h i ≤ gap h i j := by
  have hg := v.ct_mono hij
  unfold coord gap
  constructor
  · exact sub_nonneg.mpr (min_le_min_right _ (by linarith))
  rcases le_total ((d:ℝ) + pad d A + ct h i) (M d) with ha | ha
  · rw [min_eq_left ha]
    linarith [min_le_left ((d:ℝ) + pad d A + ct h j) (M d)]
  rw [min_eq_right ha]
  linarith [min_le_right ((d:ℝ) + pad d A + ct h j) (M d)]

theorem gap_sq (hd : 0 < d) (hl : 2 ≤ log d) (v : Valid d h) (i j A B : ℕ) :
    exp (profile d A B h j - profile d A B h i) +
      exp (-(profile d A B h j - profile d A B h i)) - 2 =
      (coord d A h j - coord d A h i)^2 * (weight d A B h i * weight d A B h j) := by
  have hx := coord_pos hd hl v i A
  have hy := coord_pos hd hl v j A
  have hr := cap_pos hd hl B
  unfold weight
  change exp (log (coord d A h j / (1+coord d A h j/cap d B)) -
    log (coord d A h i / (1+coord d A h i/cap d B))) +
    exp (-(log (coord d A h j / (1+coord d A h j/cap d B)) -
      log (coord d A h i / (1+coord d A h i/cap d B)))) - 2 = _
  rw [neg_sub,exp_sub,exp_sub,exp_log (show 0 < coord d A h j / (1+coord d A h j/cap d B)
      by positivity),exp_log (show 0 < coord d A h i / (1+coord d A h i/cap d B) by positivity)]
  field_simp
  ring

theorem gap_sq_le (hd : 0 < d) (hl : 2 ≤ log d) (v : Valid d h) (hij : i < j)
    (A B : ℕ) :
    exp (profile d A B h j - profile d A B h i) +
      exp (-(profile d A B h j - profile d A B h i)) - 2 ≤
      (gap h i j)^2 * (weight d A B h i * weight d A B h j) := by
  rw [gap_sq hd hl v]
  have hc := coord_gap v hij A
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.1 hc.2 2)
    (mul_pos (weight_pos hd hl v i A B) (weight_pos hd hl v j A B)).le

private theorem ratio_aux {x y L R W g : ℝ} (hr : 0 < R) (hL : 0 < L)
    (hx : L ≤ x) (hy : y ≤ W) (hxy : 0 ≤ y-x) (hg : y-x ≤ g)
    (he : 1+2*W/R ≤ ε*L) :
    max (R/(y*(R+y))) (R/(x*(R+x))) ≤
      (1+ε*g) * min (R/(y*(R+y))) (R/(x*(R+x))) := by
  have ht := sub_nonneg.mp hxy
  have hxp := hL.trans_le hx
  have hyp := hxp.trans_le ht
  have hw := hyp.trans_le hy
  have hgp := hxy.trans hg
  have hep : 0 ≤ ε := nonneg_of_mul_nonneg_left
    ((show 0 ≤ 1+2*W/R by positivity).trans he) hL
  have hm := div_le_div_of_nonneg_left hr.le (by positivity : 0 < x*(R+x))
    (mul_le_mul ht (by linarith : R+x ≤ R+y) (by positivity) hyp.le)
  rw [max_eq_right hm,min_eq_left hm]
  have he' : R + 2*W ≤ ε*x*(R+x) := by
    have h₀ := (div_le_iff₀ hr).mp (show 2*W/R ≤ ε*L-1 by linarith)
    have h₁ := mul_le_mul_of_nonneg_right hx (show 0 ≤ ε*R by positivity)
    nlinarith only [h₀,h₁,mul_nonneg hep (sq_nonneg x)]
  have h₂ : (y-x) * (R+x+y) ≤ g*(ε*x*(R+x)) :=
    mul_le_mul hg (by linarith) (by positivity) hgp
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₂ hr.le]

theorem weight_ratio (hd : 0 < d) (hl : 2 ≤ log d) (v : Valid d h) (hij : i < j)
    (hm : pad d A ≤ M d) (he : 1+2*M d/cap d B ≤ ε*pad d A) :
    max (weight d A B h j) (weight d A B h i) ≤
      (1+ε*gap h i j) * min (weight d A B h j) (weight d A B h i) := by
  have hx : pad d A ≤ coord d A h i := by
    have hh : (h i:ℝ) ≤ d := by exact_mod_cast v.le i
    unfold coord ct
    exact le_min (by linarith [Nat.cast_nonneg (α := ℝ) i]) hm
  have hc := coord_gap v hij A
  exact ratio_aux (cap_pos hd hl B) (pad_pos hl A) hx (min_le_right _ _) hc.1 hc.2 he

end Transpose.Cells.LowFree
