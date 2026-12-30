module

public import Transpose.Lower.Parameters

@[expose] public section

/-! Fractional-linear log coordinates for an unrestricted terminal
record. The clipping height and the scale inside the logarithm differ. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Lower
open Cells LowFree Real

def clippedCoord (d : ℕ) (h : Columns) (i : ℕ) : ℝ :=
  min ((d:ℝ) + margin d + ct h i) (M d)

def position (d : ℕ) (h : Columns) (i : ℕ) : ℝ :=
  log (clippedCoord d h i / (1 + clippedCoord d h i / cap d 3))

def velocity (d : ℕ) (h : Columns) (i : ℕ) : ℝ :=
  cap d 3 / (clippedCoord d h i * (cap d 3 + clippedCoord d h i))

/-- Uniform time credit compensating for the hard cutoff. -/
def credit (d : ℕ) : ℝ := log d / d

variable {d i j : ℕ} {h : Columns}

theorem clipped_gap (v : Valid d h) (hij : i < j) :
    0 ≤ clippedCoord d h j - clippedCoord d h i ∧
    clippedCoord d h j - clippedCoord d h i ≤ gap h i j := by
  have hg := v.ct_mono hij
  unfold clippedCoord gap
  constructor
  · exact sub_nonneg.mpr (min_le_min_right _ (by linarith))
  rcases le_total ((d:ℝ) + margin d + ct h i) (M d) with ha | ha
  · rw [min_eq_left ha]
    linarith [min_le_left ((d:ℝ) + margin d + ct h j) (M d)]
  rw [min_eq_right ha]
  linarith [min_le_right ((d:ℝ) + margin d + ct h j) (M d)]

private theorem ratio_aux {x y L R W g ε : ℝ} (hr : 0 < R) (hL : 0 < L)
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

namespace Large
variable (H : Large d)
include H

theorem coord_ge (hi : h i ≤ d) : margin d ≤ clippedCoord d h i := by
  have hc : (h i:ℝ) ≤ d := by exact_mod_cast hi
  apply le_min _ H.margin_le
  unfold ct
  linarith [Nat.cast_nonneg (α := ℝ) i]

theorem coord_pos (hi : h i ≤ d) : 0 < clippedCoord d h i :=
  H.margin_pos.trans_le (H.coord_ge hi)

theorem velocity_pos (v : Valid d h) (i : ℕ) : 0 < velocity d h i := by
  have hx := H.coord_pos (v.le i)
  have hr := cap_pos H.pos H.log_le 3
  unfold velocity
  positivity

theorem velocity_le (v : Valid d h) (i : ℕ) : velocity d h i ≤ 1 / margin d := by
  have ha := H.margin_pos
  have hc := cap_pos H.pos H.log_le 3
  have hx := H.coord_ge (v.le i)
  have hy := ha.trans_le hx
  rw [velocity,div_le_div_iff₀ (by positivity) ha]
  nlinarith only [mul_le_mul_of_nonneg_left hx hc.le,sq_nonneg (clippedCoord d h i)]

theorem credit_pos : 0 < credit d := div_pos H.lp H.real_pos

theorem credit_le : credit d ≤ 1 / margin d := by
  rw [credit,div_le_div_iff₀ H.real_pos H.margin_pos,one_mul,mul_comm]
  exact (le_div_iff₀ H.lp).mp H.margin_le

theorem velocity_ratio (v : Valid d h) (hij : i < j) :
    max (velocity d h j) (velocity d h i) ≤
      (1+eps d*gap h i j) * min (velocity d h j) (velocity d h i) := by
  have hc := clipped_gap v hij
  exact ratio_aux (cap_pos H.pos H.log_le 3) H.margin_pos (H.coord_ge (v.le i))
    (min_le_right _ _) hc.1 hc.2 H.ratio

/-- Hyperbolic gap identity at the clipped coordinates, including coincident marks. -/
theorem gap_identity (v : Valid d h) (i j : ℕ) :
    exp (position d h j - position d h i) + exp (-(position d h j - position d h i)) - 2 =
      (clippedCoord d h j - clippedCoord d h i)^2 * (velocity d h i * velocity d h j) := by
  have hx := H.coord_pos (v.le i)
  have hy := H.coord_pos (v.le j)
  have hr := cap_pos H.pos H.log_le 3
  unfold velocity position
  rw [neg_sub,exp_sub,exp_sub,exp_log (show 0 < clippedCoord d h j /
    (1+clippedCoord d h j/cap d 3) by positivity),exp_log (show 0 < clippedCoord d h i /
      (1+clippedCoord d h i/cap d 3) by positivity)]
  field_simp
  ring

theorem gap_bound (v : Valid d h) (hij : i < j) :
    exp (position d h j - position d h i) + exp (-(position d h j - position d h i)) - 2 ≤
      (gap h i j)^2 * (velocity d h i * velocity d h j) := by
  rw [H.gap_identity v]
  have hc := clipped_gap v hij
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.1 hc.2 2)
    (mul_pos (H.velocity_pos v i) (H.velocity_pos v j)).le

end Large
end Transpose.Lower
