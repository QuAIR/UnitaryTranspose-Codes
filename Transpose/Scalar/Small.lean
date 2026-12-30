module

public import Transpose.Scalar.SmallCore
public import Transpose.Scalar.SmallLog

@[expose] public section

/-! The endpoint estimate for transverse mass at most 3/2000. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin
open Real
variable {I : Finset ℕ} {v : ℕ → ℝ} {u s δ : ℝ}

theorem Small.bound (h : Data I v δ u s) (r : u ≤ 3/2000) (sr : s ≤ 1/25) :
    T u s - δ * κ u s ≤ 1/60 - δ/4 := by
  have hu := h.hu
  have hs := hu.trans h.hus
  have hAu : 0 < A u := lt_of_le_of_lt (sq_nonneg _) h.hs
  have hAs : 0 ≤ A s := mul_nonneg hs.le (by linarith)
  have hA : A u ≤ 3/2000 := by unfold A;nlinarith
  have hk : 1/4 ≤ κ u s := by
    have he : (9:ℝ)/10 ≤ 1-s-u := by linarith
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/10) he 2
    have hp : 1/3 ≤ 5/3*(A u+A s+(1-s-u)^2/3)-(s-u) := by linarith
    unfold κ
    apply le_trans _ (mul_le_mul (show (9:ℝ)/10 ≤ 1-u-s by linarith) hp
      (by norm_num) (by linarith))
    norm_num
  have hg : T u s ≤ s - 2000/3*s^3 := by
    have p1 := mul_le_mul_of_nonneg_left (show A s - A u ≤ s by
      unfold A at *;nlinarith) (sub_nonneg.mpr h.hs.le)
    have p2 := mul_le_mul_of_nonneg_right hA (pow_nonneg hs.le 3)
    unfold T
    apply (div_le_iff₀ hAu).mpr
    linarith only [p1,p2]
  have hp := mul_nonneg (sq_nonneg (s-1/45)) (show 0 ≤ s+2/45 by positivity)
  linarith only [hp,sr,hg,mul_le_mul_of_nonneg_left hk h.hd]

theorem small (h : Data I v δ u s) (r : u ≤ 3/2000) : Pays I v δ u s := by
  have hu := h.hu
  have hs : s ≤ 1/25 := by
    have hl := h.hs
    unfold A at hl
    nlinarith [sq_nonneg (s-1/25)]
  have ht := Small.bound h r hs
  have h1 := h.depth (1/33) (by linarith) (by linarith)
  have h2 := h.depth (1/9) (by linarith) (by linarith)
  have h3 := h.depth (1/3) (by linarith) (by linarith)
  have h4 := h.depth (2/3) (by linarith) (by linarith)
  have h5 := h.depth (8/9) (by linarith) (by linarith)
  have hx := Small.Xpos hu r h.hv
  have hb : 25-220*δ ≤ Small.lin (D I v δ u) := by
    unfold Small.lin at *
    unfold D
    linarith only [hx,Small.weighted h.hd]
  unfold Small.lin at hb
  by_cases g : T u s - δ*κ u s ≤ (1/9-u)*D I v δ u (1/9)
  · exact ⟨1/9,by linarith,by linarith,g⟩
  refine ⟨2/3,by linarith,by linarith,?_⟩
  have hg := lt_of_not_ge g
  have hs1 := mul_le_mul_of_nonneg_right r h2
  have hs2 := mul_le_mul_of_nonneg_right r h4
  linarith only [h1,h2,h3,h4,h5,hb,hg,hs1,hs2,ht,h.hd]

end Transpose.Robin
