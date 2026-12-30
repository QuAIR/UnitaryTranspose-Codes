module

public import Transpose.Scalar.Dual
public import Transpose.Scalar.MidF

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Mid

variable {I : Finset ℕ} {v : ℕ → ℝ} {δ u s x y z r m : ℝ}

theorem kap (H : Data I v δ u s) (hu : u ≤ 7/100) : 1/4 ≤ κ u s := by
  have usp := H.hu.trans H.hus
  have hs : s ≤ 13/50 := by
    have ht := H.hs
    unfold A at ht
    nlinarith
  have ub : 1-u-s ≥ 67/100 := by linarith
  have lo : 5/3 * (A u + A s + (1-s-u)^2/3) - (s-u) ≥ 9/25 + u := by
    unfold A
    nlinarith [H.hu, mul_nonneg H.hu.le usp.le]
  unfold κ
  have b : 1/4 ≤ (1-u-s)*(9/25+u) := by nlinarith [H.hu]
  exact b.trans (mul_le_mul_of_nonneg_left lo (by linarith))

def gain (x y z r m lx uy lz um u : ℝ) :=
  (y-u) * (Xc x y z r u * lz + Yc x y z r u * lx - uy -
    (Xc x y z r u + Yc x y z r u - 1) *
      (um + (1/(2*A m)-2)*(u-m)) -
    Zc x y z r u * (1/2 - 2*A u))

def loss (x y z r u : ℝ) :=
  (y-u) * (drift y - Xc x y z r u * (drift z / (1+A z/4)) - Yc x y z r u * drift x)

set_option maxHeartbeats 1500000 in
theorem covered (H : Data I v δ u s) (hu : u ≤ 7/100)
    (hx : u < x) (hx' : x ≤ 1/2) (hy : 1/2 < y) (hz : y < z) (hz1 : z ≤ 1-s)
    (hr : 0 ≤ r) (hm : 0 < m) (hm' : u+2*m ≤ 1)
    {lx uy lz um : ℝ} (ex : lx ≤ F 0 x) (ey : F 0 y ≤ uy) (ez : lz ≤ F 0 z)
    (em : F 0 m ≤ um) (g : T u s ≤ gain x y z r m lx uy lz um u)
    (l : loss x y z r u ≤ 1/4) : Pays I v δ u s := by
  have hxy := hx'.trans_lt hy
  have suy := hx.trans hxy
  have hz' : z < 1 := by linarith [H.hu,H.hus]
  have gu := H.hu
  have hd := H.hd
  have hd' := H.hd'
  obtain ⟨xp,yp,zp,t⟩ := coeff H.hu hx hxy hz hz' hr
  have hu' := (down hd H.hu (by linarith)).2
  have bu : F δ u ≤ um + (1 / (2*A m) - 2)*(u-m) :=
    hu'.trans ((tangent H.hu hm hm').trans (add_le_add_left em _))
  have ux : lx + δ * drift x ≤ F δ x :=
    (add_le_add_left ex _).trans (down hd (gu.trans hx) hx').1
  have uz : lz + δ * (drift z / (1+A z/4)) ≤ F δ z :=
    (add_le_add_left ez _).trans (up hd hd' (hy.trans hz).le hz').1
  have uy' : F δ y ≤ uy + δ * drift y :=
    (up hd hd' hy.le (hz.trans hz')).2.trans (add_le_add_left ey _)
  refine ⟨y,suy,(hz.trans_le hz1).le,?_⟩
  have base := depth_lower H hx hxy hz hz1 hr
  have lower : gain x y z r m lx uy lz um u - δ * loss x y z r u ≤
      (y-u) * D I v δ u y := by
    unfold gain loss
    rw [mul_left_comm δ, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr suy.le)
    linarith only [base, uy', mul_le_mul_of_nonneg_left bu (sub_nonneg.mpr t),
      mul_le_mul_of_nonneg_left uz xp, mul_le_mul_of_nonneg_left ux yp,
      mul_le_mul_of_nonneg_left (mass_upper hd hd' gu hu) zp]
  exact le_trans (sub_le_sub g (mul_le_mul_of_nonneg_left (l.trans (kap H hu)) hd)) lower

end Transpose.Robin.Mid
