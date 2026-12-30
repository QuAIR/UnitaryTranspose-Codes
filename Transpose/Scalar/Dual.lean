module

public import Transpose.Scalar.Data
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! A three-point lower bound on the depth.  After summing over all
spectators the only error term is a multiple of their total weight. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Mid
set_option maxHeartbeats 1600000

def Xc (x y z r u : ℝ) :=
  (1-z)*(y-x) / ((1-y)*(z-x)) * (1 - r*u*(z-y)*(x-u))^2
def Yc (x y z r u : ℝ) :=
  (1-x)*(z-y) / ((1-y)*(z-x)) * (1 + r*u*(y-x)*(z-u))^2
def Zc (x y z r u : ℝ) :=
  r^2 * u * (z-y) * (y-x) * (x-u) * (z-u) * (y-u) / (1-y)

variable {a t h w u x y z r : ℝ}

theorem kernel_aux (hw : 0 < w) (hh : 0 < h) (ht : h < t) (ha : t < a) (s : ℝ) :
    h*(a-t)/(t*(a-h)) * (1+(h-t)*s)^2 / (w+h) +
    a*(t-h)/(t*(a-h)) * (1+(a-t)*s)^2 / (w+a) ≤
    1/(w+t) + s^2*(t-h)*(a-t)/t := by
  have ht0 := hh.trans ht
  have ha0 := ht0.trans ha
  have hah : 0 < a-h := sub_pos.mpr (ht.trans ha)
  rw [← sub_nonneg]
  convert (show 0 ≤ w*(t-h)*(a-t)*(s*(w+t)-1)^2 / (t*(w+t)*(w+h)*(w+a)) from
    by have := sub_pos.mpr ht; have := sub_pos.mpr ha; positivity) using 1
  field_simp
  ring

theorem k_pos (hu : 0 < u) (hx : u < x) (hx1 : x < 1) : 0 < k u x := by
  unfold k
  have := sub_pos.mpr hx
  have := sub_pos.mpr hx1
  positivity

theorem k_sub (hu : 0 < u) (hx : u < x) (hy : x < y) :
    k u x - k u y = u*(1-u)*(y-x) / ((x-u)*(y-u)) := by
  have := sub_pos.mpr hx
  have := sub_pos.mpr (hx.trans hy)
  unfold k
  field_simp
  ring

theorem k_lt (hu : 0 < u) (hx : u < x) (hy : x < y) (hy1 : y < 1) :
    k u y < k u x := by
  rw [← sub_pos, k_sub hu hx hy]
  have := sub_pos.mpr (hx.trans (hy.trans hy1))
  have := sub_pos.mpr hy
  have := sub_pos.mpr hx
  have := sub_pos.mpr (hx.trans hy)
  positivity

theorem kernel (hw : 0 < w) (hu : 0 < u) (hx : u < x) (hy : x < y)
    (hz : y < z) (hz1 : z < 1) (r : ℝ) :
    Xc x y z r u / (w+k u z) + Yc x y z r u / (w+k u x) ≤
      1/(w+k u y) + Zc x y z r u := by
  have hy1 := hz.trans hz1
  have hx1 := hy.trans hy1
  have uy := hx.trans hy
  have uz := uy.trans hz
  have xz := hy.trans hz
  have u0 := sub_pos.mpr (hx.trans hx1)
  have ux₀ := sub_pos.mpr hx
  have uy₀ := sub_pos.mpr uy
  have uz₀ := sub_pos.mpr uz
  have hx₀ := sub_pos.mpr hx1
  have hy₀ := sub_pos.mpr hy1
  have xz₀ := sub_pos.mpr xz
  let s := r*(x-u)*(y-u)*(z-u)/(1-u)
  have b := kernel_aux hw (k_pos hu uz hz1) (k_lt hu uy hz hz1) (k_lt hu hx hy hy1) s
  rw [show k u z - k u y = -(k u y-k u z) by ring, k_sub hu hx hy,
    k_sub hu uy hz, k_sub hu hx xz] at b
  unfold Xc Yc Zc
  simp only [s, k] at b ⊢
  convert b using 2 <;> field_simp
  ring

theorem coeff (hu : 0 < u) (hx : u < x) (hy : x < y) (hz : y < z)
    (hz1 : z < 1) (hr : 0 ≤ r) :
    0 ≤ Xc x y z r u ∧ 0 ≤ Yc x y z r u ∧ 0 ≤ Zc x y z r u ∧
      1 ≤ Xc x y z r u + Yc x y z r u := by
  have uy₀ := sub_pos.mpr (hx.trans hy)
  have uz₀ := sub_pos.mpr (hx.trans (hy.trans hz))
  have ux₀ := sub_pos.mpr hx
  have xz₀ := sub_pos.mpr (hy.trans hz)
  have xy₀ := sub_pos.mpr hy
  have yz₀ := sub_pos.mpr hz
  have z₀ := sub_pos.mpr hz1
  have y₀ := sub_pos.mpr (hz.trans hz1)
  have x₀ := sub_pos.mpr (hy.trans (hz.trans hz1))
  unfold Xc Yc Zc
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  rw [← sub_nonneg]
  have u₀ := sub_pos.mpr (hx.trans (hy.trans (hz.trans hz1)))
  have hh : 0 ≤ ((1-z)*(y-x)*(r*u*(z-y)*(x-u))^2 +
      (1-x)*(z-y)*(r*u*(y-x)*(z-u))^2 +
      2*r*u*(y-x)*(z-y)*(z-x)*(1-u)) / ((1-y)*(z-x)) := by positivity
  convert hh using 1
  field_simp
  ring


variable {I : Finset ℕ} {v : ℕ → ℝ} {δ s : ℝ}

theorem depth_lower (H : Data I v δ u s) (hx : u < x) (hy : x < y) (hz : y < z)
    (hz1 : z ≤ 1-s) (hr : 0 ≤ r) :
    Xc x y z r u * (F δ z - F δ u) + Yc x y z r u * (F δ x - F δ u) -
      (F δ y - F δ u) - Zc x y z r u * P δ u ≤ D I v δ u y := by
  have z1 : z < 1 := by linarith [H.hu,H.hus]
  have hs := Finset.sum_le_sum (s := I) (f := fun j =>
    Xc x y z r u * (W v j / (v j + k u z)) +
      Yc x y z r u * (W v j / (v j + k u x)))
    (g := fun j => W v j / (v j + k u y) + Zc x y z r u * W v j) (by
      intro j hj
      obtain ⟨vj,vj1⟩ := H.hv j hj
      have wp : 0 < W v j := mul_pos vj (sub_pos.mpr vj1)
      convert mul_le_mul_of_nonneg_left (kernel vj H.hu hx hy hz z1 r) wp.le using 1 <;> ring)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, H.mass] at hs
  change Xc x y z r u * X I v (k u z) + Yc x y z r u * X I v (k u x) ≤
    X I v (k u y) + Zc x y z r u * P δ u at hs
  obtain ⟨xp,yp,_⟩ := coeff H.hu hx hy hz z1 hr
  have dp := mul_nonneg xp (H.depth z (hx.trans (hy.trans hz)) hz1)
  have dq := mul_nonneg yp (H.depth x hx ((hy.trans hz).le.trans hz1))
  unfold D at dp dq ⊢
  linarith only [dp,dq,hs]

end Transpose.Robin.Mid
