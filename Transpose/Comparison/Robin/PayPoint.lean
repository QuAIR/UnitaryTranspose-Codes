module

public import Transpose.Comparison.Robin.PayInt

@[expose] public section

/-! The pointwise comparison before integrating over the pressure variable. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Transpose.Robin.Pay
open MeasureTheory Real Filter Set
open Transpose.Robin.Sig
open scoped Topology
variable {I K : Type} [Fintype I] [Fintype K]
variable {n i j : ℕ} {r : Marks} {a b x y z : ℝ}

variable {H : ℝ → ℝ} {U : Family I} {V : Family K} {u : I → ℝ} {v : K → ℝ}

def topTerm (U : Family I) (H : ℝ → ℝ) (a b : ℝ) (u : I → ℝ) (k : I) (z : ℝ) :=
  coef U k z * topPiece H a b (U.x k) z +
  4*c a b^2*g a b (U.x k)*(g a b z*topFactor U H u k z)
def botTerm (V : Family K) (H : ℝ → ℝ) (a b : ℝ) (v : K → ℝ) (k : K) (z : ℝ) :=
  coef V k z * botPiece H a b (V.y k) z +
  4*c a b^2*g a b (V.y k)*(g a b z*botFactor V H v k z)
def bench (U : Family I) (V : Family K) (H : ℝ → ℝ) (a b : ℝ)
    (u : I → ℝ) (v : K → ℝ) (z : ℝ) :=
  speed a b z + (∑ k, topTerm U H a b u k z) + ∑ k, botTerm V H a b v k z

omit [Fintype I] in
theorem coef_pos (h : ∀ k, 0 ≤ U.γ k) (k : I) (z : ℝ) : 0 ≤ coef U k z := by
  unfold coef window
  split <;> simp [h]

omit [Fintype I] in
theorem tf_pos (ht : Top U H) (hu : Choice U u) (k : I) (z : ℝ) :
    0 ≤ topFactor U H u k z := by
  unfold topFactor
  apply mul_nonneg (coef_pos ht.pos k z)
  split <;> linarith [ht.dom k (u k) (hu k)]

omit [Fintype K] in
theorem bf_pos (hb : Bot V H) (hv : Choice V v) (k : K) (z : ℝ) :
    0 ≤ botFactor V H v k z := by
  unfold botFactor
  apply mul_nonneg (coef_pos hb.pos k z)
  split <;> linarith [hb.dom k (v k) (hv k)]

theorem residual_id (U : Family I) (V : Family K) (H : ℝ → ℝ) (a b z : ℝ) :
    speed a b z + (∑ k, coef U k z * topPiece H a b (U.x k) z) +
      (∑ k, coef V k z * botPiece H a b (V.y k) z) =
    weight U V H z * speed a b z - slope U V z * (excess H a b z*Sig.T a b z) := by
  have hu : (∑ k, coef U k z * topPiece H a b (U.x k) z) =
      -(∑ k, coef U k z*(2+H (U.x k)-H z))*speed a b z -
      (∑ k, coef U k z)*(excess H a b z*Sig.T a b z) := by
    rw [neg_mul,Finset.sum_mul,Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by unfold topPiece; ring
  have hv : (∑ k, coef V k z * botPiece H a b (V.y k) z) =
      -(∑ k, coef V k z*(2+H z-H (V.y k)))*speed a b z +
      (∑ k, coef V k z)*(excess H a b z*Sig.T a b z) := by
    rw [neg_mul,Finset.sum_mul,Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by unfold botPiece; ring
  rw [hu,hv]
  unfold weight slope
  ring

theorem residual_le (hs : 0 ≤ excess H a b z)
    (hw : 2*|slope U V z| ≤ weight U V H z) :
    g a b z * weight U V H z * deriv H z +
      (speed a b z + (∑ k, coef U k z * topPiece H a b (U.x k) z) +
        ∑ k, coef V k z * botPiece H a b (V.y k) z) ≤
      4*q a z*q b z * weight U V H z := by
  rw [residual_id]
  have hh : 0 ≤ weight U V H z*g a b z + slope U V z*Sig.T a b z := by
    have h1 := mul_le_mul_of_nonneg_left (T_abs a b z) (abs_nonneg (slope U V z))
    rw [← abs_mul] at h1
    linarith only [neg_le_abs (slope U V z*Sig.T a b z), h1,
      mul_le_mul_of_nonneg_right hw (g_pos a b z).le]
  have he := mul_nonneg hs hh
  unfold speed excess at *
  linarith only [he]

theorem pair_product {t d : ℝ} (_ht : 0 ≤ t) (hd : 0 ≤ d) (a b x z : ℝ) :
    2*t*(4*c a b^2*g a b x*(g a b z*d)) ≤
    t^2*q a z*(4*(q b x*d)) + q b z*(4*(q a x*d)) := by
  have hA : 0 < q a z*q b x := mul_pos (q_pos _ _) (q_pos _ _)
  have hB : 0 < q b z*q a x := mul_pos (q_pos _ _) (q_pos _ _)
  have hC : 0 < c a b^2*g a b x*g a b z :=
    mul_pos (mul_pos (sq_pos_of_pos (c_pos _ _)) (g_pos _ _ _)) (g_pos _ _ _)
  have h2 : (q a z*q b x)*(q b z*q a x) = (c a b^2*g a b x*g a b z)^2 := by
    rw [show (q a z*q b x)*(q b z*q a x) = (q a z*q b z)*(q a x*q b x) by ring,
      q_pair,q_pair]
    ring
  have hm : 2*t*(c a b^2*g a b x*g a b z) ≤ t^2*(q a z*q b x)+q b z*q a x := by
    by_contra! hbad
    have he := pow_lt_pow_left₀ hbad (by positivity) (by norm_num : 2 ≠ 0)
    linarith only [he,sq_nonneg (t^2*(q a z*q b x)-q b z*q a x),
      congrArg (fun y => 4*t^2*y) h2]
  linarith only [mul_le_mul_of_nonneg_right hm hd]

theorem pair_sum {t : ℝ} (ht : 0 ≤ t) (d ξ : I → ℝ) (hd : ∀ k, 0 ≤ d k)
    (a b z : ℝ) :
    2*t*(∑ k, 4*c a b^2*g a b (ξ k)*(g a b z*d k)) ≤
    t^2*q a z*(4*(∑ k, q b (ξ k)*d k)) + q b z*(4*(∑ k, q a (ξ k)*d k)) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => pair_product ht (hd k) a b (ξ k) z

theorem direct {t : ℝ} (_ht : 0 ≤ t) (hw : 2*|slope U V z| ≤ weight U V H z)
    (a b : ℝ) :
    2*t*(4*q a z*q b z * weight U V H z) ≤
    t^2*q a z*(4*q b z * weight U V H z) + q b z*(4*q a z * weight U V H z) := by
  have h0 : 0 ≤ weight U V H z := by linarith [abs_nonneg (slope U V z)]
  linarith only [mul_nonneg (sq_nonneg (t-1))
    (mul_nonneg (mul_nonneg (q_pos a z).le (q_pos b z).le) h0)]

theorem local_bound {t : ℝ} (ht : 0 ≤ t) (hU : Top U H) (hV : Bot V H)
    (hu : Choice U u) (hv : Choice V v) (hs : 0 ≤ excess H a b z)
    (hw : 2*|slope U V z| ≤ weight U V H z) :
    2*t*(g a b z * weight U V H z * deriv H z + bench U V H a b u v z) ≤
    t^2*(q a z*response U V H b u v z) + q b z*response U V H a u v z := by
  have h1 := mul_le_mul_of_nonneg_left (residual_le hs hw) (show 0 ≤ 2*t by positivity)
  have h2 := direct ht hw a b
  have h3 := pair_sum ht (fun k => topFactor U H u k z) U.x (fun k => tf_pos hU hu k z) a b z
  have h4 := pair_sum ht (fun k => botFactor V H v k z) V.y (fun k => bf_pos hV hv k z) a b z
  unfold bench topTerm botTerm response
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith only [h1,h2,h3,h4]

end Transpose.Robin.Pay
