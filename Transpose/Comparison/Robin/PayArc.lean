module

public import Transpose.Comparison.Robin.PayData
public import Transpose.Comparison.Robin.SigDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! Contributions supported on a single excursion interval.
The signed curvature term is absorbed into an exact derivative. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Transpose.Robin.Pay
open MeasureTheory Real Filter Set
open Transpose.Robin.Sig
open scoped Topology
variable {I K : Type}
variable {n i j : ℕ} {r : Marks} {a b x y z : ℝ}
variable {H : ℝ → ℝ}

def speed (a b z : ℝ) := 4*q a z*q b z-g a b z*baseSlope a b z
def excess (H : ℝ → ℝ) (a b z : ℝ) := baseSlope a b z - deriv H z
def topPiece (H : ℝ → ℝ) (a b x z : ℝ) :=
  -(2+H x-H z)*speed a b z - excess H a b z*Sig.T a b z
def botPiece (H : ℝ → ℝ) (a b y z : ℝ) :=
  -(2+H z-H y)*speed a b z + excess H a b z*Sig.T a b z
def Jr (a b z : ℝ) := J a b z + 4*Sig.T a b z

theorem base_cont (a b : ℝ) : Continuous (baseSlope a b) :=
  continuous_const.sub (((q_cont a).add (q_cont b)).const_mul _)

theorem speed_cont (a b : ℝ) : Continuous (speed a b) :=
  (((q_cont a).const_mul _).mul (q_cont b)).sub ((g_cont a b).mul (base_cont a b))

theorem top_cont (h0 : Continuous H) (h1 : Continuous (deriv H)) :
    Continuous (topPiece H a b x) := by
  unfold topPiece excess
  exact (((continuous_const.sub h0).neg).mul (speed_cont a b)).sub
    (((base_cont a b).sub h1).mul (T_cont a b))

theorem bot_cont (h0 : Continuous H) (h1 : Continuous (deriv H)) :
    Continuous (botPiece H a b y) := by
  unfold botPiece excess
  exact ((((continuous_const.add h0).sub continuous_const).neg).mul (speed_cont a b)).add
    (((base_cont a b).sub h1).mul (T_cont a b))

theorem top_has (hd : Differentiable ℝ H) (a b x z : ℝ) :
    HasDerivAt (fun t => J a b t + (H t-H x)*Sig.T a b t) (topPiece H a b x z) z := by
  convert (J_has a b z).add (((hd z).hasDerivAt.sub_const (H x)).mul (T_has a b z)) using 1
  unfold topPiece speed excess
  ring

theorem bot_has (hd : Differentiable ℝ H) (a b y z : ℝ) :
    HasDerivAt (fun t => -Jr a b t - (H t-H y)*Sig.T a b t) (botPiece H a b y z) z := by
  have hd0 := ((J_has a b z).add ((T_has a b z).const_mul 4)).neg
  convert hd0.sub (((hd z).hasDerivAt.sub_const (H y)).mul (T_has a b z)) using 1
  · rfl
  unfold botPiece speed excess
  ring

theorem top_eval (hd : Differentiable ℝ H) (h1 : Continuous (deriv H))
    (he : H x = H y) (a b : ℝ) :
    (∫ z in x..y, topPiece H a b x z) = J a b y - J a b x := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => top_has hd a b x z)
    ((top_cont hd.continuous h1).intervalIntegrable _ _)]
  rw [he]
  ring

theorem bot_eval (hd : Differentiable ℝ H) (h1 : Continuous (deriv H))
    (he : H x = H y) (a b : ℝ) :
    (∫ z in x..y, botPiece H a b y z) = Jr a b x - Jr a b y := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => bot_has hd a b y z)
    ((bot_cont hd.continuous h1).intervalIntegrable _ _)]
  rw [he]
  ring

theorem window_eq (f : ℝ → ℝ) (x y : ℝ) :
    (fun z => window x y z * f z) = (Ioo x y).indicator f := by
  ext z
  by_cases hz : z ∈ Ioo x y <;> simp [window,Set.indicator,hz]

theorem win_int {f : ℝ → ℝ} (hf : Continuous f) (x y : ℝ) :
    Integrable (fun z => window x y z * f z) := by
  rw [window_eq]
  exact (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo

theorem win_eval {f : ℝ → ℝ} (hxy : x ≤ y) :
    (∫ z, window x y z * f z) = ∫ z in x..y, f z := by
  rw [window_eq, integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hxy]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc

variable {U : Family I} {V : Family K} {u : I → ℝ} {v : K → ℝ}
variable {f : ℝ → ℝ}

theorem tf_eq (hu : Choice U u) (k : I) (z : ℝ) :
    topFactor U H u k z =
    U.γ k * (2*window (U.x k) (U.y k) z +
      (H (U.x k)-H (u k))/2 * window (U.x k) (u k) z) := by
  unfold topFactor coef window
  simp only [mem_Ioo]
  have hm := (hu k).2
  split_ifs <;> first | ring1 | grind

theorem bf_eq (hv : Choice V v) (k : K) (z : ℝ) :
    botFactor V H v k z =
    V.γ k * (2*window (V.x k) (V.y k) z +
      (H (v k)-H (V.y k))/2 * window (v k) (V.y k) z) := by
  unfold botFactor coef window
  simp only [mem_Ioo]
  have hm := (hv k).1
  split_ifs <;> first | ring1 | grind

theorem tf_mul (hu : Choice U u) (k : I) :
    (fun z => f z * topFactor U H u k z) = (fun z => U.γ k *
      (2*(window (U.x k) (U.y k) z * f z) +
      (H (U.x k)-H (u k))/2 * (window (U.x k) (u k) z * f z))) := by
  ext z
  rw [tf_eq hu]
  ring

theorem bf_mul (hv : Choice V v) (k : K) :
    (fun z => f z * botFactor V H v k z) = (fun z => V.γ k *
      (2*(window (V.x k) (V.y k) z * f z) +
      (H (v k)-H (V.y k))/2 * (window (v k) (V.y k) z * f z))) := by
  ext z
  rw [bf_eq hv]
  ring

theorem tf_int (hu : Choice U u) (hf : Continuous f) (k : I) :
    Integrable (fun z => f z * topFactor U H u k z) := by
  rw [tf_mul hu]
  exact (((win_int hf _ _).const_mul _).add ((win_int hf _ _).const_mul _)).const_mul _

theorem bf_int (hv : Choice V v) (hf : Continuous f) (k : K) :
    Integrable (fun z => f z * botFactor V H v k z) := by
  rw [bf_mul hv]
  exact (((win_int hf _ _).const_mul _).add ((win_int hf _ _).const_mul _)).const_mul _

theorem tf_eval (hu : Choice U u) (hf : Continuous f) (k : I) :
    (∫ z, f z * topFactor U H u k z) =
    U.γ k * (2*(∫ z in U.x k..U.y k, f z) +
      (H (U.x k)-H (u k))/2 * (∫ z in U.x k..u k, f z)) := by
  have h1 := (hu k).1
  have h2 := h1.trans (hu k).2
  rw [tf_mul hu,integral_const_mul,integral_add ((win_int hf _ _).const_mul _)
    ((win_int hf _ _).const_mul _),integral_const_mul,integral_const_mul,
    win_eval h2,win_eval h1]

theorem bf_eval (hv : Choice V v) (hf : Continuous f) (k : K) :
    (∫ z, f z * botFactor V H v k z) =
    V.γ k * (2*(∫ z in V.x k..V.y k, f z) +
      (H (v k)-H (V.y k))/2 * (∫ z in v k..V.y k, f z)) := by
  have h1 := (hv k).2
  have h2 := (hv k).1.trans h1
  rw [bf_mul hv,integral_const_mul,integral_add ((win_int hf _ _).const_mul _)
    ((win_int hf _ _).const_mul _),integral_const_mul,integral_const_mul,
    win_eval h2,win_eval h1]

end Transpose.Robin.Pay
