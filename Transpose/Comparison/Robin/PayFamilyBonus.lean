module

public import Transpose.Comparison.Robin.PayFamily
public import Transpose.Comparison.Robin.Rate

@[expose] public section

/-! Excursion intervals for a finite pressure profile. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Transpose.Robin.Fit.Hills
open MeasureTheory Real Filter Set
open scoped Topology Classical
variable {I : Type} [Fintype I] (d : Hills I) {i : I} {x y z : ℝ}

variable {u v : I → ℝ}

theorem upper_inside (hd : d.Ascend) (hu : Pay.Choice d.upperFamily u) : d.Inside u := by
  intro i k hk
  exact d.upperStop_dom hd ⟨hk.1,hk.2.le.trans (hu i).2⟩

theorem lower_inside (hr : d.rev.Ascend) (hv : Pay.Choice d.lowerFamily v) :
    d.rev.Inside (fun i => -v i) := by
  apply d.rev.upper_inside hr
  intro i
  change -d.b i ≤ -v i ∧ -v i ≤ d.rev.upperStop i
  have hh : -d.rev.upperStop i ≤ v i := (hv i).1
  exact ⟨neg_le_neg (hv i).2,by linarith⟩

theorem upper_cost (hd : d.Ascend) (hz : d.Clean z) (r : ℝ → ℝ) (u : I → ℝ) :
    (∑ i, r (d.upperFamily.x i) * Pay.topFactor d.upperFamily d.h u i z) = d.cost z u r 0 := by
  rw [cost_zero,←d.upper_sum hd hz (fun i => r (d.a i) * (2+d.bonus z u i))]
  apply Finset.sum_congr rfl
  intro i _
  unfold Pay.topFactor bonus top
  simp only [upperFamily]
  ring

theorem lower_cost (hr : d.rev.Ascend) (hz : d.rev.Clean (-z)) (r : ℝ → ℝ) (v : I → ℝ) :
    (∑ i, r (d.lowerFamily.y i)*Pay.botFactor d.lowerFamily d.h v i z) =
      -d.rev.cost (-z) (fun i => -v i) (refl r) 0 := by
  rw [cost_zero,←d.lower_sum hr hz
    (fun i => refl r (d.rev.a i) * (2+d.rev.bonus (-z) (fun k => -v k) i)),
    ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold Pay.botFactor bonus refl
  simp only [lowerFamily,rev_top,rv,show d.rev.a i = -d.b i by rfl,
    neg_neg,neg_lt_neg_iff,bot]
  split <;> ring

theorem pay_response (hd : d.Ascend) (hr : d.rev.Ascend) (hz : d.Interior z)
    (a : ℝ) (u v : I → ℝ) :
    Pay.response d.upperFamily d.lowerFamily d.h a u v z =
      d.total z u (fun i => -v i) (fun y => 4*Sig.q a y) 0 := by
  rw [Pay.response,d.pay_weight hd hr hz,d.upper_cost hd hz.1,d.lower_cost hr hz.2,
    d.total_scale z u (fun i => -v i) (Sig.q a) 4,total]
  ring

end Transpose.Robin.Fit.Hills
