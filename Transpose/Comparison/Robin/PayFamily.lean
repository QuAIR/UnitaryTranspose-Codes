module

public import Transpose.Comparison.Robin.PayFamilyEq

@[expose] public section

/-! Excursion intervals for a finite pressure profile. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Transpose.Robin.Fit.Hills
open MeasureTheory Real Filter Set
open scoped Topology Classical
variable {I : Type} [Fintype I] (d : Hills I) {i : I} {x y z : ℝ}

theorem upper_at (hd : d.Ascend) {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f z) (hz : d.Clean (f z))
    (hh : HasDerivAt (fun y => d.h (f y)) a z) :
    HasDerivAt (fun y => d.upper (f y))
      (d.U (f z) (d.h (f z)) (d.h (f z)) * (-a)) z := by
  let A (i : I) (y : ℝ) := d.γ i * Φ (d.top i - d.h (f y))
  let B (i : I) := d.γ i * (d.hi i - d.h (f z)) * (-a)
  have hs (i : I) : HasDerivAt (A i) (B i) z := by
    have ht := hh.const_sub (d.top i)
    convert (((ht.const_mul 2).add ((ht.pow 2).div_const 2)).const_mul (d.γ i)) using 1
    · rfl
    unfold B hi
    ring
  have he : (fun y => d.upper (f y)) =ᶠ[𝓝 z] (fun y => ∑ i ∈ d.Z (f z), A i y) := by
    filter_upwards [hf.eventually (d.z_stable hd hz)] with y hy
    rw [←hy]
    rfl
  rw [U_eq,Finset.sum_mul]
  exact (HasDerivAt.fun_sum (u := d.Z (f z)) (A := A) (A' := B) (fun i _ => hs i)).congr_of_eventuallyEq he

theorem H_at (hd : d.Ascend) (hr : d.rev.Ascend) (hz : d.Interior z)
    {a : ℝ} (hh : HasDerivAt d.h a z) : HasDerivAt d.H (d.w z * a) z := by
  have ht := d.upper_at hd (f := id) continuousAt_id hz.1 hh
  have hv : HasDerivAt (fun y => d.rev.h (-y)) (-a) z := by
    simp only [rv]
    exact hh.neg
  have hb := d.rev.upper_at hr (f := fun y => -y) continuous_neg.continuousAt hz.2 hv
  convert (hh.add ht).sub hb using 1
  · rfl
  simp only [id_eq,w,rv]
  ring

theorem pay_deriv (hd : d.Ascend) (hr : d.rev.Ascend) (hh : Differentiable ℝ d.h) :
    ∀ᵐ z : ℝ, HasDerivAt d.H
      (Pay.weight d.upperFamily d.lowerFamily d.h z * deriv d.h z) z := by
  filter_upwards [d.interior_ae] with z hz
  rw [d.pay_weight hd hr hz]
  exact d.H_at hd hr hz (hh z).hasDerivAt

end Transpose.Robin.Fit.Hills

namespace Transpose.Robin.Sig
open Filter Set
open scoped Topology

theorem hills_ascend (n : ℕ) (r : Marks) : (hills n r).Ascend where
  cont := h_cont n r
  escape i := (shape n r).right ((hills n r).a i)
  loc := hills_max n r

theorem hills_descend (n : ℕ) (r : Marks) : (hills n r).rev.Ascend where
  cont := ((h_cont n r).comp continuous_neg).neg
  escape i := by
    obtain ⟨x,hx,h⟩ := (shape n r).left ((hills n r).b i)
    refine ⟨-x,neg_lt_neg hx,?_⟩
    rw [Fit.Hills.rv,Fit.Hills.rev_top]
    exact neg_lt_neg h
  loc i := by
    have ht : Tendsto (fun y : ℝ => -y) (𝓝 (-(hills n r).b i)) (𝓝 ((hills n r).b i)) := by
      simpa only [neg_neg] using continuous_neg.tendsto (-(hills n r).b i)
    have hf : ∀ᶠ z in 𝓝 ((hills n r).b i), h n r ((hills n r).b i) ≤ h n r z := hills_min n r i
    change ∀ᶠ z in 𝓝 (-(hills n r).b i), -h n r (-z) ≤ (hills n r).rev.h (-(hills n r).b i)
    rw [Fit.Hills.rv,hills_h]
    exact (ht.eventually hf).mono fun _ hz => neg_le_neg hz

theorem hills_diff (n : ℕ) (r : Marks) : Differentiable ℝ (hills n r).h :=
  fun z => (h_has n r z).differentiableAt

end Transpose.Robin.Sig
