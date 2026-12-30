module

public import Transpose.Comparison.Robin.Sources
public import Transpose.Comparison.Robin.Gain

@[expose] public section

/-! Exact finite variations. All sums retain every tied record. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
open Finset MeasureTheory
variable {I : Type} [Fintype I] {d e : Hills I} {x : ℝ}

def correction (d e : Hills I) (x : ℝ) :=
  ∑ i ∈ d.Z x, d.γ i * (2*(e.top i-d.top i)+((e.h x-d.h x)^2-(e.top i-d.top i)^2)/2)

theorem packet_change (h : d.Stable e x) (i : I) :
    (∫ t in e.h x..e.top i, e.packet (e.fit-d.fit) i t) =
      (e.γ i-d.γ i)*Φ (e.top i-e.h x) + (e.top i-e.h x)*(d.γ i*(e.top i-d.top i)) := by
  have he : e.packet (e.fit-d.fit) i = fun t =>
      (e.γ i-d.γ i)*(e.top i+2-t) + d.γ i*(e.top i-d.top i) :=
    funext (packet_eq h.1 i)
  have hi : IntervalIntegrable (fun t => (e.γ i-d.γ i)*(e.top i+2-t))
      volume (e.h x) (e.top i) := by apply Continuous.intervalIntegrable;fun_prop
  rw [he,intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_const_mul,
    phi_val,intervalIntegral.integral_const,smul_eq_mul]

theorem upper_change (h : d.Stable e x) :
    e.upper x - d.upper x = e.band x (e.fit-d.fit) + d.correction e x -
      d.U x (d.h x) (d.h x) * (e.h x-d.h x) := by
  have he : e.upper x = ∑ i ∈ e.Z x, e.γ i * Φ (e.top i-e.h x) := rfl
  have hd : d.upper x = ∑ i ∈ d.Z x, d.γ i * Φ (d.top i-d.h x) := rfl
  have hu : d.U x (d.h x) (d.h x) = ∑ i ∈ d.Z x, d.γ i * (d.hi i-d.h x) := d.U_eq ..
  rw [he,hd,band_sum,correction,hu,←h.2,sum_mul,←sum_sub_distrib,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [packet_change h,Φ,Φ,hi]
  ring

theorem H_change (h : d.Stable e x) (hr : d.rev.Stable e.rev (-x)) :
    e.H x - d.H x = d.w x*(e.h x-d.h x) + d.correction e x -
      d.rev.correction e.rev (-x) + e.gain x (e.fit-d.fit) := by
  have hu := upper_change h
  have hl := upper_change hr
  rw [rv,rv] at hl
  rw [H,H,w,gain_def,flip_diff,map_neg]
  linarith only [hu,hl]

structure Consistent (d e : Hills I) (x : ℝ) : Prop where
  coord : d.a = e.a
  order : ∀ i j, d.top i ≤ d.top j ↔ e.top i ≤ e.top j
  center : ∀ i, d.h x ≤ d.top i ↔ e.h x ≤ e.top i

theorem Consistent.prev (h : d.Consistent e x) : d.prev = e.prev := by
  funext i
  cases he : d.prev i with
  | none =>
    symm
    apply e.latest_none.mpr
    intro k hk
    apply lt_of_not_ge
    intro ht
    exact (d.latest_none.mp he k (by rw [h.coord];exact hk)).not_ge ((h.order i k).mpr ht)
  | some j =>
    symm
    obtain ⟨h1,h2,h3⟩ := d.latest_some.mp he
    apply e.latest_some.mpr
    rw [h.coord] at h1 h3
    exact ⟨h1,(h.order i j).mp h2,fun k hk ht => h3 k hk ((h.order i k).mpr ht)⟩

theorem Consistent.same (h : d.Consistent e x) : d.Stable e x := by
  refine ⟨h.prev,?_⟩
  ext i
  rw [Z,Z,mem_chain,mem_chain,h.center,Record,Record,h.coord]
  simp only [h.order]

end Transpose.Robin.Fit.Hills
