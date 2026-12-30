module

public import Transpose.Comparison.Robin.Spend

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
open Filter
open scoped Topology
variable {I : Type} [Fintype I] {d e : Hills I} {x t : ℝ} {r : ℝ → ℝ} {u v : I → ℝ}

structure Perturb (d e : Hills I) (x : ℝ) (u : I → ℝ) (r : ℝ → ℝ) (t : ℝ) : Prop where
  stable : d.Consistent e x
  center : e.h x-d.h x = t*r x
  top : ∀ i, e.top i = d.top i + t*r (d.a i)
  point : ∀ i, e.h (u i) = d.h (u i) + t*r (u i)

def cost (d : Hills I) (x : ℝ) (u : I → ℝ) (r : ℝ → ℝ) (t : ℝ) :=
  ∑ i ∈ d.Z x, d.γ i * (r (d.a i) *
    (2 + if x < u i then (d.top i + t*r (d.a i) - (d.h (u i) + t*r (u i)))/2 else 0) +
    t*((r x)^2 - (r (d.a i))^2)/2)

def refl (r : ℝ → ℝ) (x : ℝ) := -r (-x)

def total (d : Hills I) (x : ℝ) (u v : I → ℝ) (r : ℝ → ℝ) (t : ℝ) :=
  d.w x * r x + d.cost x u r t - d.rev.cost (-x) v (refl r) t

theorem cost_cont (d : Hills I) (x : ℝ) (u : I → ℝ) (r : ℝ → ℝ) :
    Continuous (d.cost x u r) := by
  unfold cost
  apply continuous_finsetSum
  intro i _
  split_ifs <;> fun_prop

theorem total_cont (d : Hills I) (x : ℝ) (u v : I → ℝ) (r : ℝ → ℝ) :
    Continuous (d.total x u v r) :=
  (continuous_const.add (d.cost_cont x u r)).sub (d.rev.cost_cont (-x) v (refl r))

theorem cost_zero (d : Hills I) (x : ℝ) (u : I → ℝ) (r : ℝ → ℝ) :
    d.cost x u r 0 = ∑ i ∈ d.Z x, d.γ i * (r (d.a i) * (2 + d.bonus x u i)) := by
  simp [cost,bonus]

theorem cost_scale (d : Hills I) (x : ℝ) (u : I → ℝ) (r : ℝ → ℝ) (l : ℝ) :
    d.cost x u (fun z => l*r z) 0 = l * d.cost x u r 0 := by
  rw [cost_zero,cost_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem total_scale (d : Hills I) (x : ℝ) (u v : I → ℝ) (r : ℝ → ℝ) (l : ℝ) :
    d.total x u v (fun z => l*r z) 0 = l * d.total x u v r 0 := by
  have he : refl (fun z => l*r z) = fun z => l*refl r z := by
    funext y;unfold refl;ring
  rw [total,he,cost_scale,cost_scale,total]
  ring

theorem rate_change (h : d.Perturb e x u r t) (σ : ℝ) :
    d.rightSide e x σ u = t * σ * d.cost x u r t := by
  rw [rightSide,cost,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [bonus,h.top,h.point,h.center]
  split_ifs <;> ring

theorem rate_lower (h : d.Perturb e x u r t) (hr : d.rev.Perturb e.rev (-x) v (refl r) t)
    (hu : d.Inside u) (hv : d.rev.Inside v) (hp : d.h ≤ e.h) :
    t*d.total x u v r t ≤ e.H x - d.H x := by
  have hh := total_lower h.stable hr.stable hu hv hp
  rw [rate_change h,rate_change hr,h.center] at hh
  rw [total]
  linarith only [hh]

end Transpose.Robin.Fit.Hills
