module

public import Transpose.Comparison.Robin.Motion

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
open Set Filter
open scoped Topology
variable {I : Type} [Fintype I] {d : Hills I} {x c : ℝ}
variable {r G : ℝ → ℝ} {u v : I → ℝ} {F : ℝ → ℝ → ℝ}

theorem direction (hi : d.Ties r) (hj : d.rev.Ties (refl r)) (hx : d.Away x)
    (hy : d.rev.Away (-x)) (hu : d.Inside u) (hv : d.rev.Inside v)
    (hf : ∀ p, 0 ≤ r p) (he : d.Adequate F r)
    (hg : ∀ t, ∀ e : Hills I, e.h ≤ F t → e.H x ≤ G t) (hc : c < d.total x u v r 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), c ≤ (G t - d.H x) / t := by
  have hl : Tendsto (d.total x u v r) (𝓝[>] (0:ℝ)) (𝓝 (d.total x u v r 0)) :=
    (d.total_cont x u v r).continuousWithinAt
  filter_upwards [hl.eventually_const_lt hc,both hi hj hx hy u v hf he,self_mem_nhdsWithin]
    with t ht he hp
  obtain ⟨e,h1,h2,h3,h4⟩ := he
  rw [le_div_iff₀ hp,mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left ht.le (le_of_lt hp))
    ((rate_lower h3 h4 hu hv h1).trans (sub_le_sub (hg t e h2) le_rfl))

theorem lower_right (hi : d.Ties r) (hj : d.rev.Ties (refl r)) (hx : d.Away x)
    (hy : d.rev.Away (-x)) (hu : d.Inside u) (hv : d.rev.Inside v)
    (hf : ∀ p, 0 ≤ r p) (he : ∀ l : ℝ, 0 < l → l < 1 → d.Adequate F (fun z => l*r z))
    (hg : ∀ t, ∀ e : Hills I, e.h ≤ F t → e.H x ≤ G t) (hc : c < d.total x u v r 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), c ≤ (G t - d.H x) / t := by
  let D := d.total x u v r 0
  have hl : Tendsto (fun l : ℝ => l*D) (𝓝[<] (1:ℝ)) (𝓝 D) := by
    have heq : Tendsto (fun l : ℝ => l*D) (𝓝[<] (1:ℝ)) (𝓝 (1*D)) :=
      (continuous_id'.mul continuous_const).continuousWithinAt
    rwa [one_mul] at heq
  have hpos : ∀ᶠ l in 𝓝[<] (1:ℝ), 0 < l :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨l,h1,h2,h3⟩ := ((hl.eventually_const_lt hc).and (hpos.and eventually_mem_nhdsWithin)).exists
  apply direction _ _ hx hy hu hv (fun p => mul_nonneg h2.le (hf p)) (he l h2 h3) hg
  · rw [total_scale];exact h1
  · intro i j e
    exact congrArg (l * ·) (hi i j e)
  · intro i j e
    have hk := hj i j e
    unfold refl at hk ⊢
    exact congrArg (fun z => -(l*z)) (neg_inj.mp hk)

end Transpose.Robin.Fit.Hills
