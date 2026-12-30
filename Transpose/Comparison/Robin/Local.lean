module

public import Transpose.Comparison.Robin.Dress

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
open Set Filter
open scoped Topology
variable {I : Type} [Fintype I] (d : Hills I) {S : Set ℝ} {x p : ℝ}
variable {F : ℝ → ℝ → ℝ} {r : ℝ → ℝ}

def Adequate (d : Hills I) (F : ℝ → ℝ → ℝ) (r : ℝ → ℝ) : Prop :=
  (∀ᶠ t in 𝓝[>] (0:ℝ), d.h ≤ F t) ∧ ∀ p : ℝ, ∃ A ∈ 𝓝 p,
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ A, d.h x + t * r p ≤ F t x

theorem localize (c : ℝ) {A : Set ℝ} (h : A ∈ 𝓝 p) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∉ A, ∃ z ∈ uIcc p x, t*c - |d.h z - d.h p|/2 ≤ 0 := by
  obtain ⟨l,u,⟨h1,h2⟩,h3⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  have aux (z : ℝ) (hz : d.h z ≠ d.h p) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), t*c - |d.h z - d.h p|/2 ≤ 0 := by
    have ht : Tendsto (fun t : ℝ => t*c) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have he : Tendsto (fun t : ℝ => t*c) (𝓝[>] (0:ℝ)) (𝓝 (0*c)) :=
        (continuous_id'.mul continuous_const).continuousWithinAt
      rwa [zero_mul] at he
    exact (ht.eventually_lt_const (half_pos (abs_pos.mpr (sub_ne_zero.mpr hz)))).mono
      (fun _ hx => sub_nonpos.mpr hx.le)
  obtain ⟨a,ha,h4⟩ := (Ioo_infinite h1).exists_notMem_finite (d.level_finite (d.h p))
  obtain ⟨b,hb,h5⟩ := (Ioo_infinite h2).exists_notMem_finite (d.level_finite (d.h p))
  filter_upwards [aux a h4,aux b h5] with t ht hu
  intro x hx
  rcases le_or_gt x l with hxl|hxl
  · refine ⟨a,?_,ht⟩
    rw [uIcc_comm,uIcc_of_le (hxl.trans h1.le)]
    exact ⟨hxl.trans ha.1.le,ha.2.le⟩
  · have hg := le_of_not_gt (fun he : x < u => hx (h3 ⟨hxl,he⟩))
    refine ⟨b,?_,hu⟩
    rw [uIcc_of_le (h2.le.trans hg)]
    exact ⟨hb.1.le,hb.2.le.trans hg⟩

theorem tilt_le (hs : S.Finite) (hf : d.Adequate F r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (d.tilt (fun x => t*r x) hs).h ≤ F t := by
  have he (p : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, ∃ z ∈ uIcc p x,
      t*r p - |d.h z-d.h p|/2 ≤ F t x-d.h x := by
    obtain ⟨A,hA,ha⟩ := hf.2 p
    filter_upwards [d.localize (r p) hA,ha,hf.1] with t h1 h2 h3
    intro x
    by_cases hx : x ∈ A
    · exact ⟨p,left_mem_uIcc,by rw [sub_self,abs_zero];linarith only [h2 x hx]⟩
    · obtain ⟨z,hz,h⟩ := h1 x hx
      exact ⟨z,hz,h.trans (sub_nonneg.mpr (h3 _))⟩
  filter_upwards [hs.eventually_all.mpr (fun p _ => he p),hf.1] with t ht h
  intro x
  change d.h x + tent d.h (fun y => t*r y) S x ≤ F t x
  rw [add_comm,←le_sub_iff_add_le]
  exact tent_le (sub_nonneg.mpr (h _)) fun p hp => ht p hp x

theorem tilt_eq (hs : S.Finite) (hr : ∀ x, 0 ≤ r x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ S,
      (d.tilt (fun y => t*r y) hs).h x = d.h x + t*r x := by
  refine hs.eventually_all.mpr ?_
  intro x hx
  have ha (p : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∃ z ∈ uIcc p x, t*r p - |d.h z-d.h p|/2 ≤ t*r x := by
    by_cases he : p=x
    · subst p
      exact Eventually.of_forall fun t => ⟨x,left_mem_uIcc,by simp⟩
    · have hc : ({x}ᶜ : Set ℝ) ∈ 𝓝 p := isClosed_singleton.isOpen_compl.mem_nhds he
      filter_upwards [d.localize (r p) hc,self_mem_nhdsWithin] with t ht hp
      obtain ⟨z,hz,h1⟩ := ht x (by simp)
      exact ⟨z,hz,h1.trans (mul_nonneg (le_of_lt hp) (hr x))⟩
  filter_upwards [hs.eventually_all.mpr (fun p _ => ha p),self_mem_nhdsWithin] with t ht hp
  change d.h x + tent d.h (fun y => t*r y) S x = _
  exact congrArg (d.h x + ·) (le_antisymm (tent_le (mul_nonneg (le_of_lt hp) (hr x)) ht)
    (tent_ge (f := d.h) (r := fun y => t*r y) hs hx))

end Transpose.Robin.Fit.Hills
