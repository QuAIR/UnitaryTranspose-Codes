module

public import Transpose.Comparison.Robin.Hills
public import Transpose.Comparison.Robin.SigRoot

@[expose] public section

/-! Extracting the descending branches from the extrema. Finiteness of
the local extrema, continuity and unbounded tails suffice for this step. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig
open Set Filter
open scoped Topology

structure Shape (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  maxfin : {x | IsLocalMax f x}.Finite
  minfin : {x | IsLocalMin f x}.Finite
  left : ∀ x, ∃ l, l < x ∧ f l < f x
  right : ∀ x, ∃ q, x < q ∧ f x < f q

namespace Shape
variable {f : ℝ → ℝ} {a b p : ℝ} (S : Shape f)
include S

theorem min_inside (hap : a < p) (hpb : p < b) (h1 : f p ≤ f a) (h2 : f p ≤ f b) :
    ∃ y ∈ Ioo a b, IsLocalMin f y ∧ f y ≤ f p := by
  have hp : p ∈ Icc a b := ⟨hap.le,hpb.le⟩
  obtain ⟨y,hy,h⟩ := isCompact_Icc.exists_isMinOn ⟨p,hp⟩ S.cont.continuousOn
  by_cases he : f p ≤ f y
  · have hm : IsMinOn f (Icc a b) p := fun _ hv => he.trans (h hv)
    exact ⟨p,⟨hap,hpb⟩,hm.isLocalMin (Icc_mem_nhds hap hpb),le_rfl⟩
  have ay : a < y := lt_of_le_of_ne hy.1 (by rintro rfl; exact he h1)
  have yb : y < b := lt_of_le_of_ne hy.2 (by rintro rfl; exact he h2)
  exact ⟨y,⟨ay,yb⟩,h.isLocalMin (Icc_mem_nhds ay yb),h hp⟩

theorem max_inside (hap : a < p) (hpb : p < b) (h1 : f a ≤ f p) (h2 : f b ≤ f p) :
    ∃ y ∈ Ioo a b, IsLocalMax f y ∧ f p ≤ f y := by
  have hp : p ∈ Icc a b := ⟨hap.le,hpb.le⟩
  obtain ⟨y,hy,h⟩ := isCompact_Icc.exists_isMaxOn ⟨p,hp⟩ S.cont.continuousOn
  by_cases he : f y ≤ f p
  · have hm : IsMaxOn f (Icc a b) p := fun _ hv => (h hv).trans he
    exact ⟨p,⟨hap,hpb⟩,hm.isLocalMax (Icc_mem_nhds hap hpb),le_rfl⟩
  have ay : a < y := lt_of_le_of_ne hy.1 (by rintro rfl; exact he h1)
  have yb : y < b := lt_of_le_of_ne hy.2 (by rintro rfl; exact he h2)
  exact ⟨y,⟨ay,yb⟩,h.isLocalMax (Icc_mem_nhds ay yb),h hp⟩

theorem downstep (ha : IsLocalMax f a) (hab : a < b) :
    ∃ y ∈ Ioo a b, f y < f a := by
  obtain ⟨u,au,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (show {x | f x ≤ f a} ∈ 𝓝[>] a from mem_nhdsWithin_of_mem_nhds ha)
  have h : a < min b u := lt_min hab au
  by_contra! hn
  apply Set.Ioo_infinite h
  apply S.maxfin.subset
  intro x hx
  obtain ⟨xb,xu⟩ := lt_min_iff.mp hx.2
  have hl := hn x ⟨hx.1,xb⟩
  show IsLocalMax f x
  have hm : IsMaxOn f (Ioo a u) x := fun _ hv => (show _ ≤ _ from hu hv).trans hl
  exact hm.isLocalMax (Ioo_mem_nhds hx.1 xu)

theorem upstep (ha : IsLocalMin f a) (hab : a < b) :
    ∃ y ∈ Ioo a b, f a < f y := by
  obtain ⟨u,au,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (show {x | f a ≤ f x} ∈ 𝓝[>] a from mem_nhdsWithin_of_mem_nhds ha)
  have h : a < min b u := lt_min hab au
  by_contra! hn
  apply Set.Ioo_infinite h
  apply S.minfin.subset
  intro x hx
  obtain ⟨xb,xu⟩ := lt_min_iff.mp hx.2
  have hl := hn x ⟨hx.1,xb⟩
  show IsLocalMin f x
  have hm : IsMinOn f (Ioo a u) x := fun _ hv => hl.trans (hu hv)
  exact hm.isLocalMin (Ioo_mem_nhds hx.1 xu)

theorem first_min (ha : IsLocalMax f a) :
    ∃ b, IsLocalMin f b ∧ a < b ∧ ∀ y, IsLocalMin f y → a < y → b ≤ y := by
  obtain ⟨v,av,hv⟩ := S.right a
  obtain ⟨x,⟨ax,xv⟩,hx⟩ := S.downstep ha av
  obtain ⟨y,hy,my,_⟩ := S.min_inside ax xv hx.le (hx.trans hv).le
  have hf : {z | IsLocalMin f z ∧ a < z}.Finite :=
    S.minfin.subset fun _ hz => hz.1
  obtain ⟨b,⟨mb,ab⟩,m⟩ := hf.exists_minimal ⟨y, my,hy.1⟩
  exact ⟨b,mb,ab,fun w hw aw => le_of_not_gt fun l => (not_le.mpr l) (m ⟨hw,aw⟩ l.le)⟩

end Shape
end Transpose.Robin.Sig
