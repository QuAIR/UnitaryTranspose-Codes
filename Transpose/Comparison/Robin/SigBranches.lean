module

public import Transpose.Comparison.Robin.SigShape

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig
open Set Filter
open scoped Topology

namespace Shape

abbrev TopIndex (f : ℝ → ℝ) := {x | IsLocalMax f x}

variable {f : ℝ → ℝ} (S : Shape f)

def bottom (i : TopIndex f) := (S.first_min i.property).choose

theorem lowest (i : TopIndex f) :
    IsLocalMin f (S.bottom i) ∧ i.val < S.bottom i ∧
    ∀ y, IsLocalMin f y → i.val < y → S.bottom i ≤ y :=
  (S.first_min i.property).choose_spec

theorem fall (i : TopIndex f) : StrictAntiOn f (Icc i.val (S.bottom i)) := by
  intro a ha b hb hab
  have ib := ha.1.trans_lt hab
  by_contra! bad
  have ht : ∃ y ∈ Ioo i.val b, f y ≤ f i.val ∧ f y ≤ f b := by
    rcases le_or_gt (f a) (f i.val) with h|h
    · rcases ha.1.eq_or_lt with e|e
      · obtain ⟨y,hy,hf⟩ := S.downstep i.property ib
        exact ⟨y,hy,hf.le,hf.le.trans (by rw [e];exact bad)⟩
      exact ⟨a,⟨e,hab⟩,h,bad⟩
    obtain ⟨y,hy,hf⟩ := S.downstep i.property ib
    exact ⟨y,hy,hf.le,(hf.trans h).le.trans bad⟩
  obtain ⟨y,hy,h₁,h₂⟩ := ht
  obtain ⟨z,hz,mz,_⟩ := S.min_inside hy.1 hy.2 h₁ h₂
  exact not_lt.mpr ((S.lowest i).2.2 _ mz hz.1) (hz.2.trans_le hb.2)

theorem disjoint {i j : TopIndex f} (hij : i.val < j.val) :
    S.bottom i < j.val := by
  by_contra! h
  obtain ⟨a,ha,e⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (show {x | f x ≤ f j.val} ∈ 𝓝[<] j.val from mem_nhdsWithin_of_mem_nhds j.property)
  obtain ⟨w,hw,wj⟩ := exists_between (max_lt hij (show a < j.val from ha))
  obtain ⟨iw,aw⟩ := max_lt_iff.mp hw
  have hl : f w ≤ f j.val := e ⟨aw,wj⟩
  exact (not_lt.mpr hl) (S.fall i ⟨iw.le,wj.le.trans h⟩ ⟨hij.le,h⟩ wj)

include S in
theorem cut {x y t : ℝ} (hxy : x < y) (hx : t ≤ f x) (hy : f y ≤ t) :
    ∃ i : TopIndex f, i.val < y ∧ x < S.bottom i ∧ t ≤ f i.val ∧ f (S.bottom i) ≤ t := by
  obtain ⟨l,lx,hl⟩ := S.left x
  obtain ⟨a,ha,ma,xa⟩ := S.max_inside lx hxy hl.le (hy.trans hx)
  have fin : {z | IsLocalMax f z ∧ z < y ∧ t ≤ f z}.Finite :=
    S.maxfin.subset fun _ h => h.1
  obtain ⟨z,⟨mz,zy,tz⟩,last⟩ := fin.exists_maximal ⟨a,ma,ha.2,hx.trans xa⟩
  let i : TopIndex f := ⟨z,mz⟩
  obtain ⟨mb,zb,_⟩ := S.lowest i
  refine ⟨i,zy,?_,tz,?_⟩
  · by_contra! bx
    have by' := bx.trans_lt hxy
    have bad : ∃ q ∈ Ioo (S.bottom i) y, f (S.bottom i) ≤ f q ∧ t ≤ f q := by
      rcases le_or_gt t (f (S.bottom i)) with h|h
      · obtain ⟨q,hq,hb⟩ := S.upstep mb by'
        exact ⟨q,hq,hb.le,h.trans hb.le⟩
      have btx : S.bottom i < x := lt_of_le_of_ne bx (by
        intro he
        rw [he] at h
        exact (not_lt.mpr hx) h)
      exact ⟨x,⟨btx,hxy⟩,h.le.trans hx,hx⟩
    obtain ⟨q,hq,hb,hf⟩ := bad
    obtain ⟨w,hw,mw,hg⟩ := S.max_inside hq.1 hq.2 hb (hy.trans hf)
    have zw := zb.trans hw.1
    exact (not_le.mpr zw) (last ⟨mw,hw.2,hf.trans hg⟩ zw.le)
  rcases lt_or_ge (S.bottom i) y with hl|hl
  · by_contra! ht
    obtain ⟨q,hq,hb⟩ := S.upstep mb hl
    have hf := ht.trans hb
    obtain ⟨w,hw,mw,hg⟩ := S.max_inside hq.1 hq.2 hb.le (hy.trans hf.le)
    have zw := zb.trans hw.1
    exact (not_le.mpr zw) (last ⟨mw,hw.2,hf.le.trans hg⟩ zw.le)
  exact (S.fall i).antitoneOn ⟨zy.le,hl⟩ ⟨zb.le,le_rfl⟩ hl |>.trans hy

def hills : Fit.Hills (TopIndex f) where
  h := f
  a := Subtype.val
  b := S.bottom
  span i := (S.lowest i).2.1
  sep := by
    intro i j hij
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Subtype.ext h)) with h|h
    · exact Or.inl (S.disjoint h)
    exact Or.inr (S.disjoint h)
  fall := S.fall
  cut := by intro x y t; exact S.cut

end Shape
end Transpose.Robin.Sig
