module

public import Transpose.Comparison.Robin.SigPressure

@[expose] public section

/-! A pair of tied spatial maxima with distinct parameter derivatives is confined
to one member of a countable family of open boxes. Each such box admits at most
one tying parameter. No extremum needs to vary smoothly. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig.Box
open Set Filter
open scoped Topology

abbrev Port := ℚ × ℚ
abbrev Cell := Port × Port × Port

def win (p : Port) := Ioo (p.1 : ℝ) (p.2 : ℝ)

theorem around {t : ℝ} {U : Set ℝ} (h : U ∈ 𝓝 t) :
    ∃ p, t ∈ win p ∧ win p ⊆ U := by
  obtain ⟨a,b,⟨at',tb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨l,al,lt⟩ := exists_rat_btwn at'
  obtain ⟨r,tr,rb⟩ := exists_rat_btwn tb
  exact ⟨(l,r),⟨lt,tr⟩,fun _ h => sub ⟨al.trans h.1,h.2.trans rb⟩⟩

variable (f d : ℝ → ℝ → ℝ)

def ties (C : Cell) : Set ℝ :=
  {t | t ∈ win C.1 ∧
    (∀ v ∈ win C.1, ∀ a ∈ win C.2.1, ∀ b ∈ win C.2.2, d v a < d v b) ∧
    ∃ x ∈ win C.2.1, ∃ y ∈ win C.2.2, f t x = f t y ∧
      (∀ a ∈ win C.2.1, f t a ≤ f t x) ∧ (∀ b ∈ win C.2.2, f t b ≤ f t y)}

theorem covers (hc : Continuous (Function.uncurry d)) {t x y : ℝ}
    (hx : IsLocalMax (f t) x) (hy : IsLocalMax (f t) y)
    (he : f t x = f t y) (hd : d t x < d t y) : t ∈ ⋃ C, ties f d C := by
  obtain ⟨m,xm,my⟩ := exists_between hd
  obtain ⟨U,hU,A,hA,sa⟩ := mem_nhds_prod_iff.mp
    (show {v : ℝ × ℝ | d v.1 v.2 < m} ∈ 𝓝 (t,x) from
      hc.continuousAt.eventually (gt_mem_nhds xm))
  obtain ⟨V,hV,B,hB,sb⟩ := mem_nhds_prod_iff.mp
    (show {v : ℝ × ℝ | m < d v.1 v.2} ∈ 𝓝 (t,y) from
      hc.continuousAt.eventually (lt_mem_nhds my))
  obtain ⟨p,tp,sp⟩ := around (inter_mem hU hV)
  obtain ⟨a,xa,ra⟩ := around (inter_mem hA
    (show {z | f t z ≤ f t x} ∈ 𝓝 x from hx))
  obtain ⟨b,yb,rb⟩ := around (inter_mem hB
    (show {z | f t z ≤ f t y} ∈ 𝓝 y from hy))
  refine mem_iUnion.mpr ⟨(p,a,b),tp,?_,x,xa,y,yb,he,fun _ h => (ra h).2,fun _ h => (rb h).2⟩
  intro v hv u hu w hw
  have h1 : d v u < m := sa (show (v,u) ∈ U ×ˢ A from ⟨(sp hv).1,(ra hu).1⟩)
  have h2 : m < d v w := sb (show (v,w) ∈ V ×ˢ B from ⟨(sp hv).2,(rb hw).1⟩)
  exact h1.trans h2

variable (D : ∀ t x, HasDerivAt (fun v => f v x) (d t x) t)
include D

theorem no_pair {C : Cell} {t u : ℝ} (ht : t ∈ ties f d C) (hu : u ∈ ties f d C) :
    ¬t < u := by
  intro tu
  obtain ⟨tp,sorted,a,_,y,hy,at_y,amax,_⟩ := ht
  obtain ⟨up,_,x,hx,b,_,xu_b,_,bmax⟩ := hu
  have diff (v : ℝ) :
      HasDerivAt (fun w => f w x - f w y) (d v x - d v y) v :=
    (D v x).fun_sub (D v y)
  obtain ⟨v,hv,h⟩ := exists_hasDerivAt_eq_slope (fun w => f w x - f w y)
    (fun v => d v x - d v y) tu
    (continuous_iff_continuousAt.mpr (fun v => (diff v).continuousAt)).continuousOn
    (fun v _ => diff v)
  have neg := sub_neg.mpr (sorted v ⟨tp.1.trans hv.1,hv.2.trans up.2⟩ x hx y hy)
  rw [h] at neg
  apply (not_le.mpr neg)
  exact div_nonneg (by linarith only [amax x hx,bmax y hy,at_y,xu_b]) (sub_nonneg.mpr tu.le)

theorem countable : (⋃ C, ties f d C).Countable := by
  apply Set.countable_iUnion
  intro C
  apply Set.Subsingleton.countable
  intro t ht u hu
  exact le_antisymm (not_lt.mp (no_pair f d D hu ht)) (not_lt.mp (no_pair f d D ht hu))

end Transpose.Robin.Sig.Box
