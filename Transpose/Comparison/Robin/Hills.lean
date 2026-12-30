module

public import Transpose.Model.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit

/-- A list of disjoint descents with all downward level crossings accounted for. -/
structure Hills (I : Type) where
  h : ℝ → ℝ
  a : I → ℝ
  b : I → ℝ
  span : ∀ i, a i < b i
  sep : ∀ {i j}, i ≠ j → b i < a j ∨ b j < a i
  fall : ∀ i, StrictAntiOn h (Set.Icc (a i) (b i))
  cut : ∀ {x y t}, x < y → t ≤ h x → h y ≤ t →
    ∃ i, a i < y ∧ x < b i ∧ t ≤ h (a i) ∧ h (b i) ≤ t

namespace Hills
variable {I : Type} (d : Hills I) {i j : I} {x y t : ℝ}
def top (i : I) := d.h (d.a i)
def bot (i : I) := d.h (d.b i)
def hi (i : I) := d.top i + 2
def lo (i : I) := d.bot i - 2

theorem alt (i : I) : d.bot i < d.top i :=
  d.fall i (Set.left_mem_Icc.mpr (d.span i).le) (Set.right_mem_Icc.mpr (d.span i).le)
    (d.span i)
theorem width (i : I) : d.lo i < d.hi i := by unfold lo hi;linarith [d.alt i]
theorem separate (h : d.a i < d.a j) : d.b i < d.a j :=
  (d.sep (ne_of_apply_ne _ h.ne)).resolve_right (by linarith [d.span j])
theorem sepR (h : d.b i < d.b j) : d.b i < d.a j :=
  (d.sep (ne_of_apply_ne _ h.ne)).resolve_right (by linarith [d.span i])
theorem inj : Function.Injective d.a := by
  intro i j he
  by_contra e
  rcases d.sep e with h|h <;> linarith [d.span i,d.span j]

def rev : Hills I where
  h x := -d.h (-x)
  a i := -d.b i
  b i := -d.a i
  span i := neg_lt_neg (d.span i)
  sep {i j} h := by
    rcases d.sep h with he|he
    · exact Or.inr (neg_lt_neg he)
    · exact Or.inl (neg_lt_neg he)
  fall i := by
    intro x hx y hy he
    simp only [Set.mem_Icc] at hx hy
    apply neg_lt_neg
    exact d.fall i (Set.mem_Icc.mpr ⟨by linarith,by linarith⟩)
      (Set.mem_Icc.mpr ⟨by linarith,by linarith⟩) (neg_lt_neg he)
  cut {x y t} he hx hy := by
    obtain ⟨i,h1,h2,h3,h4⟩ := d.cut (neg_lt_neg he) (t := -t) (by linarith) (by linarith)
    refine ⟨i,by linarith,by linarith,?_,?_⟩ <;> rw [neg_neg] <;> linarith

@[simp] theorem rev_rev : d.rev.rev = d := by
  cases d
  simp [rev]
@[simp] theorem rev_top (i : I) : d.rev.top i = -d.bot i := by simp [top,bot,rev]
@[simp] theorem rev_bot (i : I) : d.rev.bot i = -d.top i := by simp [top,bot,rev]
@[simp] theorem rev_hi (i : I) : d.rev.hi i = -d.lo i := by rw [hi,lo,rev_top];ring
@[simp] theorem rev_lo (i : I) : d.rev.lo i = -d.hi i := by rw [lo,hi,rev_bot];ring

variable [Fintype I]

open scoped Classical in
def latest (x t : ℝ) : Option I :=
  let S := Finset.univ.filter (fun i => d.a i < x ∧ t ≤ d.top i)
  if h : S.Nonempty then some (S.exists_max_image d.a h).choose else none

theorem latest_none : d.latest x t = none ↔ ∀ i, d.a i < x → d.top i < t := by
  classical
  unfold latest
  dsimp only
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    simp only [Finset.mem_filter] at hi
    simp only [reduceCtorEq,false_iff]
    exact fun h => (not_lt_of_ge hi.2.2) (h i hi.2.1)
  · rename_i h
    simp only [true_iff]
    intro i hi
    by_contra! he
    exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,he⟩⟩

theorem latest_some : d.latest x t = some i ↔ d.a i < x ∧ t ≤ d.top i ∧
    ∀ j, d.a j < x → t ≤ d.top j → d.a j ≤ d.a i := by
  classical
  unfold latest
  dsimp only
  split
  · rename_i h
    obtain ⟨hl,hm⟩ := (Finset.exists_max_image _ d.a h).choose_spec
    have hq := (Finset.mem_filter.mp hl).2
    constructor
    · intro he
      cases he
      exact ⟨hq.1,hq.2,fun j hj ht => hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,ht⟩)⟩
    · rintro ⟨he,ht,hg⟩
      exact congrArg some (d.inj (le_antisymm (hg _ hq.1 hq.2) (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,ht⟩))))
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    rintro ⟨he,ht,_⟩
    exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,ht⟩⟩

theorem latest_bottom (h : d.latest x t = some i) (hx : d.h x ≤ t) : d.bot i ≤ t := by
  obtain ⟨hi,_,he⟩ := d.latest_some.mp h
  by_contra! hb
  have ho : d.b i < x := by
    by_contra! h1
    have hl : d.bot i ≤ d.h x := (d.fall i).antitoneOn
      (Set.mem_Icc.mpr ⟨hi.le,h1⟩) (Set.right_mem_Icc.mpr (d.span i).le) h1
    linarith
  obtain ⟨j,h1,h2,h3,_⟩ := d.cut ho hb.le hx
  exact (not_lt_of_ge (he j h1 h3)) ((d.span i).trans (d.sepR h2))

def prev (i : I) := d.latest (d.a i) (d.top i)
def nextR (i : I) := d.rev.prev i

theorem prev_some (he : d.prev i = some j) :
    d.a j < d.a i ∧ d.lo j < d.hi i ∧ d.hi i ≤ d.hi j := by
  obtain ⟨h1,h2,_⟩ := d.latest_some.mp he
  have h3 := d.latest_bottom he le_rfl
  unfold lo hi
  exact ⟨h1,by linarith,by linarith⟩

theorem next_some (he : d.nextR i = some j) :
    d.a i < d.a j ∧ d.lo j ≤ d.lo i ∧ d.lo i < d.hi j := by
  have h := d.rev.prev_some he
  rw [rev_hi,rev_hi,rev_lo] at h
  change -d.b j < -d.b i ∧ _ at h
  exact ⟨(d.span i).trans (d.sepR (by linarith [h.1])),by linarith [h.2.2],by linarith [h.2.1]⟩
end Hills
end Transpose.Robin.Fit
