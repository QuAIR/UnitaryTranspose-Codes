module

public import Transpose.Comparison.Robin.Hills

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
open Set Finset
open scoped Classical
variable {I : Type} (d : Hills I) {x y t : ℝ}

def Clear (x y : ℝ) := ∀ i, x < d.b i → y ≤ d.a i

theorem rise (he : x < y) (h : d.Clear x y) : d.h x < d.h y := by
  by_contra! hh
  obtain ⟨i,h1,h2,_⟩ := d.cut he hh le_rfl
  exact h1.not_ge (h i h2)

structure Follows (f : ℝ → ℝ) : Prop where
  fall : ∀ i, StrictAntiOn f (Icc (d.a i) (d.b i))
  rise : ∀ {x y}, x < y → d.Clear x y → f x < f y

variable [Fintype I]
theorem level_finite (t : ℝ) : {x | d.h x = t}.Finite := by
  let label (x : ℝ) := (univ.filter (fun i => d.a i < x),univ.filter (fun i => x < d.b i))
  have hn {x y : ℝ} (hk : x < y) (hx : d.h x = t) (hy : d.h y = t)
      (he : label x = label y) : False := by
    obtain ⟨i,h1,h2,_⟩ := d.cut hk hx.ge hy.le
    have h3 : i ∈ (label x).1 := by rw [he];exact mem_filter.mpr ⟨mem_univ _,h1⟩
    have h4 : i ∈ (label y).2 := by rw [←he];exact mem_filter.mpr ⟨mem_univ _,h2⟩
    have hg := d.fall i (mem_Icc.mpr ⟨(mem_filter.mp h3).2.le,h2.le⟩)
      (mem_Icc.mpr ⟨h1.le,(mem_filter.mp h4).2.le⟩) hk
    linarith
  refine Set.Finite.of_injOn (f := label) (Set.mapsTo_univ _ _) ?_ Set.finite_univ
  · intro x hx y hy he
    exact le_antisymm (le_of_not_gt fun hk => hn hk hy hx he.symm)
      (le_of_not_gt fun hk => hn hk hx hy he)

theorem first_down {f : ℝ → ℝ} (hf : d.Follows f)
    (he : x < y) (hx : t ≤ f x) (hy : f y ≤ t) :
    ∃ i, d.a i < y ∧ x < d.b i ∧ t ≤ f (d.a i) := by
  let S := univ.filter (fun i => d.a i < y ∧ x < d.b i)
  have hs : S.Nonempty := by
    by_contra hn
    have hr : d.Clear x y := fun i hi => le_of_not_gt (fun hg =>
      hn ⟨i,mem_filter.mpr ⟨mem_univ _,hg,hi⟩⟩)
    exact (hf.rise he hr).not_ge (hy.trans hx)
  obtain ⟨i,hi,hm⟩ := S.exists_min_image d.a hs
  obtain ⟨h1,h2⟩ := (mem_filter.mp hi).2
  refine ⟨i,h1,h2,hx.trans ?_⟩
  rcases le_or_gt (d.a i) x with h|h
  · exact (hf.fall i).antitoneOn (left_mem_Icc.mpr (d.span i).le)
      (mem_Icc.mpr ⟨h,h2.le⟩) h
  · apply le_of_lt (hf.rise h _)
    exact fun j hj => le_of_not_gt fun he' => he'.not_ge (hm j
      (mem_filter.mpr ⟨mem_univ _,he'.trans h1,hj⟩))

theorem lift_cut {f : ℝ → ℝ} (hf : d.Follows f)
    (he : x < y) (hx : t ≤ f x) (hy : f y ≤ t) :
    ∃ i, d.a i < y ∧ x < d.b i ∧ t ≤ f (d.a i) ∧ f (d.b i) ≤ t := by
  let S := univ.filter (fun i => d.a i < y ∧ x < d.b i ∧ t ≤ f (d.a i))
  obtain ⟨j,hj⟩ := d.first_down hf he hx hy
  obtain ⟨i,hi,hm⟩ := S.exists_max_image d.a ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨h1,h2,h3⟩ := (mem_filter.mp hi).2
  refine ⟨i,h1,h2,h3,?_⟩
  rcases le_or_gt y (d.b i) with h|h
  · exact le_trans ((hf.fall i).antitoneOn (mem_Icc.mpr ⟨h1.le,h⟩)
      (right_mem_Icc.mpr (d.span i).le) h) hy
  by_contra! hb
  obtain ⟨k,h4,h5,h6⟩ := d.first_down hf h hb.le hy
  exact ((d.span i).trans (d.sepR h5)).not_ge
    (hm k (mem_filter.mpr ⟨mem_univ _,h4,h2.trans h5,h6⟩))

def lift (f : ℝ → ℝ) (hf : d.Follows f) : Hills I where
  h := f
  a := d.a
  b := d.b
  span := d.span
  sep := d.sep
  fall := hf.fall
  cut := d.lift_cut hf

end Transpose.Robin.Fit.Hills
