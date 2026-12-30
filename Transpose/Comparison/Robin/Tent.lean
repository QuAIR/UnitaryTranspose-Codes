module

public import Transpose.Comparison.Robin.Hills

@[expose] public section

/-! Tents in the oscillation of the original function. These avoid differentiating
branch positions, including at flat stationary points. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit
open Set
variable {f r : ℝ → ℝ} {S : Set ℝ} {x y : ℝ}

def cone (f r : ℝ → ℝ) (S : Set ℝ) (x : ℝ) : Set ℝ :=
  {v | v ≤ 0 ∨ ∃ p ∈ S, ∀ z ∈ uIcc p x, v ≤ r p - |f z-f p|/2}
def tent (f r : ℝ → ℝ) (S : Set ℝ) (x : ℝ) := sSup (cone f r S x)

theorem cone_start : 0 ∈ cone f r S x := Or.inl le_rfl

theorem cone_limit (hs : S.Finite) : BddAbove (cone f r S x) := by
  obtain ⟨b,hb⟩ := (hs.image r).bddAbove
  refine ⟨max 0 b,?_⟩
  rintro v (h|⟨p,hp,h⟩)
  · exact le_max_of_le_left h
  · have he := h p left_mem_uIcc
    exact le_max_of_le_right (le_trans (by simpa using he)
      (show r p ≤ b from hb (mem_image_of_mem r hp)))

theorem tent_zero (hs : S.Finite) : 0 ≤ tent f r S x := le_csSup (cone_limit hs) cone_start

theorem tent_ge (hs : S.Finite) (hx : x ∈ S) : r x ≤ tent f r S x := by
  apply le_csSup (cone_limit hs)
  right
  refine ⟨x,hx,?_⟩
  simp

theorem tent_le {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ p ∈ S, ∃ z ∈ uIcc p x, r p - |f z - f p|/2 ≤ b) :
    tent f r S x ≤ b := by
  apply csSup_le ⟨0,cone_start⟩
  rintro v (he|⟨p,hp,hp'⟩)
  · exact he.trans hb
  · obtain ⟨z,hz,hv⟩ := h p hp
    exact (hp' z hz).trans hv

theorem tent_step (hs : S.Finite) (h : ∀ z ∈ uIcc x y, f z ∈ uIcc (f x) (f y)) :
    tent f r S x ≤ tent f r S y + |f x-f y|/2 := by
  have hp : 0 ≤ |f x-f y|/2 := by positivity
  apply csSup_le ⟨0,cone_start⟩
  rintro v (he|⟨p,hp',hc⟩)
  · exact he.trans (add_nonneg (tent_zero hs) hp)
  · apply sub_le_iff_le_add.mp
    apply le_csSup (cone_limit hs)
    right
    refine ⟨p,hp',fun z hz => ?_⟩
    rcases uIcc_subset_uIcc_union_uIcc (b := x) hz with hg|hg
    · linarith [hc z hg]
    have h1 := h z hg
    have h2 : |f z-f x| ≤ |f x-f y| := by
      rcases le_total (f x) (f y) with hxy|hxy
      · rw [uIcc_of_le hxy] at h1
        rw [abs_of_nonpos (sub_nonpos.mpr hxy),abs_of_nonneg (sub_nonneg.mpr h1.1)]
        linarith [h1.2]
      · rw [uIcc_comm,uIcc_of_le hxy] at h1
        rw [abs_of_nonneg (sub_nonneg.mpr hxy),abs_of_nonpos (sub_nonpos.mpr h1.2)]
        linarith [h1.1]
    linarith only [h2,abs_sub_le (f z) (f x) (f p),hc x right_mem_uIcc]

end Transpose.Robin.Fit
