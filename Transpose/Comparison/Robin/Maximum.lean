module

public import Transpose.Model.Basic

@[expose] public section

/-! A finite comparison principle for affine functions on overlapping intervals.
At positive extrema the value can pass to a neighbouring chart. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin
namespace Fit
open Finset

abbrev Line := ℝ × ℝ
def atL (f : Line) (x : ℝ) := f.1 - f.2*x

theorem at_sub (f g : Line) (x : ℝ) : atL (f-g) x = atL f x - atL g x := by
  simp only [atL,Prod.fst_sub,Prod.snd_sub];ring

theorem at_neg (f : Line) (x : ℝ) : atL (-f) x = -(atL f x) := by
  simp only [atL,Prod.fst_neg,Prod.snd_neg];ring

theorem at_in {a b x : ℝ} (f : Line) (h : a ≤ x) (h' : x ≤ b) :
    atL f x ≤ max (atL f a) (atL f b) := by
  unfold atL
  rcases le_total 0 f.2 with he|he
  · exact le_max_of_le_left (sub_le_sub_left (mul_le_mul_of_nonneg_left h he) _)
  · exact le_max_of_le_right (sub_le_sub_left (mul_le_mul_of_nonpos_left h' he) _)

theorem at_end {a b x : ℝ} (f : Line) (h : a < x)
    (h' : x ≤ b) (h₀ : atL f a ≤ atL f x) : atL f x ≤ atL f b := by
  unfold atL at *
  have hs : f.2 ≤ 0 := by
    by_contra! hr
    linarith only [h₀,mul_lt_mul_of_pos_left h hr]
  exact sub_le_sub_left (mul_le_mul_of_nonpos_left h' hs) _

theorem at_zero {a b : ℝ} (f : Line) (h : a < b) (h₀ : atL f a = 0)
    (h₁ : atL f b = 0) : f = 0 := by
  unfold atL at *
  have g : f.2*(b-a) = 0 := by linarith
  have h₂ := (mul_eq_zero.mp g).resolve_right (sub_pos.mpr h).ne'
  rw [h₂,zero_mul,sub_zero] at h₀
  exact Prod.ext h₀ h₂

theorem maximum {I : Type} [Fintype I]
    (good : I → Prop) (lo hi order : I → ℝ) (f : I → Line)
    (up : ∀ i, good i → 0 < atL (f i) (hi i) → ∃ j, good j ∧ order j < order i ∧
      lo j < hi i ∧ hi i ≤ hi j ∧ atL (f i) (hi i) ≤ atL (f j) (hi i))
    (down : ∀ i, good i → 0 < atL (f i) (lo i) → ∃ j, good j ∧ order i < order j ∧
      lo j ≤ lo i ∧ lo i < hi j ∧ atL (f i) (lo i) ≤ atL (f j) (lo i)) :
    ∀ i, good i → ∀ x, lo i ≤ x → x ≤ hi i → atL (f i) x ≤ 0 := by
  classical
  intro i gi x ha hb
  by_contra! hpos
  let S := univ.filter good
  let V (j : I) := max (atL (f j) (lo j)) (atL (f j) (hi j))
  have hs (j : I) : j ∈ S ↔ good j := by simp [S]
  obtain ⟨k,hk,hv⟩ := exists_max_image S V ⟨i,(hs i).mpr gi⟩
  have g (j : I) (hj : good j) := hv j ((hs j).mpr hj)
  have p : 0 < V k := hpos.trans_le ((at_in _ ha hb).trans (g i gi))
  have al (j : I) (hj : good j) : atL (f j) (lo j) ≤ V k :=
    (le_max_left _ _).trans (g j hj)
  let A := S.filter (fun j => V k ≤ V j)
  have hA (j : I) : j ∈ A ↔ good j ∧ V k ≤ V j := by simp [A,hs]
  let B := S.filter (fun j => V k ≤ atL (f j) (hi j))
  have hB (j : I) : j ∈ B ↔ good j ∧ V k ≤ atL (f j) (hi j) := by simp [B,hs]
  have hne : B.Nonempty := by
    obtain ⟨l,hl,hor⟩ := exists_max_image A order
      ⟨k,mem_filter.mpr ⟨hk,le_rfl⟩⟩
    obtain ⟨gl,vl⟩ := (hA l).mp hl
    rcases le_max_iff.mp vl with h|h
    · obtain ⟨j,gj,lt,h1,h2,h3⟩ := down l gl (p.trans_le h)
      have hj := (hA j).mpr ⟨gj,(h.trans h3).trans (at_in _ h1 h2.le)⟩
      exact False.elim ((not_lt_of_ge (hor j hj)) lt)
    · exact ⟨l,(hB l).mpr ⟨gl,h⟩⟩
  obtain ⟨l,hl,hor⟩ := exists_min_image B order hne
  obtain ⟨gl,vl⟩ := (hB l).mp hl
  obtain ⟨j,gj,lt,h1,h2,h3⟩ := up l gl (p.trans_le vl)
  have he := vl.trans h3
  have hj := (hB j).mpr ⟨gj,he.trans (at_end _ h1 h2 ((al j gj).trans he))⟩
  exact (not_lt_of_ge (hor j hj)) lt

end Fit
end Transpose.Robin
