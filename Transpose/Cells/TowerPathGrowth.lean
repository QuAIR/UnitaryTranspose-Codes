module

public import Transpose.Cells.Columns

@[expose] public section

/-! Legal growth of diagrams. Every valid diagram is reachable from the
complementary column. Paths are recorded in forward chronological order. -/
set_option autoImplicit false
namespace Transpose.Cells
open Finset
variable {d i j w : ℕ} {h t : Columns} {l k : List ℕ}

inductive Growth (d : ℕ) (t : Columns) : Columns → List ℕ → Prop where
  | done : Growth d t t []
  | take {h : Columns} {l : List ℕ} {i : ℕ} (hi : Legal d h i) (rest : Growth d t (grow h i) l) :
      Growth d t h (i :: l)

theorem Growth.le (p : Growth d t h l) : h ≤ t := by
  induction p with
  | done => exact le_rfl
  | @take h l i _ _ ih =>
    intro j
    exact le_trans (show h j ≤ grow h i j by unfold grow; split <;> omega) (ih j)

theorem Growth.strict (p : Growth d t (grow h i) l) : h i < t i := by
  have hh := p.le i
  rwa [grow_self] at hh

theorem Growth.valid (p : Growth d t h l) (vh : Valid d h) : Valid d t := by
  induction p with
  | done => exact vh
  | take hi _ ih => exact ih (vh.next hi)

theorem Valid.advance (vt : Valid d t) (hle : h ≤ t) (hne : h ≠ t) :
    ∃ i, Legal d h i ∧ h i < t i := by
  classical
  have he : ∃ i, h i < t i := by
    by_contra! hn
    exact hne (le_antisymm hle hn)
  let i := Nat.find he
  have hi : h i < t i := Nat.find_spec he
  refine ⟨i, ⟨hi.trans_le (vt.le i), ?_⟩, hi⟩
  by_cases hz : i = 0
  · exact Or.inl hz
  have hp : t (i-1) ≤ h (i-1) := le_of_not_gt (Nat.find_min he (show i-1 < i by omega))
  exact Or.inr (hi.trans_le ((vt.sorted (Nat.sub_le _ _)).trans hp))

theorem Valid.reachable (vt : Valid d t) (hle : h ≤ t) : ∃ l, Growth d t h l := by
  obtain ⟨w,hw⟩ := vt.finite
  let left (a : Columns) := ∑ i ∈ range w, (t i - a i)
  suffices ∀ n : ℕ, ∀ a : Columns, a ≤ t → left a ≤ n → ∃ l, Growth d t a l from
    this (left h) h hle le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha hn
    by_cases he : a = t
    · subst a; exact ⟨[],.done⟩
    obtain ⟨i,hi,hg⟩ := vt.advance ha he
    have hiw : i < w := by
      by_contra! hh
      have := vt.zero hw hh
      omega
    have hnext : grow a i ≤ t := by
      intro j
      by_cases eq : j = i
      · subst j; rw [grow_self]; exact hg
      · rw [grow_ne a eq]; exact ha j
    have hlt : left (grow a i) < left a := by
      apply sum_lt_sum
      · intro j _
        apply Nat.sub_le_sub_left
        unfold grow
        split <;> omega
      · exact ⟨i,mem_range.mpr hiw,by rw [grow_self]; omega⟩
    obtain ⟨l,hl⟩ := ih _ (hlt.trans_le hn) _ hnext le_rfl
    exact ⟨i::l,.take hi hl⟩

theorem Valid.from_seed (v : Valid d t) : ∃ l, Growth d t (seed d) l := by
  apply v.reachable
  intro i
  by_cases hi : i = 0
  · subst i; exact v.base
  · simp [seed,hi]

end Transpose.Cells
