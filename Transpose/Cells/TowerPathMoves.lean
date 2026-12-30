module

public import Transpose.Cells.TowerPathGrowth

@[expose] public section

/-! Connectivity by interchanges of adjacent cells. The target diagram
and the validity of every suffix are explicit in the relation. -/
set_option autoImplicit false
namespace Transpose.Cells
variable {d i j : ℕ} {h t : Columns} {l k : List ℕ}

inductive Moves (d : ℕ) (t : Columns) : Columns → List ℕ → List ℕ → Prop where
  | refl {h : Columns} {l : List ℕ} : Growth d t h l → Moves d t h l l
  | trans {h : Columns} {l k n : List ℕ} : Moves d t h l k → Moves d t h k n → Moves d t h l n
  | cons {h : Columns} {i : ℕ} {l k : List ℕ} : Legal d h i → Moves d t (grow h i) l k →
      Moves d t h (i::l) (i::k)
  | swap {h : Columns} {i j : ℕ} {l : List ℕ} : Legal d h i → Legal d h j → i ≠ j →
      Growth d t (grow (grow h i) j) l → Moves d t h (i::j::l) (j::i::l)

/-- Bring a proposed legal addition to the front by commuting it
past all preceding, distinct additions. -/
theorem Growth.pull (p : Growth d t h l) (hj : Legal d h j) (hu : h j < t j) :
    ∃ k, Growth d t (grow h j) k ∧ Moves d t h l (j::k) := by
  induction p with
  | done => omega
  | @take h l i hi rest ih =>
    by_cases he : i = j
    · subst i; exact ⟨l,rest,.refl (.take hi rest)⟩
    have hu' : grow h i j < t j := by rw [grow_ne h (Ne.symm he)]; exact hu
    obtain ⟨k,hk,hc⟩ := ih (hj.stays (Ne.symm he)) hu'
    refine ⟨i::k, .take (hi.stays he) ?_, .trans (.cons hi hc) (.swap hi hj he hk)⟩
    rw [grow_comm]
    exact hk

/-- Any two legal orderings of the same difference of diagrams are
connected by exchanges of consecutive additions. -/
theorem Growth.connected (p : Growth d t h l) (q : Growth d t h k) : Moves d t h k l := by
  induction p generalizing k with
  | done =>
    cases q with
    | done => exact .refl .done
    | take _ rest => exact (lt_irrefl _ rest.strict).elim
  | take hi rest ih =>
    obtain ⟨u,hu,hc⟩ := q.pull hi rest.strict
    exact .trans hc (.cons hi (ih hu))

end Transpose.Cells
