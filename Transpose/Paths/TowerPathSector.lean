module

public import Transpose.Paths.TowerPathOrthogonal

@[expose] public section

/-! A form commuting with the interaction preserves each sector obtained
by grouping all histories with the same shape. Individual histories
are allowed to have nonzero mutual matrix elements within a sector. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset Filter Cells
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A : Sq (ι × κ)} {s : Split A} {X : Sq ι} {d : ℕ}

theorem block_filter (F : Finset J) (P : J → Sq ι) (r : J → Prop) [DecidablePred r]
    (total : ∑ i ∈ F, P i = 1)
    (off : ∀ i ∈ F, ∀ j ∈ F, ¬(r i ↔ r j) → P i * X * P j = 0) :
    X * (∑ i ∈ F with r i, P i) = (∑ i ∈ F with r i, P i) * X := by
  let Q := fun i => if r i then P i else 0
  rw [sum_filter]
  change X * (∑ i ∈ F, Q i) = (∑ i ∈ F, Q i) * X
  calc
    _ = (∑ i ∈ F, P i) * (X * (∑ i ∈ F, Q i)) := by rw [total,Matrix.one_mul]
    _ = ∑ i ∈ F, ∑ j ∈ F, P i * X * Q j := by
      rw [Matrix.sum_mul]
      exact sum_congr rfl fun i _ => by rw [← Matrix.mul_assoc,Matrix.mul_sum]
    _ = ∑ i ∈ F, ∑ j ∈ F, Q i * X * P j := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      by_cases a : r i <;> by_cases b : r j <;> simp [Q,a,b]
      · exact (off i hi j hj (by simp [a,b])).symm
      · exact off i hi j hj (by simp [a,b])
    _ = _ := by
      simp_rw [← Matrix.mul_sum,total, Matrix.mul_one]
      rw [Matrix.sum_mul]

theorem sector_commutes (F : Finset J) (P : J → Sq ι) (h : J → Columns)
    (total : ∑ i ∈ F, P i = 1) (valid : ∀ i ∈ F, Valid d (h i))
    (proj : ∀ i ∈ F, Proj (P i))
    (law : ∀ i ∈ F, ∃ w, h i w = 0 ∧ Law s (P i) (branch d (h i) w))
    (hx : up κ X * A = A * up κ X) (g : Columns) [DecidablePred (fun i => h i = g)] :
    X * (∑ i ∈ F with h i = g, P i) = (∑ i ∈ F with h i = g, P i) * X := by
  apply block_filter F P _ total
  intro i hi j hj hh
  obtain ⟨w,hw,hp⟩ := law i hi
  obtain ⟨k,hk,hq⟩ := law j hj
  apply Law.separate (valid i hi) (valid j hj) hw hk hp hq (proj j hj) hx
  intro he
  exact hh (by rw [he])

end Transpose.Paths
