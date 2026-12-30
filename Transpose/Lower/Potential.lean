module

public import Transpose.Lower.Step
public import Transpose.Lower.Free.SmoothMark

@[expose] public section

/-! A clipped score through time q. Only the first n+1 positions are
stored, but the time charge counts every increment, also those beyond n.
The auxiliary horizontal input can involve an unsorted one-step array. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Lower
open Cells LowFree Real Finset
variable {d q m i j : ℕ} {h : Columns} {c r : ℝ}

def potential (S : CubeSmooth c r) (d q : ℕ) (h : Columns) (i : ℕ) : ℝ :=
  S.P (count d q) (position d h) (index d q i)

def derivative (S : CubeSmooth c r) (d q : ℕ) (h : Columns) (i j : ℕ) : ℝ :=
  S.J (count d q) (position d h) (index d q i) (index d q j)

def total (d q : ℕ) (h : Columns) : ℝ :=
  ∑ j ∈ range (count d q+1), position d h j

/-- Every stored coordinate has weight 16e. The time term grows even when
the increment has zero effect on the clipped positions. -/
def adjusted (S : CubeSmooth c r) (d q : ℕ) : Potential := fun h i =>
  potential S d q h i + 16*eps d*(total d q h - credit d * clock q h)

theorem position_ne (d : ℕ) (h : Columns) (hi : i ≠ j) :
    position d (grow h j) i = position d h i := by
  unfold position clippedCoord
  rw [ct_ne _ hi]

theorem derivative_unit (S : CubeSmooth c r) (d q : ℕ) (h : Columns) (i j : ℕ) :
    0 ≤ derivative S d q h i j ∧ derivative S d q h i j ≤ 1 :=
  S.unit _ (index_le d q i) (index_le d q j)

namespace Large
variable (H : Large d)
include H

theorem position_index (hm : m ≤ q) (v : Level d m h) (i : ℕ) :
    position d h (index d q i) = position d h i := by
  rcases le_total i (count d q) with hi|hi
  · rw [index,min_eq_left hi]
  have hp := H.margin_pos.le
  rw [index,min_eq_right hi]
  unfold position clippedCoord
  rw [clipped_pad H.pos H.log_le hm v (le_refl _) hp,
      clipped_pad H.pos H.log_le hm v hi hp]

theorem silent (hm : m ≤ q) (v : Level d m h) (hj : count d q ≤ j) :
    decrement d h j = 0 := by
  have hc := clipped H.pos H.log_le hm v hj
  have ht : M d ≤ (d:ℝ) + margin d + ct h j - 1 := by
    linarith only [hc,H.margin_ge]
  unfold decrement position clippedCoord
  rw [ct_grow,← add_sub_assoc,min_eq_right ht,
    min_eq_right (by linarith : M d ≤ (d:ℝ)+margin d+ct h j),sub_self]

theorem delta_index (hm : m ≤ q) (v : Level d m h) (j : ℕ) :
    position d h (index d q j) - position d (grow h j) (index d q j) = decrement d h j := by
  rcases le_or_gt j (count d q) with hj|hj
  · rw [index,min_eq_left hj,decrement]
  rw [index,min_eq_right hj.le,position_ne d h hj.ne,sub_self,H.silent hm v hj.le]

theorem total_step (hm : m ≤ q) (v : Level d m h) (j : ℕ) :
    total d q h - total d q (grow h j) = decrement d h j := by
  unfold total
  rw [← sum_sub_distrib]
  have hh : ∀ k, position d h k - position d (grow h j) k =
      if k=j then decrement d h j else 0 := by
    intro k
    by_cases hk : k=j
    · simp [hk,decrement]
    rw [position_ne d h hk,sub_self,ite_eq_right hk]
  simp_rw [hh]
  simp only [sum_ite_eq',mem_range]
  split
  · rfl
  next h => exact (H.silent hm v (by omega)).symm

theorem adjusted_step (S : CubeSmooth c r) (hm : m ≤ q) (v : Level d m h)
    (hj : j < q+2) (i : ℕ) :
    adjusted S d q h i - adjusted S d q (grow h j) i =
    potential S d q h i - potential S d q (grow h j) i +
      16*eps d*(decrement d h j + credit d) := by
  unfold adjusted
  rw [clock_step hj,← H.total_step hm v]
  ring

theorem potential_step (S : CubeSmooth c r) (hm : m ≤ q) (v : Level d m h)
    (hj : h j < d) (i : ℕ) :
    0 ≤ potential S d q h i - potential S d q (grow h j) i ∧
    |potential S d q h i - potential S d q (grow h j) i -
      derivative S d q h i j * decrement d h j| ≤
      Lower.cost S (count d q) * (decrement d h j)^2 := by
  have ha := H.delta_index hm v j
  have hp := (H.delta_bounds v.toValid hj).1
  have hd := S.drop (position d h) (position d (grow h j)) (index_le d q i)
    (index_le d q j) (by
      intro k hk hne
      have hh : k ≠ j := by
        intro he
        rw [← he,index,min_eq_left hk] at hne
        exact hne rfl
      exact (position_ne d h hh).symm) (by linarith only [ha,hp])
  rw [ha] at hd
  exact ⟨hd.1,hd.2.2⟩

end Large
end Transpose.Lower
