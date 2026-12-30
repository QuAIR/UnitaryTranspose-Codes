module

public import Transpose.Lower.Free.SmoothStep

@[expose] public section

/-! Marks at and beyond the cutoff all denote the last stored mark.
Even the formal reverse edge of a horizontal move has the same drop law. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells.LowFree
open Real Finset
variable {c : ℝ} {S : Smooth c} {d q m i j : ℕ} {h : Columns}

def index (d q i : ℕ) := min i (count d q)

theorem index_le (d q i : ℕ) : index d q i ≤ count d q := min_le_right _ _

def score (S : Smooth c) (d q : ℕ) (h : Columns) (i : ℕ) : ℝ :=
  S.P (count d q) (line S d h) (index d q i)

def slope (S : Smooth c) (d q : ℕ) (h : Columns) (i j : ℕ) : ℝ :=
  S.J (count d q) (line S d h) (index d q i) (index d q j)

def clock (q : ℕ) (h : Columns) : ℝ := ∑ j ∈ range (q+2), (h j:ℝ)

def fund (S : Smooth c) (d q : ℕ) (h : Columns) : ℝ :=
  ∑ j ∈ range (count d q+1), line S d h j

def value (S : Smooth c) (d q : ℕ) : Potential := fun h i =>
  score S d q h i + 16*eps d*(fund S d q h - clock q h / d)

theorem line_ne (h : Columns) (hi : i ≠ j) :
    line S d (grow h j) i = line S d h i := by
  unfold line profile
  rw [ct_ne _ hi]

theorem clock_step (hj : j < q+2) (h : Columns) :
    clock q (grow h j) = clock q h + 1 := by
  have hh : ∀ k, (grow h j k:ℝ) = (h k:ℝ) + if k=j then 1 else 0 := by
    intro k
    by_cases hk : k=j
    · simp [hk]
    simp [grow_ne h hk,hk]
  unfold clock
  simp_rw [hh]
  rw [sum_add_distrib]
  simp [mem_range.mpr hj]

theorem slope_unit (S : Smooth c) (d q : ℕ) (h : Columns) (i j : ℕ) :
    0 ≤ slope S d q h i j ∧ slope S d q h i j ≤ 1 :=
  S.unit _ (index_le d q i) (index_le d q j)

namespace Ready
variable (H : Ready S d q)
include H

theorem line_index (hm : m ≤ q) (v : Level d m h) (i : ℕ) :
    line S d h (index d q i) = line S d h i := by
  rcases le_total i (count d q) with hi|hi
  · rw [index,min_eq_left hi]
  have hp := (pad_pos H.log_le (padding S)).le
  rw [index,min_eq_right hi]
  unfold line profile
  rw [clipped_pad H.pos H.log_le hm v (le_refl _) hp,
      clipped_pad H.pos H.log_le hm v hi hp]

theorem silent (hm : m ≤ q) (v : Level d m h) (hj : count d q ≤ j) :
    delta S d h j = 0 := by
  have hc := clipped H.pos H.log_le hm v hj
  have ht : M d ≤ (d:ℝ) + pad d (padding S) + ct h j - 1 := by
    linarith [H.pad_ge]
  unfold delta line profile
  rw [ct_grow,← add_sub_assoc,min_eq_right ht,
    min_eq_right (by linarith : M d ≤ (d:ℝ)+pad d (padding S)+ct h j),sub_self]

theorem delta_index (hm : m ≤ q) (v : Level d m h) (j : ℕ) :
    line S d h (index d q j) - line S d (grow h j) (index d q j) = delta S d h j := by
  rcases le_or_gt j (count d q) with hj|hj
  · rw [index,min_eq_left hj,delta]
  rw [index,min_eq_right hj.le,line_ne h hj.ne,sub_self,H.silent hm v hj.le]

theorem fund_step (hm : m ≤ q) (v : Level d m h) (j : ℕ) :
    fund S d q h - fund S d q (grow h j) = delta S d h j := by
  unfold fund
  rw [← sum_sub_distrib]
  have hh : ∀ k, line S d h k - line S d (grow h j) k =
      if k=j then delta S d h j else 0 := by
    intro k
    by_cases hk : k=j
    · simp [hk,delta]
    rw [line_ne h hk,sub_self,ite_eq_right hk]
  simp_rw [hh]
  simp only [sum_ite_eq',mem_range]
  split
  · rfl
  next h => exact (H.silent hm v (by omega)).symm

theorem value_step (hm : m ≤ q) (v : Level d m h) (hj : j < q+2) (i : ℕ) :
    value S d q h i - value S d q (grow h j) i =
    score S d q h i - score S d q (grow h j) i + 16*eps d*(delta S d h j+1/d) := by
  unfold value
  rw [clock_step hj,← H.fund_step hm v]
  ring

theorem score_step (hm : m ≤ q) (v : Level d m h) (hj : h j < d) (i : ℕ) :
    0 ≤ score S d q h i - score S d q (grow h j) i ∧
    |score S d q h i - score S d q (grow h j) i - slope S d q h i j * delta S d h j| ≤
    size S d q * (delta S d h j)^2 := by
  have ha := H.delta_index hm v j
  have hp := (H.delta_bounds v.toValid hj).1
  have hd := S.drop (line S d h) (line S d (grow h j)) (index_le d q i)
    (index_le d q j) (by
      intro k hk hne
      have hh : k ≠ j := by
        intro he
        rw [← he,index,min_eq_left hk] at hne
        exact hne rfl
      exact (line_ne h hh).symm) (by linarith only [ha,hp])
  rw [ha] at hd
  exact ⟨hd.1,hd.2.2⟩

end Ready
end Transpose.Cells.LowFree
