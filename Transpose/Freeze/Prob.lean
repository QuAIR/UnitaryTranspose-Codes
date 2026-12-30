module

public import Transpose.Freeze.Weight
public import Transpose.Cells.Basic

@[expose] public section

/-! Changing the order of columns exchanges the signed content with
the negative of the shifted height, up to a common additive constant. -/
noncomputable section
set_option autoImplicit false
open Finset
namespace Transpose.Cells
open Freeze.Weyl

def reverseHeights (h : Columns) (w : ℕ) : Columns := fun i => h (w-i)

theorem coord_reverse {i w : ℕ} (hi : i ≤ w) (h : Columns) :
    coord (reverseHeights h w) (w-i) = (w:ℝ) - ct h i := by
  rw [coord, reverseHeights, Nat.sub_sub_self hi, Nat.cast_sub hi, ct]
  ring

theorem ct_strict {h : Columns} (hs : Antitone h) : StrictMono (ct h) := by
  intro i j hij
  have hi : (i:ℝ) < j := by exact_mod_cast hij
  have hh : (h j:ℝ) ≤ h i := by exact_mod_cast hs hij.le
  unfold ct
  linarith

theorem prob_rev {h : Columns} (hs : Antitone h) (d : ℕ) {w i : ℕ} (hi : i ≤ w) :
    prob d h w i = weights d (coord (fun j => h (w-j))) (w+1) (w-i) := by
  let H := reverseHeights h w
  have he : coeff (coord H) (w+1) (w-i) =
      ∏ j ∈ range (w+1), if j = i then 1 else 1 - 1/(ct h i - ct h j) := by
    unfold coeff
    rw [← prod_reverse (fun j => if j = w-i then 1 else factor (coord H (w-i)) (coord H j))]
    apply prod_congr rfl
    intro j hj
    have hj' : j ≤ w := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [Nat.add_sub_cancel]
    by_cases eq : j = i
    · simp [eq]
    rw [ite_eq_right (by omega), ite_eq_right eq, factor, coord_reverse hi, coord_reverse hj']
    have hn := sub_ne_zero.mpr ((ct_strict hs).injective.ne (Ne.symm eq))
    rw [show (w:ℝ)-ct h i-((w:ℝ)-ct h j) = -(ct h i - ct h j) by ring]
    field_simp
    ring
  change prob d h w i = weights d (coord H) (w+1) (w-i)
  rw [prob, weights, he, coord_reverse hi, Nat.cast_succ]
  rw [show (d:ℝ)+((w:ℝ)+1)-1-((w:ℝ)-ct h i) = (d:ℝ)+ct h i by ring,
    show (w:ℝ)-ct h i+1 = (w:ℝ)+1-ct h i by ring]

theorem prob_sum {h : Columns} {d : ℕ} (hd : 0 < d) (hs : Antitone h)
    {w : ℕ} (hw : h w = 0) :
    ∑ i ∈ range (w+1), prob d h w i = 1 := by
  let H := reverseHeights h w
  have hx : incr (coord H) (w+1) := by
    apply coord_incr
    intro i j hij _
    exact hs (Nat.sub_le_sub_left hij.le w)
  have hr := normalization (d := d) (by positivity) hx (by omega)
    (by simp [coord,H,reverseHeights,hw])
  rw [← hr, ← sum_range_reflect (weights d (coord H) (w+1)) (w+1)]
  apply sum_congr rfl
  intro i hi
  rw [Nat.add_sub_cancel]
  exact prob_rev hs d (Nat.le_of_lt_succ (mem_range.mp hi))

end Transpose.Cells
