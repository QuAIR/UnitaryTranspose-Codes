module

public import Transpose.Cells.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Ordered column lists, legal additions and positive mark weights. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells
open Finset
variable {d i j w : ℕ} {h : Columns}

@[simp] theorem grow_self (h : Columns) (i : ℕ) : grow h i i = h i + 1 := by simp [grow]

theorem grow_ne (h : Columns) (hij : j ≠ i) : grow h i j = h j := ite_eq_right hij

theorem grow_comm (h : Columns) (i j : ℕ) : grow (grow h i) j = grow (grow h j) i := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [grow, hi, hj] <;> grind

theorem ct_grow (h : Columns) (i : ℕ) : ct (grow h i) i = ct h i - 1 := by
  simp [ct]
  ring

theorem ct_ne (h : Columns) (hij : j ≠ i) : ct (grow h i) j = ct h j := by
  rw [ct, grow_ne _ hij]; rfl

theorem Valid.le (v : Valid d h) (i : ℕ) : h i ≤ d := (v.sorted (Nat.zero_le i)).trans v.atMost

theorem Valid.zero (v : Valid d h) (hw : h w = 0) (hi : w ≤ i) : h i = 0 := by
  have := v.sorted hi
  omega

theorem Legal.le (hi : Legal d h i) (v : Valid d h) (hw : h w = 0) : i ≤ w := by
  by_contra! hx
  have := v.zero hw (by omega : w ≤ i-1)
  rcases hi.2 with h|h <;> omega

theorem Valid.next (v : Valid d h) (hi : Legal d h i) : Valid d (grow h i) := by
  obtain ⟨w,hw⟩ := v.finite
  refine ⟨v.base.trans ?_, ?_, ?_, w+1, ?_⟩
  · unfold grow; split <;> omega
  · unfold grow
    split
    · next he => have := hi.1; rw [← he] at this; omega
    · exact v.atMost
  · intro j k hjk
    rcases hjk.eq_or_lt with h'|h'
    · rw [h']
    have hz : h k ≤ h j := v.sorted hjk
    by_cases hk : k = i
    · subst k
      rw [grow_self, grow_ne _ h'.ne]
      have := v.sorted (by omega : j ≤ i-1)
      rcases hi.2 with h|h <;> omega
    rw [grow_ne _ hk]
    unfold grow
    split <;> omega
  · rw [grow_ne _ (by have := hi.le v hw; omega)]
    exact v.zero hw (by omega)

theorem Legal.stays (hi : Legal d h i) (hij : i ≠ j) : Legal d (grow h j) i := by
  unfold Legal
  rw [grow_ne _ hij]
  refine ⟨hi.1, hi.2.imp_right fun hh => ?_⟩
  unfold grow
  split <;> omega

theorem Valid.ct_mono (v : Valid d h) : StrictMono (ct h) := by
  intro i j hij
  have hx : (h j : ℝ) ≤ h i := by exact_mod_cast v.sorted hij.le
  have hy : (i:ℝ) < j := by exact_mod_cast hij
  unfold ct
  linarith

theorem Valid.gap (v : Valid d h) (hj : Legal d h j) (hij : i < j) :
    1 < ct h j - ct h i := by
  have hz := v.sorted (by omega : i ≤ j-1)
  have hx : h j < h i := by rcases hj.2 with h|h <;> omega
  have hx' : (h j:ℝ) < h i := by exact_mod_cast hx
  have hy : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  unfold ct
  linarith

theorem prob_pos (v : Valid d h) (hl : Legal d h i) (hi : i ≤ w) : 0 < prob d h w i := by
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by have := hl.1; omega)
  have h1 : 0 < (d:ℝ) + ct h i := by
    unfold ct
    linarith [show (h i:ℝ) < d by exact_mod_cast hl.1, Nat.cast_nonneg (α := ℝ) i]
  have h2 : 0 < (w:ℝ)+1-ct h i := by
    unfold ct
    linarith [show (i:ℝ) ≤ w by exact_mod_cast hi, Nat.cast_nonneg (α := ℝ) (h i)]
  apply mul_pos (div_pos h1 (mul_pos hd h2))
  apply prod_pos
  intro j _
  split
  · exact zero_lt_one
  next hn =>
    rcases lt_or_gt_of_ne hn with hj|hj
    · have hs := v.gap hl hj
      exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hs)
    · have hs := v.ct_mono hj
      have hneg := div_neg_of_pos_of_neg zero_lt_one (sub_neg.mpr hs)
      linarith

theorem prob_zero (v : Valid d h) (hn : ¬ Legal d h i) (hi : i ≤ w) : prob d h w i = 0 := by
  by_cases hx : i = 0
  · subst i
    have ht : h 0 = d := by
      have := v.atMost
      by_contra hne
      exact hn ⟨by omega, Or.inl rfl⟩
    simp [prob,ct,ht]
  have he : h (i-1) = h i := by
    have h1 := v.sorted (Nat.sub_le i 1)
    have h2 := v.le (i-1)
    by_contra hne
    exact hn ⟨by omega, Or.inr (by omega)⟩
  refine mul_eq_zero_of_right _ ?_
  apply prod_eq_zero (mem_range.mpr (by omega : i-1 < w+1))
  have hh : ct h i - ct h (i-1) = 1 := by
    rw [ct,ct,he,Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one]
    ring
  simp [hh,show i-1 ≠ i by omega]

end Transpose.Cells
