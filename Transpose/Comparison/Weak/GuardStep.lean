module

public import Transpose.Comparison.Weak.Guard

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

open Finset

theorem cost_step (hj : j ≤ n) (r : Marks) (a δ : ℝ) :
    cost n (shift r j δ) a - cost n r a =
    fee n (r j + δ - a) - fee n (r j - a) := by
  rw [cost,cost,sub_sub_sub_cancel_right,add_sub_add_left_eq_sub,← sum_sub_distrib,
    sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
  · simp [shift]
  exact fun k _ hk => by simp [shift,hk]

theorem cost_gain (hj : j ≤ n) (hi : i ≤ n) (hs : Near n s r 1)
    (ha : s i ≤ a) (h' : a ≤ s i+3*N n*width n+1)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    gain n |r j-r i| * δ ≤ cost n (shift s j δ) a - cost n s a := by
  rw [cost_step hj]
  have hx := N_one n
  have hw := width_large n
  have hw' := width_pos n
  have hu : width n * radius n |r j-r i| = 6*N n*width n + |r j-r i| := by
    rw [radius,mul_add,mul_div_cancel₀ _ hw'.ne']
    ring
  have ht : |s j-a| ≤ |r j-r i|+3*N n*width n+3 := by
    have hh := abs_sub_le (s j) (r j) a
    have hh' := abs_sub_le (r j) (r i) a
    have hl : |r i-a| ≤ 3*N n*width n+2 := by
      rw [abs_le]
      constructor <;> nlinarith only [ha,h',abs_le.mp (hs i hi),hx,hw,
        mul_le_mul_of_nonneg_right hx hw'.le]
    linarith only [hh,hh',hl,hs j hj]
  rw [show δ = (s j+δ-a)-(s j-a) by ring] -- rewrite only in the left side below
  simp only [show s j+((s j+δ-a)-(s j-a))-a = s j+δ-a by ring]
  apply fee_cost (abs_nonneg _) (by linarith)
  · rw [hu]
    linarith only [ht,mul_le_mul_of_nonneg_right hx hw'.le,hw]
  rw [hu,show s j+δ-a = s j-a+δ by ring]
  have hh := abs_add_le (s j-a) δ
  rw [abs_of_pos hd] at hh
  linarith only [ht,mul_le_mul_of_nonneg_right hx hw'.le,hw,hd',hh]

theorem guard_gain (hi : i ≤ n) (hj : j ≤ n) (hs : Near n s r 1)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    gain n |r j-r i| * δ ≤ guardVal n i (shift s j δ) - guardVal n i s := by
  rw [le_sub_iff_add_le]
  apply guard_lower
  intro a ha
  have hu : s i ≤ a := le_trans (show _ ≤ shift s j δ i by
    simp only [shift,le_add_iff_nonneg_right]
    split <;> linarith) ha
  rcases le_or_gt a (s i+3*N n*width n+1) with hl|hl
  · linarith only [cost_gain hj hi hs hu hl hd hd',guard_le n hu]
  have hδ := mul_le_mul_of_nonneg_right (gain_le n (abs_nonneg (r j-r i))) hd.le
  linarith only [hl,hδ,hd',guard_high n i s,(cost_bounds n (shift s j δ) a).1]

end Transpose.Weak
