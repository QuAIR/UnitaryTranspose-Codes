module

public import Transpose.Freeze.Prob
public import Transpose.Cells.Branch

@[expose] public section

/-! The inverse-content estimate follows by taking a one-dimensional
finite difference of the normalized terminal probabilities. It applies
to arbitrarily many columns and includes diagrams containing full ones. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells
open Finset
variable {d i w : ℕ} {h : Columns}

theorem prob_nonnegative (v : Valid d h) (hi : i ≤ w) : 0 ≤ prob d h w i := by
  by_cases hl : Legal d h i
  · exact (prob_pos v hl hi).le
  · exact (prob_zero v hl hi).ge

theorem prob_recip_cell (hd : 0 < d) (v : Valid d h) (hi : i ≤ w) {x : ℝ}
    (hx : d + ct h i ≤ x) :
    (d:ℝ) * (prob d h w i / x) ≤
    ((d:ℝ)+1)*prob (d+1) h w i - d*prob d h w i := by
  have ht : (h i:ℝ) ≤ d := by exact_mod_cast v.le i
  have hn : 0 ≤ (d:ℝ) + ct h i := by
    unfold ct
    linarith [Nat.cast_nonneg (α := ℝ) i]
  rcases hn.eq_or_lt with hz | hp
  · have he : i = 0 := by
      unfold ct at hz
      exact_mod_cast (show (i:ℝ) = 0 by linarith [Nat.cast_nonneg (α := ℝ) i])
    subst i
    have h0 : h 0 = d := by
      simp only [ct,Nat.cast_zero] at hz
      exact_mod_cast (show (h 0:ℝ) = d by linarith)
    have v' : Valid (d+1) h :=
      ⟨by omega, by omega, v.sorted, v.finite⟩
    have h1 := prob_pos v' (i := 0) ⟨by omega,Or.inl rfl⟩ hi
    rw [prob_zero v (by intro hl; have := hl.1; omega) hi,zero_div,mul_zero,sub_zero]
    positivity
  have hw := sub_pos.mpr (pole_den h hi)
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (prob_nonnegative v hi) hp hx) (by positivity)) ?_
  apply le_of_eq
  rw [prob,prob,Nat.cast_succ]
  field_simp
  ring

theorem prob_recip (hd : 0 < d) (v : Valid d h) (hw : h w = 0) {x : ℕ → ℝ}
    (hx : ∀ i ≤ w, d + ct h i ≤ x i) :
    ∑ i ∈ range (w+1), prob d h w i / x i ≤ 1 / d := by
  have hs := sum_le_sum (s := range (w+1)) (fun i hi =>
    prob_recip_cell hd v (Nat.le_of_lt_succ (mem_range.mp hi)) (hx i (by
      have := mem_range.mp hi; omega)))
  rw [← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum,prob_sum hd v.sorted hw,
      prob_sum (Nat.succ_pos d) v.sorted hw] at hs
  rw [le_div_iff₀ (by positivity : (0:ℝ)<d)]
  linarith

theorem prob_log_tail (hd : 0 < d) (v : Valid d h) (hw : h w = 0) {x : ℕ → ℝ}
    (hx : ∀ i ≤ w, d + ct h i ≤ x i) (hp : ∀ i ≤ w, 0 < x i) (R : ℝ) :
    ∑ i ∈ range (w+1), prob d h w i * max (R - Real.log (x i)) 0 ≤ Real.exp R / d := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (prob_recip hd v hw hx)
    (Real.exp_pos R).le).trans (by rw [← mul_div_assoc,mul_one]))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hx' := hp i hi'
  rw [← mul_div_assoc,mul_comm (Real.exp R),mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (prob_nonnegative v hi')
  apply max_le _ (by positivity)
  have hh := Real.log_le_sub_one_of_pos (show 0 < Real.exp R / x i by positivity)
  rw [Real.log_div (Real.exp_pos _).ne' hx'.ne',Real.log_exp] at hh
  linarith

theorem prob_log_cap (hd : 0 < d) (v : Valid d h) (hw : h w = 0) {x : ℕ → ℝ}
    (hx : ∀ i ≤ w, d + ct h i ≤ x i) (hp : ∀ i ≤ w, 0 < x i) (R : ℝ) :
    R - Real.exp R / d ≤ ∑ i ∈ range (w+1), prob d h w i * min (Real.log (x i)) R := by
  have he (y : ℝ) : min y R = R - max (R-y) 0 := by
    rcases le_total y R with h|h
    · rw [min_eq_left h,max_eq_left (by linarith)]; ring
    · rw [min_eq_right h,max_eq_right (by linarith),sub_zero]
  simp_rw [he, mul_sub]
  rw [sum_sub_distrib,← sum_mul,prob_sum hd v.sorted hw,one_mul]
  exact sub_le_sub_left (prob_log_tail hd v hw hx hp R) _

end Transpose.Cells
