module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The finite geometric-window estimate for the full array. -/
noncomputable section
open Finset

namespace Transpose.Pulse

def series (k : ℕ) (w : ℝ) : ℝ := ∑ i ∈ range k, w ^ i

def window (L : ℕ) (r w : ℝ) : ℝ :=
  (1 - r * w) ^ 2 / (1 - r ^ 2) * ∑ i ∈ range L, (w ^ i) ^ 2

def factor (L : ℕ) (r w : ℝ) : ℝ :=
  1 + w ^ L - (1 - r) * series (L + 1) w

theorem series_mul (k : ℕ) (w : ℝ) :
    (1 - w) * series k w = 1 - w ^ k := by
  unfold series
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    rw [mul_add, ih]
    ring

theorem series_sq_mul (k : ℕ) (w : ℝ) :
    (1 - w ^ 2) * (∑ i ∈ range k, (w ^ i) ^ 2) = 1 - (w ^ k) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ w k]
    rw [mul_add, ih]
    ring

theorem series_rev (k : ℕ) (w : ℝ) :
    (∑ i ∈ range (k + 1), w ^ (k - i)) = series (k + 1) w := by
  unfold series
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ', sum_range_succ (fun i => w ^ i)]
    simpa using congrArg (fun a : ℝ => a + w ^ (k + 1)) ih

theorem factor_mul (L : ℕ) (r w : ℝ) :
    (1 - w) * factor L r w = (1 - r * w) * w ^ L - (w - r) := by
  unfold factor
  have h := series_mul (L + 1) w
  rw [pow_succ] at h
  linear_combination -(1 - r) * h

/-- A difference of squares turns the deficit into a product of two factors. -/
theorem window_factor (L : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (w : ℝ) :
    (1 - r ^ 2) * (1 + w) * (1 - window L r w) =
      factor L r w * ((1 - r*w) * w^L + (w - r)) := by
  have hpos : 0 < 1 - r ^ 2 := by nlinarith
  have hne := hpos.ne'
  by_cases hw : w = 1
  · subst w
    simp [window, factor, series]
    field_simp
    ring
  · apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hw))
    have hfac := factor_mul L r w
    have hsum := series_sq_mul L w
    have ha : (1 - r^2) * window L r w =
        (1-r*w)^2 * ∑ i ∈ range L, (w^i)^2 := by
      unfold window
      field_simp
    calc
      _ = (1-w^2) * ((1-r^2) - (1-r^2)*window L r w) := by ring
      _ = (1-w^2)*(1-r^2) - (1-r*w)^2*(1-(w^L)^2) := by
        rw [ha, ← hsum]
        ring
      _ = ((1-r*w)*w^L - (w-r)) * ((1-r*w)*w^L + (w-r)) := by ring
      _ = _ := by rw [← hfac, mul_assoc]

theorem sum_reflected_products (L : ℕ) (w : ℝ) :
    (∑ i ∈ range (L+1), (1 - w^i) * (1 - w^(L-i))) =
      ((L:ℝ)+1)*(1+w^L) - 2*series (L+1) w := by
  calc
    _ = ∑ i ∈ range (L+1), ((1+w^L) - w^i - w^(L-i)) := by
      apply sum_congr rfl
      intro i hi
      have h : i ≤ L := Nat.le_of_lt_succ (mem_range.mp hi)
      have hprod : w^i*w^(L-i) = w^L := by rw [← pow_add, Nat.add_sub_of_le h]
      nlinarith
    _ = _ := by
      rw [sum_sub_distrib, sum_sub_distrib, series_rev, sum_const, card_range, nsmul_eq_mul]
      unfold series
      push_cast
      ring

theorem factor_identity (L : ℕ) {r : ℝ} (hr : ((L:ℝ)+2)*r = L) (w : ℝ) :
    ((L:ℝ)+2) * factor L r w =
      1 + w^L + ∑ i ∈ range (L+1), (1 - w^i)*(1 - w^(L-i)) := by
  rw [sum_reflected_products]
  unfold factor
  linear_combination (series (L+1) w) * hr

theorem sum_range_linear (L : ℕ) :
    (∑ i ∈ range (L+1), (i:ℝ)) = (L:ℝ)*(L+1)/2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem sum_range_weights (L : ℕ) :
    (∑ i ∈ range (L+1), (i:ℝ)*((L:ℝ)-i)) = (L:ℝ)*((L:ℝ)^2-1)/6 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    have h : (∑ i ∈ range (L+1), (i:ℝ)*((L.succ:ℝ)-i)) =
        (∑ i ∈ range (L+1), (i:ℝ)*((L:ℝ)-i)) + ∑ i ∈ range (L+1), (i:ℝ) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      push_cast
      ring
    rw [h, ih, sum_range_linear]
    push_cast
    ring

theorem series_lower (k : ℕ) {r w : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hrw : r ≤ w) :
    (k:ℝ) * r^k ≤ series k w := by
  have h : (∑ _i ∈ range k, r^k) ≤ series k w := by
    apply sum_le_sum
    intro i hi
    exact le_trans (pow_le_pow_of_le_one hr hr1 (mem_range.mp hi).le)
      (pow_le_pow_left₀ hr hrw i)
  simpa [nsmul_eq_mul] using h

theorem reflected_product_lower (L i : ℕ) (hi : i ≤ L) {r w : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hrw : r ≤ w) :
    (1-w)^2 * r^L * ((i:ℝ)*((L:ℝ)-i)) ≤ (1-w^i)*(1-w^(L-i)) := by
  have hs := mul_le_mul (series_lower i hr hr1 hrw)
    (series_lower (L-i) hr hr1 hrw) (by positivity)
    (le_trans (by positivity) (series_lower i hr hr1 hrw))
  calc
    _ = (1-w)^2 * (((i:ℝ)*r^i)*(((L-i:ℕ):ℝ)*r^(L-i))) := by
      rw [Nat.cast_sub hi]
      have hp : r^i*r^(L-i) = r^L := by rw [← pow_add, Nat.add_sub_of_le hi]
      rw [← hp]
      ring
    _ ≤ (1-w)^2 * (series i w * series (L-i) w) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by rw [← series_mul i, ← series_mul (L-i)]; ring

theorem factor_lower {L : ℕ} (hL : 4 ≤ (L:ℝ)) {r w : ℝ}
    (hdef : ((L:ℝ)+2)*r = L)
    (hr : 0 < r) (hr1 : r < 1) (hrL : 1/16 ≤ r^L) (hrw : r ≤ w) :
    1/(2*(L:ℝ)) + (L:ℝ)^2/256*(1-w)^2 ≤ factor L r w := by
  have hLp : 0 < (L:ℝ) := by linarith
  have hw : 0 < w := lt_of_lt_of_le hr hrw
  have hsum : (1-w)^2 * r^L * ((L:ℝ)*((L:ℝ)^2-1)/6) ≤
      ∑ i ∈ range (L+1), (1 - w^i)*(1 - w^(L-i)) := by
    rw [← sum_range_weights, mul_sum]
    apply sum_le_sum
    intro i hi
    exact reflected_product_lower L i (Nat.le_of_lt_succ (mem_range.mp hi)) hr.le hr1.le hrw
  have hl1 : ((L:ℝ)+2)*(1/(2*L)) ≤ 1 := by
    field_simp
    linarith
  have hl2 : ((L:ℝ)+2) * ((L:ℝ)^2/256) ≤ r^L * ((L:ℝ)*((L:ℝ)^2-1)/6) := by
    have hm := mul_le_mul_of_nonneg_right hrL
      (show 0 ≤ (L:ℝ)*((L:ℝ)^2-1)/6 by
        have : 0 ≤ (L:ℝ)^2 - 1 := by nlinarith
        positivity)
    have hc := mul_nonneg (show 0 ≤ (L:ℝ) - 4 by linarith) (sq_nonneg (L:ℝ))
    have hd := mul_nonneg (show 0 ≤ (L:ℝ) - 4 by linarith) hLp.le
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ)+2 by positivity)
  rw [factor_identity L hdef]
  have hb := mul_le_mul_of_nonneg_right hl2 (sq_nonneg (1-w))
  linarith [pow_nonneg hw.le L]

theorem window_gap {L : ℕ} (hL : 4 ≤ (L:ℝ)) {r w : ℝ}
    (hdef : ((L:ℝ)+2)*r = L)
    (hr : 0 < r) (hr1 : r < 1) (hrL : 1/16 ≤ r^L)
    (hrw : r ≤ w) (hwr : r*w ≤ 1) (hw2 : w ≤ 2) :
    (1 / (L:ℝ) + ((L:ℝ)*(w-1))^2)/65536 ≤ 1 - window L r w := by
  have hLp : 0 < (L:ℝ) := by linarith
  have hw : 0 < w := lt_of_lt_of_le hr hrw
  have hnr : 0 < 1-r := by linarith
  have hpos : 0 < 1-r^2 := by nlinarith
  have hg : (1-r)/16 ≤ (1-r*w)*w^L+(w-r) := by
    rcases le_total w 1 with hl | hl
    · have hpow := hrL.trans (pow_le_pow_left₀ hr.le hrw L)
      have hp := mul_le_mul (show 1-r ≤ 1-r*w by nlinarith) hpow
        (by norm_num) (show 0 ≤ 1-r*w by linarith)
      linarith
    · have hp := mul_nonneg (show 0 ≤ 1-r*w by linarith) (pow_nonneg hw.le L)
      linarith
  have hb := factor_lower hL hdef hr hr1 hrL hrw
  have hb0 : 0 ≤ factor L r w := le_trans (by positivity) hb
  have hden : (1-r^2)*(1+w) ≤ 6*(1-r) := by
    have hm := mul_le_mul_of_nonneg_right (show w ≤ 2 by assumption) hpos.le
    nlinarith [sq_nonneg (1-r)]
  have hk : factor L r w / 96 ≤ 1 - window L r w := by
    apply le_of_mul_le_mul_left _ (show 0 < (1-r^2)*(1+w) by positivity)
    rw [window_factor L hr hr1 w]
    have h₁ := mul_le_mul_of_nonneg_right hden hb0
    have h₂ := mul_le_mul_of_nonneg_left hg hb0
    linarith
  have hx : 1/(2*(L:ℝ)) = (1/(L:ℝ))/2 := by field_simp
  rw [hx] at hb
  have haux : 0 ≤ (1/(L:ℝ)) := by positivity
  linarith [sq_nonneg ((L:ℝ)*(w-1))]

end Transpose.Pulse
