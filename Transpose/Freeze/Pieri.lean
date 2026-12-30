module

public import Transpose.Freeze.Factors

@[expose] public section

/-! An elementary partial fraction identity and the normalization of the
rational mark weights, proved without invoking a representation theorem. -/
noncomputable section
open Finset
namespace Transpose.Freeze.Weyl

def factor (y x : ℝ) : ℝ := (y - x + 1) / (y - x)

def coeff (x : Profile) (n i : ℕ) :=
  ∏ j ∈ range n, if j = i then 1 else factor (x i) (x j)

def incr (x : Profile) (n : ℕ) : Prop :=
  ∀ i j, i < j → j < n → x i < x j

theorem incr.prev {x : Profile} {n : ℕ} (h : incr x (n+1)) : incr x n :=
  fun i j hij hj => h i j hij (by omega)

theorem coeff_old (x : Profile) {n i : ℕ} (hi : i < n) :
    coeff x (n+1) i = coeff x n i * factor (x i) (x n) := by
  rw [coeff, prod_range_succ, ite_eq_right hi.ne']
  rfl

theorem coeff_last (x : Profile) (n : ℕ) :
    coeff x (n+1) n = ∏ j ∈ range n, factor (x n) (x j) := by
  rw [coeff, prod_range_succ, ite_eq_left rfl, mul_one]
  exact prod_congr rfl fun i hi => ite_eq_right (mem_range.mp hi).ne

theorem fraction_step {x y z : ℝ} (hx : x < y) (hz : z ≠ x) (hy : z ≠ y) (a : ℝ) :
    a * factor x y / (z-x) =
      a / (z-x) * factor z y - a / (y-x) * (1 / (z-y)) := by
  have hx' := sub_pos.mpr hx
  have hy' := sub_ne_zero.mpr hy
  have hz' := sub_ne_zero.mpr hz
  have hx'' := sub_ne_zero.mpr hx.ne
  unfold factor
  field_simp
  ring

theorem factor_split {x y : ℝ} (h : x ≠ y) :
    factor x y = 1 + 1 / (x-y) := by
  have h' := sub_ne_zero.mpr h
  unfold factor
  field_simp

theorem fractions {x : Profile} {n : ℕ} (h : incr x n)
    {z : ℝ} (hz : ∀ i < n, z ≠ x i) :
    (∏ j ∈ range n, factor z (x j)) =
    1 + ∑ i ∈ range n, coeff x n i / (z - x i) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hj (i : ℕ) (hi : i < n) := h i n hi (by omega)
    have h1 := ih h.prev (z := z) fun i hi => hz i (by omega)
    have h2 := ih h.prev (z := x n) fun i hi => (hj i hi).ne'
    have e : (∑ i ∈ range n, coeff x (n+1) i / (z - x i)) =
        (∑ i ∈ range n, coeff x n i / (z - x i)) * factor z (x n) -
        (∑ i ∈ range n, coeff x n i / (x n - x i)) * (1 / (z - x n)) := by
      rw [sum_mul, sum_mul, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      have hl := mem_range.mp hi
      rw [coeff_old x hl]
      exact fraction_step (hj i hl) (hz i (by omega)) (hz n (by omega)) _
    rw [prod_range_succ, sum_range_succ, coeff_last, e, h1, h2,
      factor_split (hz n (by omega))]
    ring

theorem coeff_sum {x : Profile} {n : ℕ} (h : incr x n) :
    ∑ i ∈ range n, coeff x n i = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hj (i : ℕ) (hi : i < n) := h i n hi (by omega)
    have h1 := fractions h.prev (z := x n) fun i hi => (hj i hi).ne'
    have e : (∑ i ∈ range n, coeff x (n+1) i) =
        (∑ i ∈ range n, coeff x n i) -
        (∑ i ∈ range n, coeff x n i / (x n - x i)) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      have hl := mem_range.mp hi
      rw [coeff_old x hl, factor_split (hj i hl).ne, ← neg_sub (x n) (x i), div_neg]
      ring
    rw [sum_range_succ, coeff_last, h1, e, ih h.prev, Nat.cast_succ]
    ring

theorem coeff_unit {x : Profile} {n : ℕ} (h : incr x n)
    (hn : 0 < n) (h0 : x 0 = 0) :
    ∑ i ∈ range n, coeff x n i / (x i + 1) = 1 := by
  have hz (i : ℕ) (hi : i < n) : -1 ≠ x i := by
    rcases (Nat.zero_le i).eq_or_lt with h'|h'
    · rw [← h', h0]; norm_num
    · linarith [h _ _ h' hi]
  have he := fractions h hz
  have h1 : ∏ j ∈ range n, factor (-1) (x j) = 0 := by
    apply prod_eq_zero (mem_range.mpr hn)
    rw [factor, h0]
    norm_num
  have h2 : (∑ i ∈ range n, coeff x n i / (-1-x i)) =
      -(∑ i ∈ range n, coeff x n i / (x i+1)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [show -1 - x i = -(x i + 1) by ring, div_neg]
  rw [h1, h2] at he
  linarith

def weights (d : ℝ) (x : Profile) (n i : ℕ) : ℝ :=
  (d + n - 1 - x i) / (d*(x i+1)) * coeff x n i

theorem normalization {x : Profile} {n : ℕ} {d : ℝ} (hd : 0 < d)
    (h : incr x n) (hn : 0 < n) (h0 : x 0 = 0) :
    ∑ i ∈ range n, weights d x n i = 1 := by
  have he : ∑ i ∈ range n, d * weights d x n i =
      (d+n) * (∑ i ∈ range n, coeff x n i / (x i+1)) -
      ∑ i ∈ range n, coeff x n i := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have hx : 0 < x i + 1 := by
      rcases (Nat.zero_le i).eq_or_lt with h'|h'
      · rw [← h', h0]; norm_num
      · linarith [h _ _ h' (mem_range.mp hi)]
    unfold weights
    field_simp
    ring
  rw [← mul_sum, coeff_unit h hn h0, coeff_sum h] at he
  apply mul_left_cancel₀ hd.ne'
  linarith

end Transpose.Freeze.Weyl
