module

public import Transpose.Comparison.Weak.Space

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

/-- A positive slope in every direction, together with a jump for each
level reached. The payment for this comparison is polynomial in the width. -/
def N (n : ℕ) := (n:ℝ)+1
def width (n : ℕ) := 1000 * N n
def radius (n : ℕ) (t : ℝ) := 6*N n + t/width n
def gain (n : ℕ) (t : ℝ) := 1/(radius n t)^2

theorem N_one (n : ℕ) : 1 ≤ N n := by simp [N]
theorem N_pos (n : ℕ) : 0 < N n := lt_of_lt_of_le zero_lt_one (N_one _)
theorem width_large (n : ℕ) : 1000 ≤ width n := by
  unfold width
  linarith [N_one n]
theorem width_pos (n : ℕ) : 0 < width n := by linarith [width_large n]
theorem radius_ge (n : ℕ) (ht : 0 ≤ u) : 1 ≤ radius n u := by
  unfold radius
  linarith [N_one n,div_nonneg ht (width_pos n).le]
theorem gain_pos (n : ℕ) (ht : 0 ≤ u) : 0 < gain n u :=
  div_pos zero_lt_one (pow_pos (zero_lt_one.trans_le (radius_ge n ht)) _)
theorem gain_le (n : ℕ) (ht : 0 ≤ u) : gain n u ≤ 1 :=
  (div_le_one (pow_pos (zero_lt_one.trans_le (radius_ge n ht)) _)).mpr
    (one_le_pow₀ (radius_ge n ht))

def bump (n : ℕ) (x : ℝ) := width n * x / (width n + |x|)
def fee (n : ℕ) (x : ℝ) := bump n x - if x ≤ 0 then width n else 0

theorem bump_bounds (n : ℕ) (x : ℝ) : |bump n x| ≤ width n := by
  have hd := width_pos n
  rw [bump,abs_div,abs_mul,abs_of_pos hd,abs_of_pos (by positivity : 0 < width n + |x|)]
  exact (div_le_iff₀ (by positivity : 0 < width n + |x|)).mpr
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd.le) hd.le)

theorem fee_low (n : ℕ) (x : ℝ) : -(2*width n) ≤ fee n x := by
  unfold fee
  split <;> linarith [(abs_le.mp (bump_bounds n x)).1,width_pos n]

theorem fee_high (n : ℕ) (x : ℝ) : fee n x ≤ width n := by
  unfold fee
  split <;> linarith [(abs_le.mp (bump_bounds n x)).2,width_pos n]

theorem bump_diff (n : ℕ) (h : a ≤ b) :
    width n ^ 2 * (b-a) ≤ (bump n b - bump n a) *
      ((width n + |a|) * (width n + |b|)) := by
  have hd := width_pos n
  unfold bump
  have hb : 0 < width n + |b| := by positivity
  have ha : 0 < width n + |a| := by positivity
  have h₀ : a * |b| ≤ b * |a| := by
    rcases le_total 0 a with hu|hu
    · simp [abs_of_nonneg hu,abs_of_nonneg (hu.trans h),mul_comm]
    rcases le_total b 0 with hv|hv
    · simp [abs_of_nonpos hu,abs_of_nonpos hv,mul_comm]
    exact (mul_nonpos_of_nonpos_of_nonneg hu (abs_nonneg _)).trans
      (mul_nonneg hv (abs_nonneg _))
  have he : (width n * b / (width n+|b|) - width n * a / (width n+|a|)) *
      ((width n+|a|)*(width n+|b|)) =
      width n*b*(width n+|a|) - width n*a*(width n+|b|) := by
    field_simp
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h₀ hd.le]

theorem bump_mono (n : ℕ) : Monotone (bump n) := by
  intro a b hab
  have hd := width_pos n
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    ((mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hab)).trans (bump_diff n hab))
    (by positivity))

theorem fee_diff (n : ℕ) (h : a ≤ b) :
    bump n b - bump n a ≤ fee n b - fee n a := by
  unfold fee
  split_ifs <;> linarith [width_pos n]

theorem fee_mono (n : ℕ) : Monotone (fee n) := by
  intro a b hab
  exact sub_nonneg.mp ((sub_nonneg.mpr (bump_mono n hab)).trans (fee_diff n hab))

theorem fee_jump (n : ℕ) (ha : a ≤ 0) (hb : 0 < b) :
    width n ≤ fee n b - fee n a := by
  simp only [fee,ha,hb.not_ge,↓reduceIte]
  linarith only [bump_mono n (ha.trans hb.le)]

theorem fee_cost (ht : 0 ≤ u) (h : a ≤ b)
    (ha : width n + |a| ≤ width n * radius n u)
    (hb : width n + |b| ≤ width n * radius n u) :
    gain n u * (b-a) ≤ fee n b - fee n a := by
  have hd := width_pos n
  have hr : 0 < radius n u := zero_lt_one.trans_le (radius_ge n ht)
  have he := mul_le_mul ha hb (by positivity) (by positivity)
  have hq := (bump_diff n h).trans (mul_le_mul_of_nonneg_left he
    (sub_nonneg.mpr (bump_mono n h)))
  apply le_trans _ (fee_diff n h)
  rw [gain,← mul_div_right_comm,one_mul,div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ (show 0 < width n ^ 2 by positivity)).mp
  linarith only [hq]

end Transpose.Weak
