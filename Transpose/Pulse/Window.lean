module

public import Transpose.Pulse.Ratio

@[expose] public section

/-! Finite prefix masses and the margin for a moving window. -/
noncomputable section
set_option autoImplicit false
open Finset
namespace Transpose.Pulse

structure Shape where
  L : ℕ
  J : ℕ
  r : ℝ
  w : ℕ → ℝ
  ramp : Ramp L J r w

namespace Shape
variable (s : Shape)

def S : ℕ := s.L - 1

theorem length : 4 ≤ s.L := by exact_mod_cast s.ramp.length
theorem Lpos : 0 < (s.L:ℝ) := by linarith [s.ramp.length]
theorem Spos : 0 < s.S := by unfold S; have := s.length; omega
theorem S_succ : s.S + 1 = s.L := by unfold S; have := s.length; omega
theorem wpos (i : ℕ) : 0 < s.w i := s.ramp.pos.trans_le (s.ramp.lower i)
theorem gap : 0 < 1 - s.r^2 := by nlinarith [s.ramp.pos, s.ramp.lt_one]
theorem gap_lower : 1/(s.L:ℝ) ≤ 1 - s.r^2 := by
  rw [div_le_iff₀ s.Lpos]
  have h : 1 ≤ 2*s.r := by nlinarith [s.ramp.length, s.ramp.defining]
  have hh : 0 ≤ s.r * (1-s.r) := mul_nonneg s.ramp.pos.le (sub_nonneg.mpr s.ramp.lt_one.le)
  linarith [s.ramp.defining, mul_nonneg s.Lpos.le hh]

/-- P i uses the original pulse time i-L, including its short initial segment. -/
def P : ℕ → ℝ
  | 0 => s.r ^ s.L
  | i + 1 => P i / s.w (i + 1)

/-- Nonnegative block amplitude. Only B (i+1) is used. -/
def B (i : ℕ) : ℝ := s.P i * (1 - s.r*s.w i) / Real.sqrt (1 - s.r^2)

/-- Squared mass accumulated up to the current block. -/
def A : ℕ → ℝ
  | 0 => (s.P 0)^2
  | i + 1 => A i + (s.B (i + 1))^2

theorem Ppos (i : ℕ) : 0 < s.P i := by
  induction i with
  | zero => exact pow_pos s.ramp.pos _
  | succ i ih => exact div_pos ih (s.wpos _)

theorem Pstep (i : ℕ) : s.P (i+1) * s.w (i+1) = s.P i :=
  div_mul_cancel₀ _ (s.wpos _).ne'

theorem Bnonneg (i : ℕ) : 0 ≤ s.B i :=
  div_nonneg (mul_nonneg (s.Ppos _).le (sub_nonneg.mpr (s.ramp.upper _))) (Real.sqrt_nonneg _)

theorem Btail (i : ℕ) (hi : s.L + s.J ≤ i) : s.B i = 0 := by
  simp [B, s.ramp.tail i hi]

theorem Bsq (i : ℕ) :
    (s.B i)^2 = (s.P i)^2 * ((1 - s.r*s.w i)^2 / (1 - s.r^2)) := by
  rw [B, div_pow, Real.sq_sqrt s.gap.le, mul_pow, mul_div_assoc]

theorem Prec (i : ℕ) :
    s.r*s.P i + Real.sqrt (1-s.r^2)*s.B (i+1) = s.P (i+1) := by
  have hp := Real.sqrt_pos.mpr s.gap
  rw [B, ← s.Pstep i]
  field_simp
  ring

theorem Phead (i : ℕ) (hi : i ≤ s.L) : s.P i = s.r^(s.L-i) := by
  induction i with
  | zero => simp [P]
  | succ i ih =>
    have ht := s.Pstep i
    rw [s.ramp.head _ hi, ih (by omega), show s.L-i = s.L-(i+1)+1 by omega, pow_succ] at ht
    exact mul_right_cancel₀ s.ramp.pos.ne' ht

theorem Ahead (i : ℕ) (hi : i ≤ s.L) : s.A i = (s.P i)^2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hp := s.gap.ne'
    rw [A, ih (by omega), s.Bsq, ← s.Pstep i, s.ramp.head _ hi]
    field_simp
    ring

@[simp] theorem Pstart : s.P s.L = 1 := by simp [s.Phead _ le_rfl]
@[simp] theorem Astart : s.A s.L = 1 := by simp [s.Ahead _ le_rfl]

theorem Atail (i : ℕ) (hi : s.L+s.J ≤ i) : s.A i = s.A (s.L+s.J) := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih => rw [A, ih, s.Btail (i+1) (by omega)]; ring

theorem Amono : Monotone s.A := by
  apply monotone_nat_of_le_succ
  intro i
  rw [A]
  linarith [sq_nonneg (s.B (i+1))]

theorem Ple {i a : ℕ} (ha : a ≤ i) : s.P (i-a) ≤ s.P i * (s.w i)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h : i-(a+1)+1 = i-a := by omega
    calc
      _ = s.P (i-a) * s.w (i-a) := by rw [← s.Pstep (i-(a+1)), h]
      _ ≤ s.P i * s.w i ^ a * s.w i :=
        mul_le_mul (ih (by omega)) (s.ramp.mono (by omega)) (s.wpos _).le
          ((s.Ppos _).le.trans (ih (by omega)))
      _ = _ := by rw [pow_succ, mul_assoc]

theorem P_lower (k : ℕ) : s.r^k ≤ s.P (s.L+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc
      _ ≤ s.P (s.L+k)*s.r := mul_le_mul_of_nonneg_right ih s.ramp.pos.le
      _ = s.P (s.L+k+1)*(s.r*s.w (s.L+k+1)) := by rw [← s.Pstep (s.L+k)]; ring
      _ ≤ s.P (s.L+k+1) := mul_le_of_le_one_right (s.Ppos _).le (s.ramp.upper _)

theorem wpow (i : ℕ) {a : ℕ} (ha : a ≤ s.L) : s.w i ^ a ≤ 16 := by
  have h₁ := s.ramp.power.trans (pow_le_pow_of_le_one s.ramp.pos.le s.ramp.lt_one.le ha)
  have h₂ := pow_le_one₀ (mul_nonneg s.ramp.pos.le (s.wpos i).le) (s.ramp.upper i) (n := a)
  rw [mul_pow] at h₂
  linarith [mul_le_mul_of_nonneg_right h₁ (pow_nonneg (s.wpos i).le a)]

private def weight (i : ℕ) := (1 - s.r*s.w i)^2 / (1 - s.r^2)

private theorem weight_diff {i j : ℕ} (hij : i ≤ j) :
    s.weight i - s.weight j ≤ 2*(s.w j - s.w i) := by
  unfold weight
  rw [← sub_div, div_le_iff₀ s.gap]
  have hm := s.ramp.mono hij
  have hf : (1-s.r*s.w i)-(1-s.r*s.w j) ≤ s.w j - s.w i := by
    nlinarith [s.ramp.lt_one]
  have hg : (1-s.r*s.w i)+(1-s.r*s.w j) ≤ 2*(1 - s.r^2) := by
    nlinarith [s.ramp.lower i, s.ramp.lower j, s.ramp.pos]
  have hh := mul_le_mul hf hg (by linarith [s.ramp.upper i, s.ramp.upper j])
    (sub_nonneg.mpr hm)
  linarith

private theorem B_bound {j a : ℕ} (ha : a ≤ j) (haL : a ≤ s.L) :
    (s.B (j-a))^2 ≤ (s.P j)^2 *
      (s.weight j*(s.w j^a)^2 + 512*(s.w j-s.w (j-s.L))) := by
  have hw : 0 ≤ s.weight (j-a) := div_nonneg (sq_nonneg _) s.gap.le
  have hm := s.ramp.mono (show j-s.L ≤ j-a by omega)
  have hm' := s.ramp.mono (show j-s.L ≤ j by omega)
  have hf := s.weight_diff (show j-a ≤ j by omega)
  have hw' := pow_le_pow_left₀ (pow_nonneg (s.wpos j).le a) (s.wpow j haL) 2
  have hd : s.weight (j-a) - s.weight j ≤ 2*(s.w j - s.w (j-s.L)) := by linarith
  have hc := mul_le_mul hd hw' (sq_nonneg _) (by linarith)
  rw [s.Bsq]
  calc
    _ ≤ (s.P j*s.w j^a)^2 * s.weight (j-a) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (s.Ppos _).le (s.Ple ha) 2) hw
    _ = (s.P j)^2 * (s.weight (j-a)*(s.w j^a)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

theorem A_integral (j k : ℕ) (hk : k ≤ j) :
    s.A j - s.A (j-k) = ∑ a ∈ range k, (s.B (j-a))^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← ih (by omega)]
    have h : s.A (j-k) = s.A (j-(k+1)) + s.B (j-k)^2 := by
      have hh : s.A (j-(k+1)+1) = s.A (j-(k+1)) + s.B (j-(k+1)+1)^2 := by rw [A]
      rwa [show j-(k+1)+1=j-k by omega] at hh
    rw [h]
    ring

/-- The full finite window, with all the perturbations accumulated. -/
theorem margin (j : ℕ) (hj : s.L ≤ j) :
    s.A j - s.A (j-s.L) ≤ (1-1/131072/s.L)*(s.P j)^2 := by
  let δ := s.w j-s.w (j-s.L)
  have hs : (s.L:ℝ)*δ ≤ (1/(s.L:ℝ) + ((s.L:ℝ)*(s.w j-1))^2)/268435456 :=
    s.ramp.slow _ _ (by omega) (by omega)
  have hg := window_gap s.ramp.length s.ramp.defining s.ramp.pos s.ramp.lt_one
    s.ramp.power (s.ramp.lower j) (s.ramp.upper j) (s.ramp.bounded j)
  have h : window s.L s.r (s.w j) + s.L*(512*δ) ≤ 1-1/131072/s.L := by
    have hx : 1/131072/(s.L:ℝ) = (1/(s.L:ℝ))/131072 := by ring
    rw [hx]
    have hp := s.Lpos
    linarith [sq_nonneg ((s.L:ℝ)*(s.w j-1)), show 0 ≤ 1/(s.L:ℝ) by positivity]
  rw [s.A_integral j s.L hj]
  calc
    _ ≤ ∑ a ∈ range s.L, (s.P j)^2 * (s.weight j*(s.w j^a)^2 + 512*δ) := by
      apply sum_le_sum
      intro i hi
      have hi' := (mem_range.mp hi).le
      exact s.B_bound (hi'.trans hj) hi'
    _ = (s.P j)^2 * (window s.L s.r (s.w j) + s.L*(512*δ)) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      rfl
    _ ≤ _ := by rw [mul_comm _ (s.P j ^ 2)]; exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- The original indexing at nonnegative times. -/
theorem margin_from_start (j : ℕ) :
    s.A (s.L+j) - s.A j ≤ (1-1/131072/s.L)*(s.P (s.L+j))^2 := by
  simpa using s.margin (s.L+j) (by omega)

end Shape
end Transpose.Pulse
