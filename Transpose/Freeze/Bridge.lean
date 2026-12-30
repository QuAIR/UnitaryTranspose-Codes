module

public import Transpose.Freeze.Ready

@[expose] public section

/-! The penultimate sweep is a linear combination of two adjacent atoms.
Only a one-sided bound on its entrance at height zero is needed. -/
noncomputable section
open Finset
namespace Transpose.Freeze

def Sweep.mix {m : ℕ} (X Y : Sweep m) (a b : ℝ) : Sweep m where
  H i t := a * X.H i t + b * Y.H i t
  V i t := a * X.V i t + b * Y.V i t
  boundary i hi := by simp [X.boundary i hi, Y.boundary i hi]
  rotJ i hi t ht := by
    rw [X.rotJ i hi t ht, Y.rotJ i hi t ht]
    unfold backJ
    ring
  rotK i hi t ht := by
    rw [X.rotK i hi t ht, Y.rotK i hi t ht]
    unfold backK
    ring

namespace Atom
variable {m : ℕ}

theorem pure_output (hm : 0 < m) : (sweep m 0).V m 0 ^ 2 = 1 := by
  simpa [Sweep.output] using (output_law hm).total

theorem pure_input (hm : 0 < m) : (sweep m 0).input 0 = ((m:ℝ)+1)/(2*m) := by
  rw [input_at hm le_rfl]
  simp only [Nat.cast_zero, zero_add, sub_zero, mul_one]
  rw [mul_comm (m:ℝ) 2]

theorem pure_bound (hm : 1000 ≤ m) : (sweep m 0).input 0 ≤ 51/100 := by
  have h : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have h0 : (0:ℝ) < m := by linarith
  rw [pure_input (by omega), div_le_iff₀ (by positivity)]
  linarith

theorem second_left (hm : 1 < m) :
    (sweep m 1).V m 0 ^ 2 = ((m:ℝ)-1)/(2*m) := by
  have h : (1:ℝ) < m := by exact_mod_cast hm
  have h0 : (0:ℝ) < m := by linarith
  change (sweep m 1).output 0 = _
  rw [output_at hm (by omega)]
  simp only [Nat.cast_one, Nat.cast_zero, sub_zero]
  field_simp
  ring

theorem second_right (hm : 1 < m) :
    (sweep m 1).V m 1 ^ 2 = ((m:ℝ)+1)/(2*m) := by
  have h : (1:ℝ) < m := by exact_mod_cast hm
  have h0 : (0:ℝ) < m := by linarith
  have h1 := sub_pos.mpr h
  change (sweep m 1).output 1 = _
  rw [output_at hm le_rfl]
  simp only [Nat.cast_one, sub_add_cancel]
  field_simp
  ring

theorem V_nonneg (m u t : ℕ) : 0 ≤ (sweep m u).V m t := by
  change 0 ≤ V m u m t
  unfold V
  split
  · rename_i h
    have hx : (0:ℝ) ≤ m-u := sub_nonneg.mpr (by exact_mod_cast h.1)
    unfold L J
    positivity
  · exact le_rfl

def beta (m : ℕ) := Real.sqrt (1/3) / (sweep m 1).V m 1
def alpha (m : ℕ) :=
  (Real.sqrt (2/3) - beta m * (sweep m 1).V m 0) / (sweep m 0).V m 0
def bridge (m : ℕ) := (sweep m 0).mix (sweep m 1) (alpha m) (beta m)

theorem beta_exact (hm : 1 < m) : beta m * (sweep m 1).V m 1 = Real.sqrt (1/3) := by
  have h0 : 0 < m := by omega
  have h : 0 < (sweep m 1).V m 1 ^ 2 := by rw [second_right hm]; positivity
  exact div_mul_cancel₀ _ (ne_of_apply_ne (fun x : ℝ => x^2) (by simpa using h.ne'))

theorem alpha_exact (hm : 1 < m) :
    alpha m * (sweep m 0).V m 0 + beta m * (sweep m 1).V m 0 = Real.sqrt (2/3) := by
  have h : (sweep m 0).V m 0 ≠ 0 := by
    intro e
    have h0 := pure_output (show 0 < m by omega)
    rw [e] at h0
    norm_num at h0
  rw [alpha, div_mul_cancel₀ _ h, sub_add_cancel]

theorem alpha_bound (hm : 1 < m) : alpha m ^ 2 ≤ 2/3 := by
  have h0 : 0 < m := by omega
  have hg := pure_output h0
  have hl : 0 ≤ beta m * (sweep m 1).V m 0 :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (V_nonneg m 1 1)) (V_nonneg m 1 0)
  have hd : (sweep m 1).V m 0 ^ 2 ≤ (sweep m 1).V m 1 ^ 2 := by
    rw [second_left hm, second_right hm]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hu : (beta m * (sweep m 1).V m 0) ^ 2 ≤ 1/3 := by
    calc
      _ = beta m ^ 2 * (sweep m 1).V m 0 ^ 2 := mul_pow _ _ _
      _ ≤ beta m ^ 2 * (sweep m 1).V m 1 ^ 2 := mul_le_mul_of_nonneg_left hd (sq_nonneg _)
      _ = 1/3 := by rw [← mul_pow, beta_exact hm, Real.sq_sqrt (by norm_num)]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/3)
  have hw : 0 ≤ Real.sqrt (2/3) - beta m * (sweep m 1).V m 0 := by
    nlinarith [Real.sqrt_nonneg (2/3)]
  have he : alpha m * (sweep m 0).V m 0 =
      Real.sqrt (2/3) - beta m * (sweep m 1).V m 0 := eq_sub_of_add_eq (alpha_exact hm)
  rw [← mul_one (alpha m ^ 2), ← hg, ← mul_pow, he]
  exact le_trans (pow_le_pow_left₀ hw (sub_le_self _ hl) 2) hs.le

theorem bridge_first (hm : 1 < m) : (bridge m).output 0 = 2/3 := by
  change (alpha m * (sweep m 0).V m 0 + beta m * (sweep m 1).V m 0) ^ 2 = _
  rw [alpha_exact hm, Real.sq_sqrt (by norm_num)]

theorem bridge_second (hm : 1 < m) : (bridge m).output 1 = 1/3 := by
  change (alpha m * (sweep m 0).V m 1 + beta m * (sweep m 1).V m 1) ^ 2 = _
  have hx : (sweep m 0).V m 1 = 0 := by simp [sweep, V]
  rw [hx, mul_zero, zero_add, beta_exact hm, Real.sq_sqrt (by norm_num)]

theorem bridge_input (hm : 1000 ≤ m) : (bridge m).input 0 ≤ 17/50 := by
  change (alpha m * (sweep m 0).H 0 0 + beta m * (sweep m 1).H 0 0) ^ 2 ≤ _
  have hx : (sweep m 1).H 0 0 = 0 := by simp [sweep, H]
  rw [hx, mul_zero, add_zero, mul_pow]
  have h := mul_le_mul (alpha_bound (show 1 < m by omega)) (pure_bound hm)
    (sq_nonneg _) (by norm_num)
  exact h.trans (by norm_num)

theorem bridge_ready (hm : 1000 ≤ m) : (bridge m).Ready 2 := by
  have h : 1 < m := by omega
  refine ⟨by omega, by omega, by intros; omega, ?_, ⟨fun _ _ => sq_nonneg _, ?_⟩, ?_⟩
  · intro t ht _
    have hx : t ≠ 0 := by omega
    have hy : ¬ t ≤ 1 := by omega
    simp [Sweep.output, bridge, Sweep.mix, sweep, V, hx, hy]
  · rw [show 2 = 1 + 1 by rfl, cut_succ, cut_succ, cut_zero,
      bridge_first h, bridge_second h]
    norm_num
  · have hm' : (1000:ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0:ℝ) < m := by linarith
    intro t ht
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · rw [bridge_first h, div_le_iff₀ hm0]
      linarith
    · rw [bridge_second h, div_le_iff₀ hm0]
      linarith

end Atom
end Transpose.Freeze
