module

public import Transpose.Lower.Reset.Band

@[expose] public section

/-! The log-odds coordinate on the finite band. The two ends at
distance L from the singularities yield a span close to 2 log d. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.LowReset
open Cells Real
variable {d q k i : ℕ} {L : ℝ} {h : Columns}

def left (d : ℕ) (L : ℝ) (h : Columns) (i : ℕ) := (d:ℝ)+L+ct h i
def right (k : ℕ) (L : ℝ) (h : Columns) (i : ℕ) := (k:ℝ)+L-ct h i
def pos (d k : ℕ) (L : ℝ) (h : Columns) (i : ℕ) :=
  log (left d L h i / right k L h i)

theorem k_le (hd : 2 ≤ d) (hq : (q:ℝ) ≤ scale d) (he : d*k+1 = d+q) :
    (k:ℝ) ≤ 1+log d := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have he' : (d:ℝ)*k+1 = d+q := by exact_mod_cast he
  apply (mul_le_mul_iff_right₀ hp).mp
  unfold scale at hq
  linarith

theorem left_ge (v : Valid d h) (i : ℕ) (L : ℝ) : L ≤ left d L h i := by
  have hh : (h i:ℝ) ≤ d := by exact_mod_cast v.le i
  unfold left ct
  linarith [Nat.cast_nonneg (α := ℝ) i]

theorem right_ge (hi : i ≤ k) (h : Columns) (L : ℝ) : L ≤ right k L h i := by
  have hi' : (i:ℝ) ≤ k := by exact_mod_cast hi
  unfold right ct
  linarith [Nat.cast_nonneg (α := ℝ) (h i)]

theorem pos_log (hL : 0 < L) (v : Valid d h) (hi : i ≤ k) :
    pos d k L h i = log (left d L h i) - log (right k L h i) :=
  log_div (hL.trans_le (left_ge v i L)).ne' (hL.trans_le (right_ge hi h L)).ne'

theorem pos_seed (hd : 2 ≤ d) (hk : 1 ≤ k) (hL : 0 < L) :
    pos d k L (seed d) 0 ≤ log (L+1) - log d := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hs : ct (seed d) 0 = 1-(d:ℝ) := by
    simp [ct,seed,Nat.cast_sub (show 1 ≤ d by omega)]
  have hl : left d L (seed d) 0 = L+1 := by rw [left,hs]; ring
  have hr : (d:ℝ) ≤ right k L (seed d) 0 := by rw [right,hs]; linarith
  rw [pos,hl,log_div (by positivity) (hd'.trans_le hr).ne']
  exact sub_le_sub_left (log_le_log hd' hr) _

theorem pos_rect (hd : 2 ≤ d) (k : ℕ) (hL : 0 < L) :
    log d - log L ≤ pos d k L (rect d k) k := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hr : right k L (rect d k) k = L := by simp [right,ct,rect]
  have hl : (d:ℝ) ≤ left d L (rect d k) k := by
    simp [left,ct,rect]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [pos,hr,log_div (hd'.trans_le hl).ne' hL.ne']
  linarith only [log_le_log hd' hl]

end Transpose.LowReset
