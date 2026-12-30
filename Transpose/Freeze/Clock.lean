module

public import Transpose.Freeze.Schedule
public import Transpose.Model.Basic

@[expose] public section

/-! A shared integer clock and uniform linear overhead for the short tail.
Here n is the number of joins among n+1 completed full columns. -/
noncomputable section
open Finset
namespace Transpose.Freeze

def clock (d cells : ℕ) := cells + 1 - d
def time {d m : ℕ} (n : ℕ) (P : History d m) (a t : ℕ) :=
  clock d ((n+1)*d + P.boxes + a + t)

theorem time_eq {d m : ℕ} (n : ℕ) (P : History d m) (a t : ℕ) :
    time n P a t = n*d + 1 + P.boxes + a + t := by
  unfold time clock
  rw [Nat.succ_mul]
  omega

theorem tick {d m : ℕ} (n : ℕ) (P : History d m) (a t : ℕ) :
    time n P (a+1) t = time n P a t + 1 ∧ time n P a (t+1) = time n P a t + 1 := by
  simp only [time_eq]
  omega

theorem boundary_time {d m k : ℕ} (n : ℕ) (P : History d m) (hd : m < d)
    (hk : 3*k ≤ 2*m) (t : ℕ) :
    time n P m t = time n (P.push hd hk) t 0 := by
  rw [time_eq, time_eq, History.push_boxes]
  omega

theorem entry_time (d m n a : ℕ) : time n (History.empty d m) a 0 = n*d+1+a := by
  simp [time_eq, History.boxes, History.empty]

theorem total_time {d m q : ℕ} {p : Profile} {T : History d 0}
    (s : Schedule d m (History.empty d m) p q T) (n : ℕ) :
    time n T 0 0 = n*d + 1 + q := by
  rw [time_eq, s.boxes]
  simp [History.boxes, History.empty]

def Fits (d j : ℕ) : Prop := 2*width j ≤ d ∧ d < 2*width (j+1)

/-- The largest admissible dyadic cutoff always exists in this range. -/
theorem fits_exists {d : ℕ} (hd : 8000 ≤ d) : ∃ j, Fits d j := by
  have aux (k : ℕ) (hk : d < 2*width (k+1)) : ∃ j, Fits d j := by
    induction k with
    | zero => exact ⟨0, hd, hk⟩
    | succ k ih =>
      by_cases h : 2*width (k+1) ≤ d
      · exact ⟨k+1, h, hk⟩
      · exact ih (by omega)
  apply aux d
  have h : d < 2^d := Nat.lt_two_pow_self
  rw [width, pow_succ]
  omega

theorem Fits.cutoff {d j : ℕ} (h : Fits d j) :
    4000 * 2^j ≤ d ∧ d < 12000 * 2^j := by
  have h0 : 0 < (2:ℕ)^j := by positivity
  unfold Fits width at h
  rw [pow_succ] at h
  omega

theorem Fits.knot {d j : ℕ} (h : Fits d j) :
    1 ≤ d - 2^j ∧ d ≤ 2*(d-2^j) ∧ 12000*(d-2^j) ≤ 11999*d := by
  have h0 : 0 < (2:ℕ)^j := by positivity
  have := h.cutoff
  omega

theorem Fits.tail {d j : ℕ} (h : Fits d j) :
    ∃ T : History d 0,
      Schedule d (width j) (History.empty d (width j))
        (pad (Atom.sweep d (2^j)).output (2^j+1)) (shortCost j) T ∧
      T.boxes = shortCost j ∧ (∀ i < T.n, 1000 ≤ T.h i) ∧ T.boxes ≤ 2*d :=
  schedule h.1 (Atom.output_law (by have := h.knot; omega))

/-- There is no added logarithmic cost from the shortened sweeps. -/
theorem Fits.query_bound {d j n : ℕ} (h : Fits d j) {c r : ℝ}
    (hn : (n:ℝ) ≤ 1/4 * Real.log d + c*r) (hr : 1 ≤ r) :
    ((n*d + 1 + shortCost j : ℕ):ℝ) ≤ 1/4 * scale d + (c+3) * d * r := by
  have hd : (1:ℝ) ≤ d := by
    have := h.knot
    exact_mod_cast (show 1 ≤ d by omega)
  have hq : (shortCost j:ℝ) ≤ 2*d := by exact_mod_cast short_linear h.1
  have h0 := Nat.cast_nonneg (α := ℝ) d
  push_cast
  unfold scale
  linarith [mul_le_mul_of_nonneg_right hn h0, mul_le_mul_of_nonneg_right hr h0]

end Transpose.Freeze
