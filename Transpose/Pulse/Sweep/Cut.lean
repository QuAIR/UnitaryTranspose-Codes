module

public import Transpose.Pulse.Sweep.Boundary

@[expose] public section

/-! Exact squared amplitudes for every prefix. No restriction on the signs
or on the normalization of the entrance amplitudes is necessary. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Sweep
open Pulse
variable {d z : ℕ}

theorem cut_scalar {t s D : ℝ} (ht : 0 < t) (hs : 0 < s) (hD : 0 < D) (m w : ℝ) :
    (m-t*w)^2 * ((s-t)/(D*t*s)) + (m+(s-t)*w)^2 / (D*s) =
      m^2 / (D*t) + w^2 * ((s-t)/D) := by
  field_simp
  ring

theorem rem_eq (d : ℕ) (u : ℕ → ℝ) (z : ℕ) :
    moment d u z ^ 2 / odds d z = accum d u z ^ 2 / (((d:ℝ)+1) * odds d z) := by
  rw [accum, mul_pow, Real.sq_sqrt (by positivity)]
  have hn : (d:ℝ)+1 ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hn]

theorem normalization (hz : 0 < z) (hd : z+1 ≤ d) :
    (odds d (z+1)-odds d z) / (((d:ℝ)+1) * odds d z * odds d (z+1)) =
       1/((z:ℝ)*((z:ℝ)+1)) := by
  rw [odds_step hd]
  change ((d:ℝ)+1) / (len (z+1) d * (len (z+1) d + 1)) /
    (((d:ℝ)+1) * ((z:ℝ) / len z d) * ((↑(z+1):ℝ) / len (z+1) d)) = _
  have he : len z d = len (z+1) d + 1 := by unfold len; push_cast; ring
  have hp := len_pos hd
  rw [he, Nat.cast_add, Nat.cast_one]
  field_simp

theorem mass_step (u : ℕ → ℝ) (hz : 0 < z) (hd : z+1 ≤ d) :
    out d u z ^ 2 + moment d u (z+1) ^ 2 / odds d (z+1) =
      moment d u z ^ 2 / odds d z + u (z+1) ^ 2 := by
  have hp := len_pos hd
  have he : weight d u (z+1)^2 * ((odds d (z+1)-odds d z)/((d:ℝ)+1)) =
      u (z+1)^2 := by
    rw [weight, mul_pow, Real.sq_sqrt (by positivity), odds_step hd]
    field_simp
  have hf : accum d u (z+1) =
      accum d u z + (odds d (z+1)-odds d z)*weight d u (z+1) := by
    rw [accum_step u hd, mul_div_right_comm, odds_step hd]
  have hh := cut_scalar (odds_pos hz (by omega : z ≤ d))
    (odds_pos (by omega : 0 < z+1) hd) (show 0 < (d:ℝ)+1 by positivity)
    (accum d u z) (weight d u (z+1))
  rw [he, ← hf, normalization hz hd, mul_one_div, ← out_sq u (by omega : z ≤ d),
      ← rem_eq, ← rem_eq] at hh
  exact hh

/-- The exit-cut identity of Lemma 6, including both endpoints. -/
theorem cut (u : ℕ → ℝ) (hz : 1 ≤ z) (hd : z ≤ d) :
    mass (out d u) (z-1) = exitMass d u z := by
  induction z, hz using Nat.le_induction with
  | base =>
    have hp := odds_pos (show 0 < 1 by decide) hd
    simp [exitMass, mass, moment, mul_pow, Real.sq_sqrt hp.le,
      mul_div_cancel_right₀ _ hp.ne']
  | succ z hz ih =>
    have h := mass_step u hz hd
    specialize ih (by omega)
    rw [Nat.add_sub_cancel, exitMass, mass_succ]
    rw [exitMass] at ih
    have ha : mass (out d u) z = mass (out d u) (z-1) + (out d u z)^2 := by
      simpa only [Nat.sub_add_cancel hz] using mass_succ (out d u) (z-1)
    linarith

theorem last_sq (u : ℕ → ℝ) :
    out d u d ^ 2 = moment d u d ^ 2 / odds d d := by
  rw [out_sq u le_rfl, weight_last, mul_zero, sub_zero, rem_eq]
  simp only [odds, add_sub_cancel_left, div_one]
  ring

/-- The full array preserves mass, including the last boundary coordinate. -/
theorem norm (u : ℕ → ℝ) (hd : 1 ≤ d) : mass (out d u) d = mass u d := by
  have he : mass (out d u) d = mass (out d u) (d-1) + (out d u d)^2 := by
    simpa only [Nat.sub_add_cancel hd] using mass_succ (out d u) (d-1)
  rw [he, cut u hd le_rfl, exitMass, last_sq]
  ring

theorem join_iff (u w : ℕ → ℝ) :
    Join d u w ↔ ∀ z : ℕ, 1 ≤ z → z ≤ d → mass (out d u) (z-1) ≤ mass w (z-1) := by
  constructor
  · intro hj z hz hd
    rw [cut u hz hd]
    exact hj z hz hd
  · intro hj z hz hd
    rw [← cut u hz hd]
    exact hj z hz hd

end Transpose.Sweep
