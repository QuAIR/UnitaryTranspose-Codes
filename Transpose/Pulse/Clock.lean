module

public import Transpose.Pulse.Routing

@[expose] public section

/-! The array clock is the size of the current parent minus d-1. An integer
clock keeps any inactive cells before the initial time distinct from time
zero. The first and last atoms show that no query is made outside the
claimed interval. -/
noncomputable section
set_option autoImplicit false
open Finset
namespace Transpose.Pulse
open Sweep

/-- The closed array formulas evaluated on the specified input. -/
def horiz (d : ℕ) (u : ℕ → ℝ) := h (slopes d u)
def vert (d : ℕ) (u : ℕ → ℝ) := v (slopes d u)

theorem empty_cell {d x y : ℕ} {u : ℕ → ℝ}
    (hs : ∀ i, x ≤ i → i ≤ y → slopes d u i = 0) :
    horiz d u x y = 0 ∧ vert d u x y = 0 := by
  have hr : row (slopes d u) x y = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [hs i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2, mul_zero]
  have hc : col (slopes d u) x y = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [hs i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2, mul_zero]
  simp [horiz, vert, h, v, hr, hc]

theorem below_diagonal {x y : ℕ} (d : ℕ) (u : ℕ → ℝ) (hxy : y < x) :
    horiz d u x y = 0 ∧ vert d u x y = 0 :=
  empty_cell (by intros; omega)

theorem atom_weight {d b i : ℕ} (hi : 1 ≤ i) (hib : i ≤ b) (hb : b ≤ d) :
    weight d (atom d b) i = Real.sqrt ((d:ℝ)+1) / Real.sqrt (odds d b) := by
  have h₁ := hib.trans hb
  have h₂ : odds d i - odds d (i-1) = ((d:ℝ)+1) / (len i d * (len i d + 1)) := by
    simpa only [Nat.sub_add_cancel hi] using
      odds_step (d := d) (show i-1+1 ≤ d by omega)
  have hp := len_pos h₁
  have hq : Real.sqrt (len i d*(len i d+1)) ≠ 0 := by positivity
  rw [weight, atom_first d hib, h₂, Real.sqrt_div (by positivity), mul_assoc,
    div_mul_cancel₀ _ hq]
  ring

theorem atom_slopes {d b i : ℕ} (hi : 1 ≤ i) (hb : b ≤ d) (hne : i ≠ b) :
    slopes d (atom d b) i = 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [slopes, atom_weight hi h.le hb, atom_weight (by omega) (by omega) hb, sub_self, zero_div]
  · rw [slopes, weight, weight, atom, atom, ite_eq_right h.not_ge,
      ite_eq_right (by omega : ¬i+1 ≤ b)]
    ring

theorem atom_outside {d b x y : ℕ} (hx : 1 ≤ x) (hb : b ≤ d) (h : b < x ∨ y < b) :
    horiz d (atom d b) x y = 0 ∧ vert d (atom d b) x y = 0 :=
  empty_cell (fun _ _ _ => atom_slopes (by omega) hb (by omega))

/-- The array index i starts at zero. -/
def tick (d i x y : ℕ) : ℤ := (i:ℤ)*d + d + 1 - x - y

/-- A parent has i full columns and two partial columns. -/
def size (d i x y : ℕ) := i*d + (d-x) + (d-y)

theorem tick_size {d x y : ℕ} (i : ℕ) (hx : x ≤ d) (hy : y ≤ d) :
    tick d i x y + d - 1 = size d i x y := by
  unfold tick size
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hx, Nat.cast_sub hy]
  ring

theorem tick_horizontal {y : ℕ} (d i x : ℕ) (hy : 1 ≤ y) :
    tick d i x (y-1) = tick d i x y + 1 := by
  unfold tick
  rw [Nat.cast_sub hy, Nat.cast_one]
  ring

theorem tick_vertical {x : ℕ} (d i y : ℕ) (hx : 1 ≤ x) :
    tick d i (x-1) y = tick d i x y + 1 := by
  unfold tick
  rw [Nat.cast_sub hx, Nat.cast_one]
  ring

theorem tick_join (d i z : ℕ) : tick d i 0 z = tick d (i+1) z d := by
  unfold tick
  push_cast
  ring

theorem tick_first (d : ℕ) : tick d 0 1 d = 0 := by simp [tick]
theorem tick_last (d N : ℕ) : tick d N 0 d = ((N*d+1:ℕ):ℤ) := by
  unfold tick; push_cast; ring

theorem tick_in (d i z : ℕ) : tick d i z d = ((i*d:ℕ):ℤ) + 1 - z := by
  unfold tick; push_cast; ring

theorem tick_out (d i z : ℕ) : tick d i 0 z = (((i+1)*d:ℕ):ℤ) + 1 - z := by
  unfold tick; push_cast; ring

theorem tick_join_range {d N i z : ℕ} (hi : i < N) (hz : 1 ≤ z) (hd : z ≤ d) :
    1 ≤ tick d i 0 z ∧ tick d i 0 z ≤ ((N*d:ℕ):ℤ) := by
  have h₁ := Nat.mul_le_mul_right d (show i+1 ≤ N from hi)
  have h₂ := Nat.mul_le_mul_right d (show 1 ≤ i+1 by omega)
  rw [Nat.one_mul] at h₂
  rw [tick_out]
  omega

/-- A nonzero cell consumes a query after the initial time and before
the last possible exit. For b=d the upper endpoint is exactly N*d+1. -/
theorem tick_range {d N i b x y : ℕ} {f : ℕ → ℕ → ℝ}
    (h₀ : f 0 = atom d 1) (hN : f N = atom d b) (hb : b ≤ d)
    (hi : i ≤ N) (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ d)
    (hne : horiz d (f i) x y ≠ 0 ∨ vert d (f i) x y ≠ 0) :
    0 ≤ tick d i x y ∧ tick d i x y < ((N*d+1+(d-b):ℕ):ℤ) := by
  have ht : tick d i x y = ((i*d:ℕ):ℤ)+d+1-x-y := by simp [tick]
  rw [ht]
  constructor
  · by_cases h : i = 0
    · subst i
      rw [h₀] at hne
      by_cases hh : 1 < x
      · obtain ⟨ht₁,ht₂⟩ := atom_outside (y := y) hx (hx.trans (hxy.trans hy)) (Or.inl hh)
        exact (hne.elim (· ht₁) (· ht₂)).elim
      · rw [Nat.zero_mul]; omega
    · have h₁ := Nat.mul_le_mul_right d (show 1 ≤ i by omega)
      rw [Nat.one_mul] at h₁
      omega
  · rcases hi.eq_or_lt with h | h
    · subst i
      rw [hN] at hne
      by_cases hh : y < b
      · obtain ⟨ht₁,ht₂⟩ := atom_outside hx hb (Or.inr hh)
        exact (hne.elim (· ht₁) (· ht₂)).elim
      · omega
    · have h₁ := Nat.mul_le_mul_right d (show i+1 ≤ N from h)
      rw [Nat.succ_mul] at h₁
      omega

end Transpose.Pulse
