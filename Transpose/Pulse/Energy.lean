module

public import Transpose.Pulse.Clock

@[expose] public section

/-! Exact conservation on each query layer. A timestamp selects squared
amplitudes whose cells or vertical carries use this particular query. -/
noncomputable section
set_option autoImplicit false
open Finset
namespace Transpose.Pulse
open Sweep

theorem stamp_eq {t τ : ℤ} {x y a b : ℝ} (h : x^2+y^2 = a^2+b^2) :
    (if t = τ then x^2 else 0) + (if t = τ then y^2 else 0) =
    (if t = τ then a^2 else 0) + (if t = τ then b^2 else 0) := by
  by_cases ht : t = τ <;> simp [ht,h]

def stamp (t τ : ℤ) (a : ℝ) : ℝ := if t = τ then a^2 else 0

@[simp] theorem stamp_zero (t τ : ℤ) : stamp t τ 0 = 0 := by simp [stamp]

theorem stamp_shift (t τ : ℤ) (a : ℝ) : stamp (t-1) τ a = stamp t (τ+1) a := by
  simp [stamp, show t-1 = τ ↔ t = τ+1 by omega]

private theorem orthogonality {r s : ℝ} (h : r^2+s^2 = 1) (x y : ℝ) :
    x^2+y^2 = (r*x-s*y)^2 + (s*x+r*y)^2 := by
  linear_combination -(x^2+y^2)*h

/-- Extend over the full square by zero so both finite sums telescope
without requiring triangular reindexing. -/
theorem cell_energy {x y : ℕ} (d : ℕ) (u : ℕ → ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    horiz d u x y ^ 2 + vert d u x y ^ 2 =
      horiz d u x (y-1) ^ 2 + vert d u (x-1) y ^ 2 := by
  rcases lt_trichotomy x y with h | h | h
  · have hl : 1 < len x y := by
      unfold len
      linarith [show (x:ℝ) < y by exact_mod_cast h]
    have hr : 0 ≤ 1-(1/len x y)^2 := by
      have h₁ : 1/len x y ≤ 1 := (div_le_one (by linarith)).mpr hl.le
      have h₂ : 0 ≤ 1/len x y := div_nonneg zero_le_one (by linarith)
      nlinarith
    have hc : c (len x y)^2 + (1/len x y)^2 = 1 := by
      rw [c, Real.sq_sqrt hr, sub_add_cancel]
    obtain ⟨ha,hb⟩ := rotation (slopes d u) hx h
    unfold horiz vert
    rw [ha,hb]
    exact orthogonality hc _ _
  · subst y
    obtain ⟨h₁,h₂,h₃⟩ := diagonal (slopes d u) hx
    unfold horiz vert
    rw [h₁,h₂,h₃,add_comm]
  · obtain ⟨h₁,h₂⟩ := below_diagonal d u h
    have h₃ := (below_diagonal d u (show y-1 < x by omega)).1
    have h₄ : vert d u (x-1) y = 0 := by
      rcases lt_or_eq_of_le (show y ≤ x-1 by omega) with he | he
      · exact (below_diagonal d u he).2
      · rw [← he]; exact (diagonal _ hy).1
    rw [h₁,h₂,h₃,h₄]

theorem telescope (d : ℕ) (f : ℕ → ℝ) :
    ∑ z ∈ Icc 1 d, (f z - f (z-1)) = f d - f 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hh : Icc 1 (d+1) = insert (d+1) (Icc 1 d) := by
      ext i; simp only [mem_insert,mem_Icc]; omega
    rw [hh, sum_insert (by simp), ih, Nat.add_sub_cancel]
    ring

def inEnergy (d i : ℕ) (u : ℕ → ℝ) (t : ℤ) :=
  ∑ x ∈ Icc 1 d, stamp t (tick d i x d) (u x)

def outEnergy (d i : ℕ) (u : ℕ → ℝ) (t : ℤ) :=
  ∑ y ∈ Icc 1 d, stamp t (tick d i 0 y) (out d u y)

def hEnergy (d i : ℕ) (u : ℕ → ℝ) (t : ℤ) (x y : ℕ) :=
  stamp t (tick d i x y) (horiz d u x y)

def vEnergy (d i : ℕ) (u : ℕ → ℝ) (t : ℤ) (x y : ℕ) :=
  stamp t (tick d i x y) (vert d u x y)

def arrayEnergy (d i : ℕ) (u : ℕ → ℝ) (t : ℤ) :=
  ∑ x ∈ Icc 1 d, ∑ y ∈ Icc 1 d, (hEnergy d i u t x y + vEnergy d i u t x y)

theorem cell_step {x y : ℕ} (d i : ℕ) (u : ℕ → ℝ) (t : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (hEnergy d i u t x y + vEnergy d i u t x y) -
        (hEnergy d i u (t-1) x y + vEnergy d i u (t-1) x y) =
    (hEnergy d i u t x y - hEnergy d i u t x (y-1)) +
        (vEnergy d i u t x y - vEnergy d i u t (x-1) y) := by
  unfold hEnergy vEnergy
  rw [stamp_shift, stamp_shift, tick_horizontal d i x hy, tick_vertical d i y hx]
  have hh := stamp_eq (t := t) (τ := tick d i x y + 1) (cell_energy d u hx hy)
  unfold stamp
  linarith

theorem array_step (d i : ℕ) (u : ℕ → ℝ) (t : ℤ) :
    arrayEnergy d i u t - arrayEnergy d i u (t-1) =
      inEnergy d i u t - outEnergy d i u t := by
  let H := hEnergy d i u t
  let V := vEnergy d i u t
  have he : arrayEnergy d i u t - arrayEnergy d i u (t-1) =
      (∑ x ∈ Icc 1 d, ∑ y ∈ Icc 1 d, (H x y-H x (y-1))) +
      (∑ x ∈ Icc 1 d, ∑ y ∈ Icc 1 d, (V x y-V (x-1) y)) := by
    rw [arrayEnergy, arrayEnergy, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro y hy
    exact cell_step _ _ _ _ (mem_Icc.mp hx).1 (mem_Icc.mp hy).1
  have hh : (∑ x ∈ Icc 1 d, ∑ y ∈ Icc 1 d, (H x y-H x (y-1))) = inEnergy d i u t := by
    apply sum_congr rfl
    intro x hx
    rw [telescope d (H x)]
    unfold H hEnergy
    rw [(below_diagonal d u (show 0 < x from (mem_Icc.mp hx).1)).1,
      stamp_zero, sub_zero, horiz, entrance u (mem_Icc.mp hx).2]
  have hv : (∑ x ∈ Icc 1 d, ∑ y ∈ Icc 1 d, (V x y-V (x-1) y)) = -outEnergy d i u t := by
    rw [sum_comm, outEnergy, ← sum_neg_distrib]
    apply sum_congr rfl
    intro y hy
    have ht := telescope d (fun x => V x y)
    have h₀ : vert d u d y = 0 := by
      rcases (mem_Icc.mp hy).2.eq_or_lt with h | h
      · rw [← h]; exact (diagonal _ (mem_Icc.mp hy).1).1
      · exact (below_diagonal d u h).2
    rw [ht]
    unfold V vEnergy
    rw [h₀,stamp_zero,zero_sub]
    rfl
  rw [he,hh,hv,sub_eq_add_neg]

/-- The carry released at z advances by one call to z-1.
Its z=1 summand vanishes. -/
def carryEnergy (d i : ℕ) (u w : ℕ → ℝ) (t : ℤ) :=
  ∑ z ∈ Icc 1 d, stamp t (tick d i 0 z) (carry d u w (z-1))

theorem carry_step {d : ℕ} {u w : ℕ → ℝ} (hd : 1 ≤ d) (i : ℕ) (t : ℤ)
    (hu : mass u d = 1) (hw : mass w d = 1) (hj : Join d u w) :
    carryEnergy d i u w t - carryEnergy d i u w (t-1) =
      outEnergy d i u t - inEnergy d (i+1) w t := by
  let F := fun z => stamp t (tick d i 0 z) (carry d u w z)
  have h₀ : (∑ z ∈ Icc 1 d, (F z-F (z-1))) = 0 := by
    rw [telescope d F]
    unfold F
    rw [carry_end hd hu hw, carry_zero, stamp_zero, stamp_zero, sub_zero]
  rw [← add_zero (outEnergy _ _ _ _ - _), ← h₀, carryEnergy, carryEnergy, inEnergy, outEnergy,
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hz
  rw [stamp_shift, ← tick_horizontal d i 0 h₁, ← tick_join]
  have he := stamp_eq (t := t) (τ := tick d i 0 z) (carry_balance hu hw hj h₁ h₂)
  unfold F stamp
  linarith

/-- Total squared amplitude presented to a query, summing over all
concurrently active cells of all arrays and their links. -/
def energy (d : ℕ) (f : ℕ → ℕ → ℝ) (t : ℤ) : ℕ → ℝ
  | 0 => arrayEnergy d 0 (f 0) t
  | i+1 => energy d f t i + carryEnergy d i (f i) (f (i+1)) t + arrayEnergy d (i+1) (f (i+1)) t

theorem energy_step {d N : ℕ} {f : ℕ → ℕ → ℝ} (hd : 1 ≤ d)
    (hm : ∀ i, i ≤ N → mass (f i) d = 1) (hj : ∀ i, i < N → Join d (f i) (f (i+1)))
    (t : ℤ) : energy d f t N - energy d f (t-1) N =
      inEnergy d 0 (f 0) t - outEnergy d N (f N) t := by
  induction N with
  | zero => exact array_step d 0 (f 0) t
  | succ i ih =>
    specialize ih (fun j h => hm j (by omega)) (fun j h => hj j (by omega))
    rw [energy,energy]
    linarith only [ih, array_step d (i+1) (f (i+1)) t,
      carry_step hd i t (hm i (by omega)) (hm _ le_rfl) (hj i (by omega))]

end Transpose.Pulse
