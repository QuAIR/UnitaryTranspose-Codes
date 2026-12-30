module

public import Transpose.Freeze.Stage

@[expose] public section

/-! Closed-form single-knot sweeps, indexed in increasing heights.
The formulas are verified cell by cell before computing their cuts. -/
noncomputable section
open Finset
namespace Transpose.Freeze

namespace Atom

def L (k : ℝ) := Real.sqrt ((k-1)*k)
def R (k : ℝ) := Real.sqrt (k*(k+1))
def J (m u : ℕ) := Real.sqrt (((m : ℝ)+1) / ((m-u : ℝ)*(u+1)))

theorem L_pos {k : ℝ} (h : 1 < k) : 0 < L k :=
  Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr h) (by linarith))

theorem R_pos {k : ℝ} (h : 0 < k) : 0 < R k :=
  Real.sqrt_pos.mpr (by positivity)

theorem L_sq {k : ℝ} (h : 1 < k) : L k ^ 2 = (k-1)*k :=
  Real.sq_sqrt (mul_nonneg (sub_pos.mpr h).le (by linarith))

theorem R_sq {k : ℝ} (h : 0 < k) : R k ^ 2 = k*(k+1) :=
  Real.sq_sqrt (by positivity)

theorem J_sq {m u : ℕ} (h : u < m) :
    J m u ^ 2 = ((m : ℝ)+1) / ((m-u : ℝ)*(u+1)) := by
  have hn : 0 < (m-u : ℝ) := sub_pos.mpr (by exact_mod_cast h)
  exact Real.sq_sqrt (by positivity)

theorem ck {k : ℝ} (h : 1 < k) : (c k * k) ^ 2 = k ^ 2 - 1 := by
  have hk : 0 < k := by linarith
  have h1 := cs h.le
  unfold s at h1
  rw [mul_pow, show c k ^ 2 = 1 - (1 / k) ^ 2 by linarith]
  field_simp

theorem cR {k : ℝ} (h : 1 < k) : c k * k * R k = (k+1) * L k := by
  have hk : 0 < k := by linarith
  have hc : 0 ≤ c k := Real.sqrt_nonneg _
  have hl := L_pos h
  have hr := R_pos hk
  have he : (c k * k * R k) ^ 2 = ((k+1) * L k) ^ 2 := by
    rw [mul_pow, ck h, R_sq hk, mul_pow, L_sq h]
    ring
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp he

theorem cL {k : ℝ} (h : 1 < k) : c k * k * L k = (k-1) * R k := by
  have hk : 0 < k := by linarith
  have hm : 0 < k-1 := by linarith
  have hc : 0 ≤ c k := Real.sqrt_nonneg _
  have hl := L_pos h
  have hr := R_pos hk
  have he : (c k * k * L k) ^ 2 = ((k-1) * R k) ^ 2 := by
    rw [mul_pow, ck h, L_sq h, mul_pow, R_sq hk]
    ring
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp he

theorem local_atom {k a b : ℝ} (h : 1 < k) (e : k = a+b+1) (w : ℝ) :
    w*(a+1)/R k = backJ k (w*a/L k) (w*(b+1)/R k) ∧
    w*b/L k = backK k (w*a/L k) (w*(b+1)/R k) := by
  have hk : 0 < k := by linarith
  have hl := L_pos h
  have hr := R_pos hk
  constructor
  · unfold backJ s
    field_simp
    linear_combination -(w*a) * cR h + (w*L k) * e
  · unfold backK s
    field_simp
    linear_combination -(w*(b+1)) * cL h - (w*R k) * e

def H (m u : ℕ) : Grid := fun i t =>
  if u ≤ i ∧ t ≤ u then J m u * ((u:ℝ)-t+1) / R (gap i t) else 0
def V (m u : ℕ) : Grid := fun i t =>
  if u ≤ i ∧ t ≤ u then J m u * ((i:ℝ)-u) / L (gap i t) else 0

theorem boundary (m u i : ℕ) : H m u i (i+1) = 0 := by
  unfold H
  exact ite_eq_right (by omega)

theorem H_next {u i t : ℕ} (hu : u ≤ i) (ht : t ≤ u) (m : ℕ) :
    H m u i (t+1) = J m u * ((u:ℝ)-t) / L (gap i t) := by
  rcases ht.eq_or_lt with rfl|hlt
  · simp [H]
  · have hg : R (gap i (t+1)) = L (gap i t) := by
      unfold R L gap
      push_cast
      congr 1
      ring
    rw [H, ite_eq_left ⟨hu, hlt⟩, hg]
    push_cast
    ring

theorem V_next {u i t : ℕ} (hu : u ≤ i) (ht : t ≤ u) (m : ℕ) :
    V m u (i+1) t = J m u * ((i:ℝ)-u+1) / R (gap i t) := by
  have hg : L (gap (i+1) t) = R (gap i t) := by
    unfold R L gap
    push_cast
    congr 1
    ring
  rw [V, ite_eq_left ⟨by omega, ht⟩, hg]
  push_cast
  ring

theorem rot (m u i t : ℕ) (ht : t ≤ i) :
    H m u i t = backJ (gap i t) (H m u i (t+1)) (V m u (i+1) t) ∧
    V m u i t = backK (gap i t) (H m u i (t+1)) (V m u (i+1) t) := by
  by_cases h : u ≤ i ∧ t ≤ u
  · rw [H_next h.1 h.2, V_next h.1 h.2, H, V, ite_eq_left h, ite_eq_left h]
    rcases ht.eq_or_lt with rfl|hlt
    · obtain rfl : u = t := by omega
      simp [backJ, backK, c, s]
    · have hlt' : (t:ℝ) < i := by exact_mod_cast hlt
      exact local_atom (k := gap i t) (a := (u:ℝ)-t) (b := (i:ℝ)-u)
        (by unfold gap; linarith) (by unfold gap; ring) _
  · have hx : H m u i (t+1) = 0 := ite_eq_right (by omega)
    have hy : V m u (i+1) t = 0 := by
      unfold V
      split
      · obtain rfl : u = i+1 := by omega
        simp
      · rfl
    rw [hx, hy]
    simp [H, V, h, backJ, backK]

def sweep (m u : ℕ) : Sweep m where
  H := H m u
  V := V m u
  boundary i _ := boundary m u i
  rotJ i _ t ht := (rot m u i t ht).1
  rotK i _ t ht := (rot m u i t ht).2

end Atom
namespace Atom
variable {m u : ℕ}

theorem input_zero {i : ℕ} (hi : i < u) (m : ℕ) : (sweep m u).input i = 0 := by
  simp [Sweep.input, sweep, H, not_le.mpr hi]

theorem output_zero {t : ℕ} (ht : u < t) (m : ℕ) : (sweep m u).output t = 0 := by
  simp [Sweep.output, sweep, V, not_le.mpr ht]

theorem input_at (hu : u < m) {i : ℕ} (hi : u ≤ i) :
    (sweep m u).input i =
      ((m:ℝ)+1)*(u+1) / (((m:ℝ)-u)*(i+1)*(i+2)) := by
  change H m u i 0 ^ 2 = _
  rw [H, ite_eq_left ⟨hi, Nat.zero_le _⟩, div_pow, mul_pow, J_sq hu,
    R_sq (by unfold gap; simp; positivity)]
  have hm : (0:ℝ) < m-u := sub_pos.mpr (by exact_mod_cast hu)
  simp only [gap, Nat.cast_zero, sub_zero]
  field_simp
  ring

theorem output_at (hu : u < m) {t : ℕ} (ht : t ≤ u) :
    (sweep m u).output t =
      ((m:ℝ)+1)*(m-u : ℝ) / (((u:ℝ)+1)*(m-t : ℝ)*((m:ℝ)-t+1)) := by
  change V m u m t ^ 2 = _
  have hm : (0:ℝ) < m-u := sub_pos.mpr (by exact_mod_cast hu)
  have hn : (0:ℝ) < m-t := sub_pos.mpr (by exact_mod_cast ht.trans_lt hu)
  rw [V, ite_eq_left ⟨hu.le, ht⟩, div_pow, mul_pow, J_sq hu, L_sq (by unfold gap; linarith)]
  simp only [gap, add_sub_cancel_right]
  field_simp

theorem input_empty {i : ℕ} (hi : i ≤ u) (m : ℕ) : cut (sweep m u).input i = 0 := by
  exact sum_eq_zero fun _ ht => input_zero ((mem_range.mp ht).trans_le hi) m

theorem input_cut (hu : u < m) {i : ℕ} (hi : u ≤ i) :
    cut (sweep m u).input i =
      ((m:ℝ)+1)*(i-u : ℝ) / (((m:ℝ)-u)*(i+1)) := by
  have hm : (0:ℝ) < m-u := sub_pos.mpr (by exact_mod_cast hu)
  induction i, hi using Nat.le_induction with
  | base => simp [input_empty]
  | succ i hi ih =>
    rw [cut_succ, ih, input_at hu hi]
    push_cast
    field_simp
    ring

theorem output_cut (hu : u < m) {i : ℕ} (hi : i ≤ u+1) :
    cut (sweep m u).output i =
      ((m:ℝ)-u)*i / (((u:ℝ)+1)*((m:ℝ)+1-i)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ht : i ≤ u := by omega
    have hn : (0:ℝ) < m-i := sub_pos.mpr (by exact_mod_cast ht.trans_lt hu)
    have hh : 0 < (m:ℝ)+1-i := by linarith
    rw [cut_succ, ih (by omega), output_at hu ht]
    push_cast
    rw [add_sub_add_right_eq_sub, show (m:ℝ)-i+1 = m+1-i by ring]
    field_simp
    ring

theorem output_law (hu : u < m) : Law (u+1) (sweep m u).output := by
  refine ⟨fun _ _ => sq_nonneg _, ?_⟩
  rw [output_cut hu le_rfl]
  push_cast
  have hm : (0:ℝ) < m-u := sub_pos.mpr (by exact_mod_cast hu)
  rw [add_sub_add_right_eq_sub, mul_comm]
  exact div_self (by positivity)

theorem input_law (hu : u < m) : Law m (sweep m u).input := by
  refine ⟨fun _ _ => sq_nonneg _, ?_⟩
  rw [input_cut hu hu.le, mul_comm]
  have hm : (0:ℝ) < m-u := sub_pos.mpr (by exact_mod_cast hu)
  exact div_self (by positivity)

end Atom

namespace Atom
variable {m u : ℕ}

theorem output_lower (hm : 200 * (u+1) ≤ m) {t : ℕ} (ht : t ≤ u) :
    99 / 100 / ((u:ℝ)+1) ≤ (sweep m u).output t := by
  have h0 : u < m := by omega
  have h1 : (200:ℝ) * (u+1) ≤ m := by exact_mod_cast hm
  have h2 : (0:ℝ) < m-t := sub_pos.mpr (by exact_mod_cast ht.trans_lt h0)
  have h3 := Nat.cast_nonneg (α := ℝ) t
  have h4 := Nat.cast_nonneg (α := ℝ) u
  rw [output_at h0 ht]
  field_simp
  have h5 : ((m:ℝ)-t)*(m-t+1) ≤ (m:ℝ)*(m+1) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ (m:ℝ)+1 by positivity)]

theorem output_cut_lower (hm : 200 * (u+1) ≤ m) {i : ℕ} (hi : i ≤ u+1) :
    99 / 100 * ((i:ℝ) / (u+1)) ≤ cut (sweep m u).output i := by
  calc
    _ = cut (fun _ => 99 / 100 / ((u:ℝ)+1)) i := by
      simp only [cut, sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := cut_mono fun t ht => output_lower hm (by omega)

theorem input_cut_upper (hm : 200 * (u+1) ≤ m) {i : ℕ} (hi : u < i) :
    cut (sweep m u).input i ≤ 101 / 100 * (1 - (u:ℝ)/i) := by
  have h0 : (u:ℝ) < m := by exact_mod_cast (show u < m by omega)
  have h1 : (200:ℝ) * (u+1) ≤ m := by exact_mod_cast hm
  have h2 : (u:ℝ) < i := by exact_mod_cast hi
  have h3 := Nat.cast_nonneg (α := ℝ) u
  have h4 := sub_pos.mpr h0
  have hi0 : (0:ℝ) < i := by linarith
  have h5 := sub_pos.mpr h2
  rw [input_cut (by omega) hi.le]
  calc
    _ = (((m:ℝ)+1)/(m-u)) * (((i:ℝ)-u)/(i+1)) := by rw [div_mul_div_comm]
    _ ≤ _ := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · rw [div_le_iff₀ h4]
        linarith
      · rw [div_le_iff₀ (by positivity)]
        field_simp
        linarith

end Atom

end Transpose.Freeze
