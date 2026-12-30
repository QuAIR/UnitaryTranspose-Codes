module

public import Transpose.Pulse.Grid

@[expose] public section

/-! Prefixes of an array input. For the output, we use the scalar expression
in the cut identity. The monotonicity proof uses only a single square. -/
noncomputable section
set_option autoImplicit false
open Finset
namespace Transpose.Pulse

def mass (v : ℕ → ℝ) (k : ℕ) : ℝ := ∑ x ∈ Icc 1 k, (v x)^2
def moment (d : ℕ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ x ∈ Icc 1 k, v x * Real.sqrt (odds d x - odds d (x-1))
def exitMass (d : ℕ) (v : ℕ → ℝ) (z : ℕ) : ℝ := mass v z - (moment d v z)^2 / odds d z

def Join (d : ℕ) (u v : ℕ → ℝ) : Prop :=
  ∀ z : ℕ, 1 ≤ z → z ≤ d → exitMass d u z ≤ mass v (z-1)

@[simp] theorem mass_zero (v : ℕ → ℝ) : mass v 0 = 0 := by simp [mass]
@[simp] theorem moment_zero (d : ℕ) (v : ℕ → ℝ) : moment d v 0 = 0 := by simp [moment]

private theorem Icc_next (k : ℕ) : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
  ext i
  rw [mem_Icc, mem_insert, mem_Icc]
  omega

theorem mass_succ (v : ℕ → ℝ) (k : ℕ) : mass v (k+1) = mass v k + (v (k+1))^2 := by
  rw [mass, Icc_next, sum_insert (by simp), add_comm]
  rfl

theorem moment_succ (d : ℕ) (v : ℕ → ℝ) (k : ℕ) :
    moment d v (k+1) = moment d v k + v (k+1)*Real.sqrt (odds d (k+1)-odds d k) := by
  rw [moment, Icc_next, sum_insert (by simp), add_comm]
  rfl

theorem mass_nonneg (v : ℕ → ℝ) (k : ℕ) : 0 ≤ mass v k :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem mass_mono (v : ℕ → ℝ) : Monotone (mass v) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [mass_succ]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem mass_congr {v w : ℕ → ℝ} {k : ℕ} (h : ∀ i, 1 ≤ i → i ≤ k → v i = w i) :
    mass v k = mass w k := by
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2]

theorem moment_congr (d : ℕ) {v w : ℕ → ℝ} {k : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ k → v i = w i) : moment d v k = moment d w k := by
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2]

theorem mass_scale (v : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    mass (fun x => c*v x) k = c^2 * mass v k := by
  unfold mass
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem moment_scale (d : ℕ) (v : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    moment d (fun x => c*v x) k = c * moment d v k := by
  unfold moment
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem exitMass_scale (d : ℕ) (v : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    exitMass d (fun x => c*v x) k = c^2 * exitMass d v k := by
  rw [exitMass, mass_scale, moment_scale, exitMass]
  ring

theorem exitMass_le {d z : ℕ} (v : ℕ → ℝ) (hz : 1 ≤ z) (hd : z ≤ d) :
    exitMass d v z ≤ mass v d :=
  (sub_le_self _ (div_nonneg (sq_nonneg _) (odds_pos hz hd).le)).trans (mass_mono _ hd)

private theorem exit_step_aux {a b : ℝ} (ha : 0 < a) (hb : a < b) (m v : ℝ) :
    (m+v*Real.sqrt (b-a))^2/b ≤ v^2 + m^2/a := by
  have hp := ha.trans hb
  have hs := Real.sq_sqrt (sub_nonneg.mpr hb.le)
  field_simp
  linear_combination (m^2+v^2*a) * hs + sq_nonneg (m*Real.sqrt (b-a)-v*a)

theorem exitMass_step {d z : ℕ} (v : ℕ → ℝ) (hz : 1 ≤ z) (hd : z+1 ≤ d) :
    exitMass d v z ≤ exitMass d v (z+1) := by
  rw [exitMass, exitMass, mass_succ, moment_succ]
  linarith only [exit_step_aux (odds_pos hz (by omega : z ≤ d))
    (odds_lt (Nat.lt_add_one z) hd) (moment d v z) (v (z+1))]

theorem exitMass_mono {d i j : ℕ} (v : ℕ → ℝ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ d) :
    exitMass d v i ≤ exitMass d v j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact (ih (by omega)).trans (exitMass_step _ (by omega) hj)

/-- On a block proportional to square roots of the increments, two sums
telescope simultaneously. -/
theorem block {d a b : ℕ} {v : ℕ → ℝ} {c : ℝ} (hab : a ≤ b) (hbd : b ≤ d)
    (hv : ∀ i, a < i → i ≤ b → v i = c * Real.sqrt (odds d i - odds d (i-1))) :
    mass v b = mass v a + c^2*(odds d b - odds d a) ∧
    moment d v b = moment d v a + c*(odds d b - odds d a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega) (fun i hi h => hv i hi (by omega))
    have hs := Real.sq_sqrt (sub_nonneg.mpr (odds_le (Nat.le_succ b) hbd))
    rw [mass_succ, moment_succ, h₁, h₂, hv (b+1) (by omega) le_rfl, Nat.add_sub_cancel]
    constructor
    · rw [mul_pow, hs]; ring
    · rw [mul_assoc c, ← sq, hs]; ring

theorem first_block {d b : ℕ} {v : ℕ → ℝ} {c : ℝ} (hbd : b ≤ d)
    (hv : ∀ i, 1 ≤ i → i ≤ b → v i = c * Real.sqrt (odds d i - odds d (i-1))) :
    mass v b = c^2 * odds d b ∧ moment d v b = c * odds d b := by
  simpa using block (Nat.zero_le b) hbd hv

theorem empty_exit {d b : ℕ} {v : ℕ → ℝ} {c : ℝ} (hb : 1 ≤ b) (hbd : b ≤ d)
    (hv : ∀ i, 1 ≤ i → i ≤ b → v i = c * Real.sqrt (odds d i - odds d (i-1))) :
    exitMass d v b = 0 := by
  have hp := odds_pos hb hbd
  obtain ⟨h₁,h₂⟩ := first_block hbd hv
  rw [exitMass, h₁, h₂]
  field_simp
  ring

theorem mass_stable {a b : ℕ} {v : ℕ → ℝ} (hab : a ≤ b)
    (hv : ∀ i, a < i → i ≤ b → v i = 0) : mass v b = mass v a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    rw [mass_succ, ih (fun i hi h => hv i hi (by omega)), hv (b+1) (by omega) le_rfl]
    ring

end Transpose.Pulse
