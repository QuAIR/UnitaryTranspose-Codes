module

public import Transpose.Freeze.Exit

@[expose] public section

/-! Reverse design on a finite triangle. Each cell has an ideal signed
component and two independent flags for any additional nonnegative masses.
Computations use exact finite sums throughout. -/
noncomputable section
open Finset
namespace Transpose.Freeze

abbrev Grid := ℕ → Profile

def gap (i t : ℕ) : ℝ := (i : ℝ) - t + 1

@[simp] theorem gap_same (i : ℕ) : gap i i = 1 := by simp [gap]

theorem gap_ge {i t : ℕ} (ht : t ≤ i) : 1 ≤ gap i t := by
  have hx : (t : ℝ) ≤ i := by exact_mod_cast ht
  unfold gap
  linarith

/-- A signed, uncompensated array with horizontal input H and vertical
input V. V m is the last vertical output. -/
structure Sweep (m : ℕ) where
  H : Grid
  V : Grid
  boundary : ∀ i < m, H i (i+1) = 0
  rotJ : ∀ i < m, ∀ t ≤ i,
    H i t = backJ (gap i t) (H i (t+1)) (V (i+1) t)
  rotK : ∀ i < m, ∀ t ≤ i,
    V i t = backK (gap i t) (H i (t+1)) (V (i+1) t)

/-- The only conditions used of the old spectators' available share.
No condition is imposed at an illegal destination t=i+1. -/
structure Reserve (m : ℕ) (δ : ℝ) (A : Grid) : Prop where
  nonneg : 0 ≤ δ
  pos : ∀ i ≤ m, ∀ t ≤ i, 0 < A i t
  down : ∀ i < m, ∀ t ≤ i, 0 ≤ A i t - A (i+1) t ∧ A i t - A (i+1) t ≤ δ
  across : ∀ i ≤ m, ∀ t < i, 0 ≤ A i t - A i (t+1) ∧ A i t - A i (t+1) ≤ δ

theorem Reserve.osc {m : ℕ} {δ : ℝ} {A : Grid} (r : Reserve m δ A)
    {i t : ℕ} (hi : i ≤ m) (ht : t ≤ i) :
    0 ≤ A 0 0 - A i t ∧ A 0 0 - A i t ≤ (i + (t : ℝ)) * δ := by
  have h0 : 0 ≤ A 0 0 - A i 0 ∧ A 0 0 - A i 0 ≤ i * δ := by
    clear ht
    induction i with
    | zero => simp
    | succ j ih =>
      have h := r.down j hi 0 (Nat.zero_le _)
      have z := ih (by omega)
      push_cast
      constructor <;> linarith [z.1, z.2, h.1, h.2]
  induction t with
  | zero => simpa using h0
  | succ j ih =>
    have h := r.across i hi j ht
    have z := ih (by omega)
    push_cast
    constructor <;> linarith [z.1, z.2, h.1, h.2]

def extraJ (Δ A Aj C _y z u v : ℝ) : ℝ :=
  c Δ ^ 2 * u + s Δ ^ 2 * v + tax A Aj * (C * z ^ 2 + v)
def extraK (Δ A Ak C y _z u v : ℝ) : ℝ :=
  s Δ ^ 2 * u + c Δ ^ 2 * v + tax A Ak * (C * y ^ 2 + u)

/-- The two extra axes can be routed independently of the ideal signal.
This is an identity for three parallel signed back-rotations. -/
theorem flagged {C u v : ℝ} (hc : 0 ≤ C) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (Δ A Aj Ak y z : ℝ) :
    C * backJ Δ y z ^ 2 + extraJ Δ A Aj C y z u v =
      needJ Δ A Aj (Real.sqrt C * y) (Real.sqrt C * z) +
      needJ Δ A Aj (Real.sqrt u) 0 + needJ Δ A Aj 0 (Real.sqrt v) ∧
    C * backK Δ y z ^ 2 + extraK Δ A Ak C y z u v =
      needK Δ A Ak (Real.sqrt C * y) (Real.sqrt C * z) +
      needK Δ A Ak (Real.sqrt u) 0 + needK Δ A Ak 0 (Real.sqrt v) := by
  unfold needJ needK backJ backK extraJ extraK
  constructor
  · linear_combination
        -((c Δ * y + s Δ * z) ^ 2 + tax A Aj * z ^ 2) * Real.sq_sqrt hc -
        c Δ ^ 2 * Real.sq_sqrt hu - (s Δ ^ 2 + tax A Aj) * Real.sq_sqrt hv
  · linear_combination
        -((c Δ * z - s Δ * y) ^ 2 + tax A Ak * y ^ 2) * Real.sq_sqrt hc -
        (s Δ ^ 2 + tax A Ak) * Real.sq_sqrt hu - c Δ ^ 2 * Real.sq_sqrt hv

theorem flagged_sum {Δ A : ℝ} (h : 1 ≤ Δ) (ha : 0 < A)
    (C Aj Ak y z u v : ℝ) :
    (C * backJ Δ y z ^ 2 + extraJ Δ A Aj C y z u v) / A +
    (C * backK Δ y z ^ 2 + extraK Δ A Ak C y z u v) / A =
    (C * y ^ 2 + u) / Ak + (C * z ^ 2 + v) / Aj := by
  rw [← add_div]
  apply (div_eq_iff ha.ne').mpr
  unfold extraJ extraK tax
  simp only [div_eq_mul_inv]
  linear_combination C * back_sq h y z + (u + v) * cs h

namespace Sweep
variable {m : ℕ} (W : Sweep m)

/-- Coordinates are indexed by the current two active heights, i ≥ t.
Every recursive call increases the sum of these heights by exactly one. -/
def excess (A : Grid) (C : ℝ) (i t : ℕ) : ℝ × ℝ :=
  if _ : i < m ∧ t ≤ i then
    let u := (excess A C i (t+1)).1
    let v := (excess A C (i+1) t).2
    (extraJ (gap i t) (A i t) (A (i+1) t) C (W.H i (t+1)) (W.V (i+1) t) u v,
     extraK (gap i t) (A i t) (A i (t+1)) C (W.H i (t+1)) (W.V (i+1) t) u v)
  else (0,0)
termination_by 2 * m - (i+t)
decreasing_by all_goals omega

@[simp] theorem excess_end (A : Grid) (C : ℝ) (t : ℕ) :
    W.excess A C m t = (0,0) := by rw [excess]; simp

@[simp] theorem excess_diag (A : Grid) (C : ℝ) (i : ℕ) :
    W.excess A C i (i+1) = (0,0) := by rw [excess]; simp

theorem excess_step (A : Grid) (C : ℝ) {i t : ℕ} (hi : i < m) (ht : t ≤ i) :
    W.excess A C i t =
      (extraJ (gap i t) (A i t) (A (i+1) t) C (W.H i (t+1)) (W.V (i+1) t)
          (W.excess A C i (t+1)).1 (W.excess A C (i+1) t).2,
       extraK (gap i t) (A i t) (A i (t+1)) C (W.H i (t+1)) (W.V (i+1) t)
          (W.excess A C i (t+1)).1 (W.excess A C (i+1) t).2) := by
  rw [excess, dite_eq_left ⟨hi, ht⟩]

theorem excess_nonneg {A : Grid} {δ C : ℝ} (ha : Reserve m δ A) (hc : 0 ≤ C)
    (i t : ℕ) : 0 ≤ (W.excess A C i t).1 ∧ 0 ≤ (W.excess A C i t).2 := by
  by_cases h : i < m ∧ t ≤ i
  · obtain ⟨hi, ht⟩ := h
    have hu := (excess_nonneg ha hc i (t+1)).1
    have hv := (excess_nonneg ha hc (i+1) t).2
    rw [W.excess_step A C hi ht]
    constructor
    · have hj := tax_nonneg (sub_nonneg.mp (ha.down i hi t ht).1)
        (ha.pos (i+1) hi t (by omega))
      simp only [extraJ]
      positivity
    · rcases ht.eq_or_lt with rfl|hlt
      · simp [extraK, W.boundary _ hi, c, s]
      · have hk := tax_nonneg (sub_nonneg.mp (ha.across i hi.le t hlt).1)
          (ha.pos i hi.le (t+1) hlt)
        simp only [extraK]
        positivity
  · rw [excess, dite_eq_right h]
    exact ⟨le_rfl, le_rfl⟩
termination_by 2 * m - (i+t)
decreasing_by all_goals omega

end Sweep
/-- Telescoping on the directed triangle. This is a generic cancellation
rule, applicable to the ideal squared amplitudes and to physical masses. -/
theorem grid_budget {m : ℕ} {x y : Grid}
    (h : ∀ i < m, ∀ t ≤ i, x i t + y i t = x i (t+1) + y (i+1) t)
    (hx : ∀ i < m, x i (i+1) = 0) (hy : ∀ i < m, y i i = 0) :
    cut (fun i => x i 0) m = cut (y m) m := by
  have hrow (i : ℕ) (hi : i < m) (j : ℕ) (hj : j ≤ i + 1) :
      x i 0 + cut (y i) j = x i j + cut (y (i+1)) j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [cut_succ, cut_succ]
      linarith [ih (by omega), h i hi j (by omega)]
  have a (j : ℕ) (hj : j ≤ m) : cut (fun i => x i 0) j = cut (y j) j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have b := hrow j hj (j+1) le_rfl
      rw [hx j hj, cut_succ (y j), hy j hj, add_zero, zero_add] at b
      rw [cut_succ, ih (by omega), add_comm]
      exact b
  exact a m le_rfl

namespace Sweep
variable {m : ℕ} (W : Sweep m)

theorem V_diag {i : ℕ} (hi : i < m) : W.V i i = 0 := by
  rw [W.rotK i hi i le_rfl, W.boundary i hi, gap_same, (back_equal _).2]

def input : Profile := fun i => W.H i 0 ^ 2
def output : Profile := fun t => W.V m t ^ 2

theorem ideal_budget : cut W.input m = cut W.output m := by
  apply grid_budget (x := fun i t => W.H i t ^ 2) (y := fun i t => W.V i t ^ 2)
  · intro i hi t ht
    rw [W.rotJ i hi t ht, W.rotK i hi t ht]
    exact back_sq (gap_ge ht) _ _
  · intro i hi
    simp [W.boundary i hi]
  · intro i hi
    simp [W.V_diag hi]

def hMass (A : Grid) (C : ℝ) : Grid :=
  fun i t => (C * W.H i t ^ 2 + (W.excess A C i t).1) / A i t
def vMass (A : Grid) (C : ℝ) : Grid :=
  fun i t => (C * W.V i t ^ 2 + (W.excess A C i t).2) / A i t

theorem local_budget {A : Grid} {δ : ℝ} (ha : Reserve m δ A) (C : ℝ)
    {i t : ℕ} (hi : i < m) (ht : t ≤ i) :
    W.hMass A C i t + W.vMass A C i t =
      W.hMass A C i (t+1) + W.vMass A C (i+1) t := by
  unfold hMass vMass
  rw [W.rotJ i hi t ht, W.rotK i hi t ht, W.excess_step A C hi ht]
  exact flagged_sum (gap_ge ht) (ha.pos i hi.le t ht) C _ _ _ _ _ _

theorem physical_budget {A : Grid} {δ : ℝ} (ha : Reserve m δ A) (C : ℝ) :
    cut (fun i => W.hMass A C i 0) m = cut (fun t => C * (W.output t / A m t)) m := by
  have h : W.vMass A C m = (fun t => C * (W.output t / A m t)) := by
    funext t
    simp [vMass, output, mul_div_assoc]
  rw [← h]
  apply grid_budget (x := W.hMass A C) (y := W.vMass A C)
  · exact fun _ hi _ ht => W.local_budget ha C hi ht
  · intro i hi
    simp [hMass, W.boundary i hi]
  · intro i hi
    unfold vMass
    rw [W.excess_step A C hi le_rfl]
    simp [extraK, W.V_diag hi, W.boundary i hi, c, s]

end Sweep

end Transpose.Freeze
