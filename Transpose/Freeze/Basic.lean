module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Frozen spectators in a two-path block. Coordinates are in mark order. -/
noncomputable section
open Finset
namespace Transpose.Freeze

def c (Δ : ℝ) : ℝ := Real.sqrt (1 - (1 / Δ) ^ 2)
def s (Δ : ℝ) : ℝ := 1 / Δ

def backJ (Δ y z : ℝ) : ℝ := c Δ * y + s Δ * z
def backK (Δ y z : ℝ) : ℝ := c Δ * z - s Δ * y

theorem cs {Δ : ℝ} (h : 1 ≤ Δ) : c Δ ^ 2 + s Δ ^ 2 = 1 := by
  have hd : 0 < Δ := lt_of_lt_of_le zero_lt_one h
  have h1 : 1 / Δ ≤ 1 := (div_le_iff₀ hd).mpr (by simpa)
  have h2 : 0 ≤ 1 / Δ := by positivity
  have h3 : 0 ≤ 1 - (1 / Δ) ^ 2 := by nlinarith
  unfold c s
  rw [Real.sq_sqrt h3]
  ring

/-- Forward rotation after a local inverse design. -/
theorem back_spec {Δ : ℝ} (h : 1 ≤ Δ) (y z : ℝ) :
    c Δ * backJ Δ y z - s Δ * backK Δ y z = y ∧
    s Δ * backJ Δ y z + c Δ * backK Δ y z = z := by
  unfold backJ backK
  constructor
  · linear_combination y * cs h
  · linear_combination z * cs h

theorem back_sq {Δ : ℝ} (h : 1 ≤ Δ) (y z : ℝ) :
    backJ Δ y z ^ 2 + backK Δ y z ^ 2 = y ^ 2 + z ^ 2 := by
  unfold backJ backK
  linear_combination (y ^ 2 + z ^ 2) * cs h

theorem back_equal (z : ℝ) : backJ 1 0 z = z ∧ backK 1 0 z = 0 := by
  simp [backJ, backK, c, s]

/-- All mixed factors other than the single pair gap separate. -/
theorem mixed_ratio {L R A B D Δ : ℝ}
    (hL : L ≠ 0) (hR : R ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : D ≠ 0) (h : 1 < Δ) :
    (D * R * B * Δ) * (D * L * A * Δ) /
        ((D * R * A * (Δ + 1)) * (D * L * B * (Δ - 1))) =
      Δ ^ 2 / (Δ ^ 2 - 1) := by
  have h1 : 0 < Δ - 1 := by linarith
  have h2 : 0 < Δ + 1 := by linarith
  have h3 : 0 < Δ ^ 2 - 1 := by nlinarith
  field_simp
  ring

/-- Old mark probability after adding a spectator in a younger column. -/
def nextP (Δ p : ℝ) : ℝ := p * (Δ ^ 2 / (Δ ^ 2 - 1))

theorem nextP_sub {Δ : ℝ} (h : 1 < Δ) (p : ℝ) :
    nextP Δ p - p = p / (Δ ^ 2 - 1) := by
  have h3 : 0 < Δ ^ 2 - 1 := by nlinarith
  unfold nextP
  field_simp
  ring

theorem le_nextP {Δ p : ℝ} (h : 1 < Δ) (hp : 0 ≤ p) : p ≤ nextP Δ p := by
  rw [← sub_nonneg, nextP_sub h]
  have h3 : 0 < Δ ^ 2 - 1 := by nlinarith
  positivity

theorem nextP_cs {Δ : ℝ} (h : 1 < Δ) (p : ℝ) :
    c Δ ^ 2 * nextP Δ p = p ∧ s Δ ^ 2 * nextP Δ p = nextP Δ p - p := by
  have hs : s Δ ^ 2 * nextP Δ p = nextP Δ p - p := by
    rw [nextP_sub h]
    have hd : 0 < Δ := by linarith
    have h3 : 0 < Δ ^ 2 - 1 := by nlinarith
    unfold s nextP
    field_simp
  exact ⟨by linear_combination nextP Δ p * cs h.le - hs, hs⟩

/-- With these two signed inputs, the route consuming the frozen cell has
zero amplitude. The two squared input amplitudes are specified separately. -/
theorem frozen_route {Δ p w M : ℝ} (h : 1 < Δ) (hw : w ^ 2 = nextP Δ p * M) :
    ∃ a b : ℝ, c Δ * a - s Δ * b = w ∧ s Δ * a + c Δ * b = 0 ∧
      a ^ 2 = p * M ∧ b ^ 2 = (nextP Δ p - p) * M := by
  obtain ⟨hj, hk⟩ := back_spec h.le w 0
  obtain ⟨hc, hs⟩ := nextP_cs h p
  refine ⟨_, _, hj, hk, ?_, ?_⟩
  · simp only [backJ, mul_zero, add_zero, mul_pow, hw, ← mul_assoc, hc]
  · simp only [backK, mul_zero, zero_sub, neg_sq, mul_pow, hw, ← mul_assoc, hs]

/-- A witness for the output amplitude exists for every nonnegative mass. -/
theorem frozen_route_mass {Δ p M : ℝ} (h : 1 < Δ) (hp : 0 ≤ p) (hM : 0 ≤ M) :
    ∃ a b : ℝ, (c Δ * a - s Δ * b) ^ 2 = nextP Δ p * M ∧ s Δ * a + c Δ * b = 0 ∧
      a ^ 2 = p * M ∧ b ^ 2 = (nextP Δ p - p) * M := by
  have w2 := Real.sq_sqrt (mul_nonneg (hp.trans (le_nextP h hp)) hM)
  obtain ⟨a, b, hy, hz, ha, hb⟩ := frozen_route h w2
  exact ⟨a, b, by rw [hy, w2], hz, ha, hb⟩

def active {ι : Type*} (F : Finset ι) (p : ι → ℝ) : ℝ := 1 - ∑ i ∈ F, p i

theorem active_le_one {ι : Type*} {F : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ F, 0 ≤ p i) : active F p ≤ 1 :=
  sub_le_self _ (sum_nonneg hp)

theorem active_mono {ι : Type*} {F : Finset ι} {p q : ι → ℝ}
    (h : ∀ i ∈ F, p i ≤ q i) : active F q ≤ active F p :=
  sub_le_sub_left (sum_le_sum h) _

/-- Aggregate compensation, including the vertical move as the residual. -/
theorem compensation {ι : Type*} (F : Finset ι) (p q : ι → ℝ) (M : ℝ) :
    (∑ i ∈ F, (q i - p i) * M) + active F q * M = active F p * M := by
  unfold active
  rw [← sum_mul, sum_sub_distrib]
  ring

def tax (A B : ℝ) : ℝ := A / B - 1

theorem tax_nonneg {A B : ℝ} (h : B ≤ A) (hb : 0 < B) : 0 ≤ tax A B := by
  unfold tax
  rw [sub_nonneg, le_div_iff₀ hb, one_mul]
  exact h

theorem compensation_raw {ι : Type*} (F : Finset ι) (p q : ι → ℝ)
    (hq : 0 < active F q) (y : ℝ) :
    ∑ i ∈ F, (q i - p i) * (y ^ 2 / active F q) =
      tax (active F p) (active F q) * y ^ 2 := by
  rw [← sum_mul, sum_sub_distrib]
  unfold tax active at *
  field_simp
  ring

def needJ (Δ A Aj y z : ℝ) : ℝ := backJ Δ y z ^ 2 + tax A Aj * z ^ 2
def needK (Δ A Ak y z : ℝ) : ℝ := backK Δ y z ^ 2 + tax A Ak * y ^ 2

/-- Exact conservation of physical mass. A mark J on output goes to
the parent grown in column K and vice versa. -/
theorem need_sum {Δ A Aj Ak : ℝ} (h : 1 ≤ Δ) (ha : 0 < A) (y z : ℝ) :
    (needJ Δ A Aj y z + needK Δ A Ak y z) / A = y ^ 2 / Ak + z ^ 2 / Aj := by
  apply (div_eq_iff ha.ne').mpr
  unfold needJ needK tax
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination back_sq h y z

theorem need_mono {A Aj Ak : ℝ} (hj : Aj ≤ A) (hk : Ak ≤ A)
    (haj : 0 < Aj) (hak : 0 < Ak) (Δ y z : ℝ) :
    backJ Δ y z ^ 2 ≤ needJ Δ A Aj y z ∧ backK Δ y z ^ 2 ≤ needK Δ A Ak y z :=
  ⟨le_add_of_nonneg_right (mul_nonneg (tax_nonneg hj haj) (sq_nonneg _)),
   le_add_of_nonneg_right (mul_nonneg (tax_nonneg hk hak) (sq_nonneg _))⟩

theorem need_equal (A Aj Ak z : ℝ) :
    needJ 1 A Aj 0 z = A / Aj * z ^ 2 ∧ needK 1 A Ak 0 z = 0 := by
  unfold needJ needK tax
  rw [(back_equal z).1, (back_equal z).2]
  constructor <;> ring

theorem need_bound {Δ A Aj Ak ε : ℝ} (h : 1 ≤ Δ) (hj : tax A Aj ≤ ε)
    (hk : tax A Ak ≤ ε) (y z : ℝ) :
    needJ Δ A Aj y z + needK Δ A Ak y z ≤ (1 + ε) * (y ^ 2 + z ^ 2) := by
  unfold needJ needK
  linear_combination back_sq h y z + z ^ 2 * hj + y ^ 2 * hk

/-- A one-call vertical link at any nonnegative scale. The single-path
amplitude is w, all other calls use a and b on the two legs of each block. -/
theorem vertical {ι : Type*} {F : Finset ι} {p q Δ : ι → ℝ} {M : ℝ}
    (hm : 0 ≤ M) (hp : ∀ r ∈ F, 0 ≤ p r) (hΔ : ∀ r ∈ F, 1 < Δ r)
    (hq : ∀ r ∈ F, q r = nextP (Δ r) (p r)) (ha : 0 ≤ active F q) :
    ∃ (w : ℝ) (a b : ι → ℝ),
      w ^ 2 = active F q * M ∧
      (∀ r ∈ F, a r ^ 2 = p r * M ∧ b r ^ 2 = (q r - p r) * M ∧
        (c (Δ r) * a r - s (Δ r) * b r) ^ 2 = q r * M ∧
        s (Δ r) * a r + c (Δ r) * b r = 0) ∧
      (∑ r ∈ F, b r ^ 2) + w ^ 2 = active F p * M := by
  let v (r : ι) := Real.sqrt (q r * M)
  have hv (r : ι) (hr : r ∈ F) : v r ^ 2 = q r * M := by
    have hn : 0 ≤ q r := by
      rw [hq r hr]
      exact (hp r hr).trans (le_nextP (hΔ r hr) (hp r hr))
    exact Real.sq_sqrt (mul_nonneg hn hm)
  let a (r : ι) := backJ (Δ r) (v r) 0
  let b (r : ι) := backK (Δ r) (v r) 0
  have hb (r : ι) (hr : r ∈ F) : b r ^ 2 = (q r - p r) * M := by
    simp only [b, backK, mul_zero, zero_sub, neg_sq, mul_pow, hv r hr, ← mul_assoc,
      hq r hr, (nextP_cs (hΔ r hr) (p r)).2]
  refine ⟨_, a, b, Real.sq_sqrt (mul_nonneg ha hm), ?_, ?_⟩
  · intro r hr
    obtain ⟨hy, hz⟩ := back_spec (hΔ r hr).le (v r) 0
    refine ⟨?_, hb r hr, ?_, hz⟩
    · simp only [a, backJ, mul_zero, add_zero, mul_pow, hv r hr, ← mul_assoc,
        hq r hr, (nextP_cs (hΔ r hr) (p r)).1]
    · unfold a b
      rw [hy, hv r hr]
  · rw [sum_congr rfl hb, Real.sq_sqrt (mul_nonneg ha hm)]
    exact compensation F p q M

/-- The multiplicative tax can be charged directly to physical mass.
This avoids any exponential factor in the cumulative error. -/
theorem need_charge {Δ A Aj Ak ε : ℝ} (h : 1 ≤ Δ) (haj : 0 < Aj) (hak : 0 < Ak)
    (hj : A - Aj ≤ ε) (hk : A - Ak ≤ ε) (y z : ℝ) :
    (needJ Δ A Aj y z + needK Δ A Ak y z) - (y ^ 2 + z ^ 2) ≤
      ε * (y ^ 2 / Ak + z ^ 2 / Aj) := by
  have r : ∀ B : ℝ, 0 < B → ∀ x : ℝ, tax A B * x ^ 2 = (A - B) * (x ^ 2 / B) := by
    intro B hb x
    unfold tax
    field_simp
  unfold needJ needK
  rw [r Aj haj, r Ak hak]
  have hy : 0 ≤ y ^ 2 / Ak := by positivity
  have hz : 0 ≤ z ^ 2 / Aj := by positivity
  linear_combination back_sq h y z + (z ^ 2 / Aj) * hj + (y ^ 2 / Ak) * hk

end Transpose.Freeze
