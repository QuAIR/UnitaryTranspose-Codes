module

public import Transpose.Freeze.Stage

@[expose] public section

/-! Mark probabilities written as products in order of distance from the
chosen column. Telescoping gives estimates independent of the width. -/
noncomputable section
open Finset
namespace Transpose.Freeze

def leftFactor (h : ℝ) (l : Profile) (i : ℕ) :=
  (l i - h + i) / (l i - h + i + 1)

def dist (h : ℝ) (r : Profile) (i : ℕ) := h - r i + i + 1

def rightFactor (h : ℝ) (r : Profile) (i : ℕ) :=
  (dist h r i + 1) / dist h r i

/-- d is the dimension, h the chosen height, L and R count the columns
on its two sides, and l and r list these heights nearest first. -/
def mark (d h : ℝ) (L R : ℕ) (l r : Profile) :=
  (d - h + L) / (d * (h + R + 1)) *
  (∏ i ∈ range L, leftFactor h l i) * ∏ i ∈ range R, rightFactor h r i

theorem left_prod {d h : ℝ} (hd : h < d) {L : ℕ} {l : Profile}
    (hl : ∀ i < L, h ≤ l i ∧ l i ≤ d) :
    0 ≤ ∏ i ∈ range L, leftFactor h l i ∧
    ∏ i ∈ range L, leftFactor h l i ≤ (d - h) / (d - h + L) := by
  have hp := sub_pos.mpr hd
  induction L with
  | zero => simp [div_self hp.ne']
  | succ n ih =>
    obtain ⟨hn, hu⟩ := ih fun _ hi => hl _ (by omega)
    obtain ⟨hn1, hn2⟩ := hl n (by omega)
    have h0 : 0 ≤ l n - h + n := add_nonneg (sub_nonneg.mpr hn1) (by positivity)
    have h1 : 0 ≤ leftFactor h l n := div_nonneg h0 (by positivity)
    have h2 : leftFactor h l n ≤ (d - h + n) / (d - h + n + 1) := by
      unfold leftFactor
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    rw [prod_range_succ]
    refine ⟨mul_nonneg hn h1, ?_⟩
    refine le_trans (mul_le_mul hu h2 h1 (by positivity)) ?_
    push_cast
    rw [← add_assoc]
    exact le_of_eq (by field_simp)

theorem right_prod {h : ℝ} (hh : 0 < h) {R : ℕ} {r : Profile}
    (hr : ∀ i < R, r i ≤ 2 * h / 3) :
    0 ≤ ∏ i ∈ range R, rightFactor h r i ∧
    ∏ i ∈ range R, rightFactor h r i ≤ (h/3 + R + 1) / (h/3 + 1) := by
  induction R with
  | zero => simp [div_self (show h/3 + 1 ≠ 0 by positivity)]
  | succ n ih =>
    obtain ⟨hn, hu⟩ := ih fun _ hi => hr _ (by omega)
    have hd : h/3 + n + 1 ≤ dist h r n := by unfold dist; linarith [hr n (by omega)]
    have hp : 0 < dist h r n := lt_of_lt_of_le (by positivity) hd
    have h1 : 0 ≤ rightFactor h r n := div_nonneg (by positivity) hp.le
    have h2 : rightFactor h r n ≤ (h/3 + n + 1 + 1) / (h/3 + n + 1) := by
      unfold rightFactor
      rw [div_le_div_iff₀ hp (by positivity)]
      linarith
    rw [prod_range_succ]
    refine ⟨mul_nonneg hn h1, ?_⟩
    refine le_trans (mul_le_mul hu h2 h1 (by positivity)) ?_
    push_cast
    rw [← add_assoc]
    exact le_of_eq (by field_simp)

theorem mark_bound {d h : ℝ} (hh : 0 < h) (hd : h < d) {L R : ℕ} {l r : Profile}
    (hl : ∀ i < L, h ≤ l i ∧ l i ≤ d) (hr : ∀ i < R, r i ≤ 2 * h / 3) :
    0 ≤ mark d h L R l r ∧ mark d h L R l r ≤ 3 / h := by
  obtain ⟨hln, hlu⟩ := left_prod hd hl
  obtain ⟨hrn, hru⟩ := right_prod hh hr
  have hp := sub_pos.mpr hd
  have hd0 := hh.trans hd
  unfold mark
  refine ⟨by positivity, ?_⟩
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hlu (by positivity))
    hru hrn (by positivity)) ?_
  calc
    _ = (d-h)/d * ((h/3 + R + 1) / (h+R+1)) * (1/(h/3 + 1)) := by
      field_simp
    _ ≤ 1 * 1 * (1/(h/3 + 1)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul ((div_le_iff₀ hd0).mpr (by linarith))
        ((div_le_iff₀ (by positivity)).mpr (by linarith)) (by positivity) zero_le_one
    _ ≤ _ := by
      rw [one_mul, one_mul, div_le_div_iff₀ (by positivity) hh]
      linarith

theorem right_change {h : ℝ} {i : ℕ} {r r' : Profile} (hg : 1 < dist h r i)
    (hi : r' i = r i + 1) :
    rightFactor h r' i = rightFactor h r i *
      (dist h r i ^ 2 / (dist h r i ^ 2 - 1)) := by
  have h1 : dist h r' i = dist h r i - 1 := by unfold dist; rw [hi]; ring
  have h2 : 0 < dist h r i := by linarith
  have h3 : 0 < dist h r i - 1 := by linarith
  have h4 : 0 < dist h r i ^ 2 - 1 := by nlinarith
  unfold rightFactor
  rw [h1]
  field_simp
  ring

/-- Exact mixed ratio for the mark product. The index of the growing
column may be any positive distance to the right, including the nearest. -/
theorem mark_next {d h : ℝ} {L R i : ℕ} {l r r' : Profile} (hi : i < R)
    (hg : 1 < dist h r i) (h1 : r' i = r i + 1)
    (h2 : ∀ j < R, j ≠ i → r' j = r j) :
    mark d h L R l r' = nextP (dist h r i) (mark d h L R l r) := by
  let z := dist h r i ^ 2 / (dist h r i ^ 2 - 1)
  have hfac (j : ℕ) (hj : j ∈ range R) :
      rightFactor h r' j = rightFactor h r j * (if j = i then z else 1) := by
    by_cases he : j = i
    · subst j
      rw [ite_eq_left rfl]
      exact right_change hg h1
    · simp [rightFactor, dist, he, h2 j (mem_range.mp hj) he]
  unfold mark nextP
  rw [prod_congr rfl hfac, prod_mul_distrib]
  simp [hi, z, mul_assoc]

theorem mark_increment {x p g : ℝ} (hp : 0 ≤ p) (hx : 0 < x)
    (hg : x + 1 ≤ g) :
    0 ≤ nextP g p - p ∧ nextP g p - p ≤ p / x ^ 2 := by
  have h : 1 < g := by linarith
  rw [nextP_sub h]
  have h1 : 0 < g ^ 2 - 1 := by nlinarith
  exact ⟨by positivity, div_le_div_of_nonneg_left hp (by positivity) (by nlinarith)⟩

end Transpose.Freeze
