module

public import Transpose.Freeze.Factors

@[expose] public section

/-! Frozen heights, newest first. The current two active heights are
supplied separately. Estimates are uniform in the number of old columns. -/
noncomputable section
open Finset
namespace Transpose.Freeze

structure History (d m : ℕ) where
  n : ℕ
  h : ℕ → ℕ
  high : ∀ r < n, 3 * m ≤ 2 * h r
  below : ∀ r < n, h r < d
  spaced : ∀ r s, r < s → s < n → 3 * h r ≤ 2 * h s

namespace History
variable {d m : ℕ} (P : History d m)

def empty (d m : ℕ) : History d m where
  n := 0
  h := fun _ => 0
  high := by intros; omega
  below := by intros; omega
  spaced := by intros; omega

def push {k : ℕ} (hd : m < d) (hk : 3*k ≤ 2*m) : History d k where
  n := P.n + 1
  h := fun i => match i with | 0 => m | j+1 => P.h j
  high := by
    intro r hr
    cases r with
    | zero => exact hk
    | succ r => exact le_trans (by omega) (P.high r (by omega))
  below := by
    intro r hr
    cases r with
    | zero => exact hd
    | succ r => exact P.below r (by omega)
  spaced := by
    intro r s hrs hs
    cases s with
    | zero => omega
    | succ s =>
      cases r with
      | zero => exact P.high s (by omega)
      | succ r => exact P.spaced r s (by omega) (by omega)

def older (r : ℕ) : Profile := fun j => P.h (r+j+1)

def younger (r a t : ℕ) : Profile := fun j =>
  if j < r then P.h (r-1-j) else if j = r then a else t

def old (a t r : ℕ) := mark d (P.h r) (P.n - 1 - r) (r+2)
  (P.older r) (P.younger r a t)

def fresh (t : ℕ) := mark d m P.n 1 (fun j => P.h j) (fun _ => t)

def available : Grid := fun a t => active (range P.n) (P.old a t)

def share : Profile := fun t => P.fresh t / P.available m t

theorem high_real {r : ℕ} (hr : r < P.n) : 3 * (m:ℝ) ≤ 2 * P.h r := by
  exact_mod_cast P.high r hr

theorem pos {r : ℕ} (hm : 0 < m) (hr : r < P.n) : 0 < (P.h r : ℝ) := by
  exact_mod_cast (show 0 < P.h r by have := P.high r hr; omega)

theorem older_bound {r : ℕ} (hr : r < P.n) (j : ℕ) (hj : j < P.n - 1 - r) :
    (P.h r : ℝ) ≤ P.older r j ∧ P.older r j ≤ d := by
  have hs : r + j + 1 < P.n := by omega
  have h := P.spaced r _ (by omega : r < r+j+1) hs
  unfold older
  exact ⟨by exact_mod_cast (show P.h r ≤ P.h (r+j+1) by omega),
    by exact_mod_cast (P.below _ hs).le⟩

theorem younger_bound {a t r : ℕ} (ha : a ≤ m) (ht : t ≤ m) (hr : r < P.n)
    (j : ℕ) : P.younger r a t j ≤ 2 * P.h r / 3 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
  unfold younger
  split
  · rename_i hj
    rw [mul_comm]
    exact_mod_cast P.spaced (r-1-j) r (by omega) hr
  · split
    · exact_mod_cast (show a * 3 ≤ 2 * P.h r by have := P.high r hr; omega)
    · exact_mod_cast (show t * 3 ≤ 2 * P.h r by have := P.high r hr; omega)

theorem old_bound {a t r : ℕ} (hm : 0 < m) (ha : a ≤ m) (ht : t ≤ m)
    (hr : r < P.n) :
    0 ≤ P.old a t r ∧ P.old a t r ≤ 3 / (P.h r : ℝ) :=
  mark_bound (P.pos hm hr) (by exact_mod_cast P.below r hr)
    (P.older_bound hr) (fun j _ => P.younger_bound ha ht hr j)

theorem fresh_bound {t : ℕ} (hm : 0 < m) (hd : m < d) (ht : 3*t ≤ 2*m) :
    0 ≤ P.fresh t ∧ P.fresh t ≤ 3 / (m:ℝ) := by
  apply mark_bound (by positivity) (by exact_mod_cast hd)
  · intro j hj
    exact ⟨by exact_mod_cast (show m ≤ P.h j by have := P.high j hj; omega),
      by exact_mod_cast (P.below j hj).le⟩
  · intro j _
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3), mul_comm]
    exact_mod_cast ht

/-- Uniform content gap from an old column to either current column. -/
theorem dist_bound {a t r : ℕ} (ha : a ≤ m) (ht : t ≤ m) (hr : r < P.n)
    (j : ℕ) : (m:ℝ)/2 + 1 ≤ dist (P.h r) (P.younger r a t) j := by
  unfold dist
  linarith [P.high_real hr, P.younger_bound ha ht hr j, Nat.cast_nonneg (α := ℝ) j]

theorem old_down {a t r : ℕ} (hm : 0 < m) (ha : a ≤ m) (ht : t ≤ m) (hr : r < P.n) :
    P.old (a+1) t r =
      nextP (dist (P.h r) (P.younger r a t) r) (P.old a t r) := by
  apply mark_next (by omega)
  · have : (0:ℝ) < m := by positivity
    linarith [P.dist_bound ha ht hr r]
  · simp [younger]
  · intro j _ h
    simp [younger, h]

theorem old_across {a t r : ℕ} (hm : 0 < m) (ha : a ≤ m) (ht : t ≤ m) (hr : r < P.n) :
    P.old a (t+1) r =
      nextP (dist (P.h r) (P.younger r a t) (r+1)) (P.old a t r) := by
  apply mark_next (by omega)
  · have : (0:ℝ) < m := by positivity
    linarith [P.dist_bound ha ht hr (r+1)]
  · simp [younger]
  · intro j hj h
    rcases (show j ≤ r by omega).eq_or_lt with rfl|hl
    · simp [younger]
    · simp [younger, hl]

theorem fresh_next {t : ℕ} (ht : t < m) :
    P.fresh (t+1) = nextP (gap m t) (P.fresh t) := by
  rw [show gap m t = dist m (fun _ => t) 0 by simp [gap, dist], fresh, fresh]
  apply mark_next (i := 0) (by omega)
  · have h : (t:ℝ) < m := by exact_mod_cast ht
    unfold dist
    simp only [Nat.cast_zero]
    linarith
  · simp
  · intros; omega

theorem inverse_sum (hm : 0 < m) :
    (∑ r ∈ range P.n, 3 / (P.h r : ℝ)) ≤ 6 / m := by
  have haux (k : ℕ) (hk : k < P.n) :
      (∑ r ∈ range (k+1), 3 / (P.h r : ℝ)) + 2 * (3 / (P.h k : ℝ)) ≤ 6 / m := by
    induction k with
    | zero =>
      rw [sum_range_succ, sum_range_zero, zero_add]
      have hh := P.pos hm hk
      field_simp
      linarith [P.high_real hk]
    | succ k ih =>
      have hk' : k < P.n := by omega
      have hl : 3 * (3 / (P.h (k+1) : ℝ)) ≤ 2 * (3 / (P.h k : ℝ)) := by
        have hh := P.pos hm hk
        have hg := P.pos hm hk'
        have hs : 3 * (P.h k : ℝ) ≤ 2 * P.h (k+1) :=
          by exact_mod_cast P.spaced k (k+1) (by omega) hk
        field_simp
        linarith
      rw [sum_range_succ]
      linarith [ih hk']
  cases h : P.n with
  | zero => simp; positivity
  | succ k =>
    have hk : k < P.n := by omega
    have hh := P.pos hm hk
    exact le_trans (le_add_of_nonneg_right (by positivity)) (haux k hk)

theorem available_bound (hm : 0 < m) {a t : ℕ} (ha : a ≤ m) (ht : t ≤ m) :
    1 - 6 / (m:ℝ) ≤ P.available a t ∧ P.available a t ≤ 1 := by
  constructor
  · apply sub_le_sub_left
    refine le_trans (sum_le_sum ?_) (P.inverse_sum hm)
    exact fun r hr => (P.old_bound hm ha ht (mem_range.mp hr)).2
  · exact active_le_one fun r hr => (P.old_bound hm ha ht (mem_range.mp hr)).1

end History
def delta (m : ℕ) : ℝ := 24 / (m:ℝ)^3
def tolerance (m : ℕ) : ℝ := 6 / m

theorem tolerance_small {m : ℕ} (hm : 1000 ≤ m) : 0 ≤ tolerance m ∧ tolerance m ≤ 1/100 := by
  have hm' : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0:ℝ) < m := by linarith
  unfold tolerance
  exact ⟨by positivity, (div_le_iff₀ hmp).mpr (by linarith)⟩

namespace History
variable {d m : ℕ} (P : History d m)

theorem available_drop {a t a' t' : ℕ}
    (hm : 0 < m) (ha : a ≤ m) (ht : t ≤ m)
    (hs : ∀ r < P.n, ∃ j, P.old a' t' r =
      nextP (dist (P.h r) (P.younger r a t) j) (P.old a t r)) :
    0 ≤ P.available a t - P.available a' t' ∧ P.available a t - P.available a' t' ≤ delta m := by
  have h (r : ℕ) (hr : r ∈ range P.n) :
      0 ≤ P.old a' t' r - P.old a t r ∧
      P.old a' t' r - P.old a t r ≤ P.old a t r / ((m:ℝ)/2) ^ 2 := by
    have h' := mem_range.mp hr
    obtain ⟨j, hj⟩ := hs r h'
    rw [hj]
    exact mark_increment (P.old_bound hm ha ht h').1 (by positivity) (P.dist_bound ha ht h' j)
  unfold available active
  rw [sub_sub_sub_cancel_left, ← sum_sub_distrib]
  refine ⟨sum_nonneg (fun i hi => (h i hi).1), ?_⟩
  refine le_trans (sum_le_sum (fun i hi => (h i hi).2)) ?_
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv]
  have ht' : ∑ i ∈ range P.n, P.old a t i ≤ 6 / m := by
    refine le_trans (sum_le_sum ?_) (P.inverse_sum hm)
    exact fun _ hi => (P.old_bound hm ha ht (mem_range.mp hi)).2
  refine (div_le_div_of_nonneg_right ht' (by positivity)).trans ?_
  exact le_of_eq (by unfold delta; field_simp; ring)

theorem available_half (hm : 1000 ≤ m) {a t : ℕ} (ha : a ≤ m) (ht : t ≤ m) :
    1 / 2 ≤ P.available a t := by
  have h := (P.available_bound (by omega) ha ht).1
  have h' := (tolerance_small hm).2
  unfold tolerance at h'
  linarith

theorem reserve (hm : 1000 ≤ m) : Reserve m (delta m) P.available where
  nonneg := by unfold delta; positivity
  pos i hi t ht := lt_of_lt_of_le (by norm_num) (P.available_half hm hi (ht.trans hi))
  down i hi t ht := P.available_drop (by omega) hi.le (by omega) fun r hr =>
    ⟨r, P.old_down (by omega) hi.le (by omega) hr⟩
  across i hi t ht := P.available_drop (by omega) hi (by omega) fun r hr =>
    ⟨r+1, P.old_across (by omega) hi (by omega) hr⟩

theorem share_bound (hm : 1000 ≤ m) (hd : m < d) {t : ℕ} (ht : 3*t ≤ 2*m) :
    0 ≤ P.share t ∧ P.share t ≤ tolerance m := by
  have ht' : t ≤ m := by omega
  have ha := P.available_half hm le_rfl ht'
  have hp : 0 < P.available m t := by linarith
  have hmp : 0 < m := by omega
  obtain ⟨h0, h1⟩ := P.fresh_bound hmp hd ht
  unfold share
  refine ⟨div_nonneg h0 hp.le, ?_⟩
  refine (div_le_div_of_nonneg_right h1 hp.le).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ) < 1/2) ha).trans ?_
  exact le_of_eq (by unfold tolerance; ring)

theorem share_step (hm : 1000 ≤ m) (hd : m < d) {t : ℕ} (ht : 3*t ≤ 2*m) :
    0 ≤ P.share (t+1) - P.share t ∧
    P.share (t+1) - P.share t ≤ 102 / (m:ℝ) ^ 3 := by
  have hm0 : 0 < m := by omega
  have ht' : t < m := by omega
  have htr : (3:ℝ)*t ≤ 2*m := by exact_mod_cast ht
  obtain ⟨hp, hq⟩ := P.fresh_bound hm0 hd ht
  have hinc : 0 ≤ P.fresh (t+1) - P.fresh t ∧
      P.fresh (t+1) - P.fresh t ≤ 27 / (m:ℝ)^3 := by
    rw [P.fresh_next ht']
    have h := mark_increment hp (by positivity : (0:ℝ) < m/3)
      (show (m:ℝ)/3 + 1 ≤ gap m t by unfold gap; linarith)
    refine ⟨h.1, h.2.trans ((div_le_div_of_nonneg_right hq (by positivity)).trans ?_)⟩
    exact le_of_eq (by field_simp; ring)
  have hb := P.share_bound hm hd ht
  have hb1 : P.share t ≤ 1 := by linarith [hb.2, (tolerance_small hm).2]
  have hA := (P.reserve hm).across m le_rfl t ht'
  have he := P.available_half hm le_rfl ht'
  have he' := P.available_half hm le_rfl ht'.le
  have ha : 0 < P.available m t := by linarith
  have ha' : 0 < P.available m (t+1) := by linarith
  have h0 : P.share (t+1) - P.share t =
      ((P.fresh (t+1) - P.fresh t) +
        P.share t * (P.available m t - P.available m (t+1))) / P.available m (t+1) := by
    unfold share
    field_simp
    ring
  rw [h0]
  refine ⟨div_nonneg (add_nonneg hinc.1 (mul_nonneg hb.1 hA.1)) ha'.le, ?_⟩
  have h1 := (mul_le_of_le_one_left hA.1 hb1).trans hA.2
  refine (div_le_div_of_nonneg_right (add_le_add hinc.2 h1) ha'.le).trans ?_
  refine (div_le_div_of_nonneg_left (by unfold delta; positivity)
    (by norm_num : (0:ℝ) < 1/2) he).trans ?_
  exact le_of_eq (by unfold delta; ring)

end History

end Transpose.Freeze
