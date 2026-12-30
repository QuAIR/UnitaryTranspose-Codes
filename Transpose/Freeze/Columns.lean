module

public import Transpose.Freeze.Prob

@[expose] public section

/-! Geometrically decreasing frozen columns following N+1 full columns.
The two active columns have heights i and t, respectively. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Freeze.History
open Cells
variable {d m k : ℕ} (P : History d m) (N : ℕ)

def front : ℕ := N+1+P.n
def slot (r : ℕ) : ℕ := P.front N - 1 - r

def columns (i t : ℕ) : Columns := fun a =>
  if a < N+1 then d else
  if a < P.front N then P.h (P.front N - 1 - a) else
  if a = P.front N then i else
  if a = P.front N + 1 then t else 0

theorem full {a : ℕ} (ha : a ≤ N) (i t : ℕ) : P.columns N i t a = d :=
  ite_eq_left (by omega)

@[simp] theorem front_val (i t : ℕ) : P.columns N i t (P.front N) = i := by
  simp [columns,front]; omega

@[simp] theorem back_val (i t : ℕ) : P.columns N i t (P.front N+1) = t := by
  simp [columns,front]; omega

@[simp] theorem after_val (i t : ℕ) {a : ℕ} (ha : P.front N+1 < a) :
    P.columns N i t a = 0 := by
  unfold columns front at *
  simp [show ¬ a < N+1 by omega, show ¬ a < N+1+P.n by omega,
    show a ≠ N+1+P.n by omega, show a ≠ N+1+P.n+1 by omega]

theorem slot_ge {r : ℕ} (hr : r < P.n) : N+1 ≤ P.slot N r := by
  unfold slot front; omega

theorem slot_lt {r : ℕ} (hr : r < P.n) : P.slot N r < P.front N := by
  unfold slot front; omega

theorem slot_val {r : ℕ} (hr : r < P.n) (i t : ℕ) :
    P.columns N i t (P.slot N r) = P.h r := by
  rw [columns, ite_eq_right (not_lt.mpr (P.slot_ge N hr)), ite_eq_left (P.slot_lt N hr)]
  rw [slot, Nat.sub_sub_self (show r ≤ P.front N - 1 by unfold front; omega)]

theorem columns_old {i t a : ℕ} (ha : N+1 ≤ a) (hf : a < P.front N) :
    P.columns N i t a = P.h (P.front N - 1 - a) := by
  rw [columns, ite_eq_right (not_lt.mpr ha), ite_eq_left hf]

theorem columns_le {i t : ℕ} (hd : m < d) (hi : i ≤ m) (ht : t ≤ i) (a : ℕ) :
    P.columns N i t a ≤ d := by
  unfold columns
  split_ifs with h1 h2
  · exact le_rfl
  · exact (P.below _ (by unfold front at *; omega)).le
  all_goals omega

theorem columns_mono {i t : ℕ} (hd : m < d) (hi : i ≤ m) (ht : t ≤ i) :
    Antitone (P.columns N i t) := by
  apply antitone_nat_of_succ_le
  intro a
  by_cases h : a ≤ N
  · rw [P.full N h]
    exact P.columns_le N hd hi ht _
  rcases lt_trichotomy (a+1) (P.front N) with h'|h'|h'
  · rw [P.columns_old N (by omega : N+1 ≤ a+1) h',
      P.columns_old N (by omega : N+1 ≤ a) (by omega)]
    have hh := P.spaced (P.front N - 1 - (a+1)) (P.front N - 1 - a)
      (by omega) (by unfold front at h' ⊢; omega)
    omega
  · have hh := P.high (P.front N - 1 - a) (by unfold front at h' ⊢; omega)
    conv_lhs => rw [h', front_val]
    rw [P.columns_old N (by omega : N+1 ≤ a) (by omega)]
    omega
  by_cases he : a = P.front N
  · subst a
    rw [front_val, back_val]
    exact ht
  rw [P.after_val N i t (by omega : P.front N+1 < a+1)]
  exact Nat.zero_le _

theorem valid {i t : ℕ} (hd : m < d) (hi : i ≤ m) (ht : t ≤ i) :
    Valid d (P.columns N i t) :=
  ⟨by rw [P.full N (Nat.zero_le _)]; omega, (P.full N (Nat.zero_le _) i t).le,
   P.columns_mono N hd hi ht, P.front N+2, P.after_val N _ _ (by omega)⟩

theorem legal_front {i t : ℕ} (hm : 0 < m) (hd : m < d) (hi : i ≤ m) :
    Legal d (P.columns N i t) (P.front N) := by
  unfold Legal
  rw [front_val]
  refine ⟨hi.trans_lt hd, Or.inr ?_⟩
  by_cases h : P.front N - 1 ≤ N
  · rw [P.full N h]; omega
  rw [P.columns_old N (by omega : N+1 ≤ P.front N-1) (by unfold front; omega), Nat.sub_self]
  have hx := P.high 0 (by unfold front at h; omega)
  omega

theorem legal_back {i t : ℕ} (hd : m < d) (hi : i ≤ m) (ht : t < i) :
    Legal d (P.columns N i t) (P.front N+1) := by
  unfold Legal
  rw [back_val, Nat.add_sub_cancel, front_val]
  exact ⟨by omega, Or.inr ht⟩

theorem legal_old {r : ℕ} (hm : 0 < m) (hr : r < P.n) (i t : ℕ) :
    Legal d (P.columns N i t) (P.slot N r) := by
  unfold Legal
  rw [P.slot_val N hr]
  refine ⟨P.below r hr, Or.inr ?_⟩
  by_cases h : r+1 < P.n
  · rw [show P.slot N r - 1 = P.slot N (r+1) by unfold slot; omega, P.slot_val N h]
    have := P.spaced r (r+1) (by omega) h
    have := P.high r hr
    omega
  rw [P.full N (show P.slot N r - 1 ≤ N by unfold slot front; omega)]
  exact P.below r hr

theorem grow_front (i t : ℕ) :
    grow (P.columns N i t) (P.front N) = P.columns N (i+1) t := by
  funext a
  by_cases ha : a = P.front N
  · subst a; simp [grow,front_val]
  rw [grow, ite_eq_right ha]
  simp [columns,ha]

theorem grow_back (i t : ℕ) :
    grow (P.columns N i t) (P.front N+1) = P.columns N i (t+1) := by
  funext a
  by_cases ha : a = P.front N+1
  · subst a; simp [grow,back_val]
  rw [grow, ite_eq_right ha]
  simp [columns,ha]

theorem gap_pair (i t : ℕ) :
    Cells.gap (P.columns N i t) (P.front N) (P.front N+1) = Freeze.gap i t := by
  rw [Cells.gap, ct, ct, front_val, back_val, Nat.cast_succ, Freeze.gap]
  ring

theorem gap_old_front {r : ℕ} (hr : r < P.n) (i t : ℕ) :
    Cells.gap (P.columns N i t) (P.slot N r) (P.front N) =
      dist (P.h r) (P.younger r i t) r := by
  rw [Cells.gap, ct, ct, P.slot_val N hr, front_val, slot,
    Nat.cast_sub (show r ≤ P.front N - 1 by unfold front; omega),
    Nat.cast_sub (show 1 ≤ P.front N by unfold front; omega),
    Nat.cast_one, dist, younger, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  ring

theorem gap_old_back {r : ℕ} (hr : r < P.n) (i t : ℕ) :
    Cells.gap (P.columns N i t) (P.slot N r) (P.front N+1) =
      dist (P.h r) (P.younger r i t) (r+1) := by
  rw [Cells.gap, ct, ct, P.slot_val N hr, back_val, slot,
    Nat.cast_sub (show r ≤ P.front N - 1 by unfold front; omega),
    Nat.cast_sub (show 1 ≤ P.front N by unfold front; omega),
    Nat.cast_one, dist, younger, ite_eq_right (by omega), ite_eq_right (by omega)]
  push_cast
  ring

end Transpose.Freeze.History
