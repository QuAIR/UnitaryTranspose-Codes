module

public import Transpose.Freeze.Columns
public import Transpose.Compiler.Sum
public import Mathlib.Tactic.Module

@[expose] public section

/-! Exact Gram steps of a triangular cell. The spectator terms are
independent labelled routes. Positive rescaling joins them to the signed
two-path routes, with no cancellation assumed between distinct labels. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Freeze
open Finset Cells Compiler
variable {d : ℕ}

/-- One collector for each preexisting frozen column. Only the active
column is consumed, and the output is entirely on the old mark. -/
theorem pay_one (R : Rules d) {h : Columns} {i j : ℕ} {p q : ℝ}
    (hv : Valid d h) (hij : i < j) (hi : Legal d h i) (hj : Legal d h j)
    (hg : 1 < Cells.gap h i j) (hp : 0 ≤ p) (hq : q = nextP (Cells.gap h i j) p) :
    Step (p • R.mark h i + (q-p) • R.mark h j) (q • R.mark (grow h j) i) := by
  obtain ⟨a,b,hy,hz,ha,hb⟩ := frozen_route_mass hg hp (show (0:ℝ) ≤ 1 by norm_num)
  rw [← hq, mul_one] at hy hb
  rw [mul_one] at ha
  have hr := R.pair hv hij hi hj a b
  change Step (a^2 • _ + b^2 • _)
    ((c (Cells.gap h i j)*a - s (Cells.gap h i j)*b)^2 • _ +
     (s (Cells.gap h i j)*a + c (Cells.gap h i j)*b)^2 • _) at hr
  rw [hy, hz, ha, hb, zero_pow (by decide : 2 ≠ 0), zero_smul, add_zero] at hr
  exact hr

theorem pay_all {n : ℕ} {J : Kernel d} {O T : ℕ → Kernel d} {p q : Profile}
    (h : ∀ r < n, Step (p r • O r + (q r-p r) • J) (q r • T r)) :
    Step ((∑ r ∈ range n, p r • O r) + (active (range n) p - active (range n) q) • J)
      (∑ r ∈ range n, q r • T r) := by
  have ht := Step.sum (range n) (fun r hr => h r (mem_range.mp hr))
  rw [sum_add_distrib, ← sum_smul, sum_sub_distrib] at ht
  rw [active, active, sub_sub_sub_cancel_left]
  exact ht

theorem pay_active {J K O T : Kernel d} {A B : ℝ} (hb : 0 ≤ B)
    (ho : Step (O + (A-B) • J) T) (hr : Step J K) :
    Step (O + A • J) (T + B • K) := by
  have h := ho.add (hr.smul hb)
  rw [add_assoc, ← add_smul, sub_add_cancel] at h
  exact h

namespace History
variable {m : ℕ} (P : History d m) (R : Rules d) (N : ℕ)

def reserved (i t : ℕ) : Kernel d :=
  ∑ r ∈ range P.n, P.old i t r • R.mark (P.columns N i t) (P.slot N r)

def J (i t : ℕ) : Kernel d := R.mark (P.columns N i t) (P.front N)
def K (i t : ℕ) : Kernel d := R.mark (P.columns N i t) (P.front N+1)

def left (i t : ℕ) : Kernel d := P.reserved R N i t + P.available i t • P.J R N i t
def right (i t : ℕ) : Kernel d := P.reserved R N i t + P.available i t • P.K R N i t

theorem pay_front {i t : ℕ} (hm : 0 < m) (hd : m < d) (hi : i < m) (ht : t ≤ i) :
    Step (P.reserved R N i t + (P.available i t - P.available (i+1) t) • P.J R N i t)
      (P.reserved R N (i+1) t) := by
  apply pay_all
  intro r hr
  rw [J, ← grow_front]
  apply pay_one R (P.valid N hd hi.le ht) (P.slot_lt N hr) (P.legal_old N hm hr _ _)
    (P.legal_front N hm hd hi.le)
  · rw [P.gap_old_front N hr]
    have hp : (0:ℝ) < m := by positivity
    linarith [P.dist_bound hi.le (ht.trans hi.le) hr r]
  · exact (P.old_bound hm hi.le (ht.trans hi.le) hr).1
  · rw [P.gap_old_front N hr]
    exact P.old_down hm hi.le (ht.trans hi.le) hr

theorem pay_back {i t : ℕ} (hm : 0 < m) (hd : m < d) (hi : i ≤ m) (ht : t < i) :
    Step (P.reserved R N i t + (P.available i t - P.available i (t+1)) • P.K R N i t)
      (P.reserved R N i (t+1)) := by
  apply pay_all
  intro r hr
  rw [K, ← grow_back]
  have hi' := P.slot_lt N hr
  apply pay_one R (P.valid N hd hi ht.le) (Nat.lt_succ_of_lt hi') (P.legal_old N hm hr _ _)
    (P.legal_back N hd hi ht)
  · rw [P.gap_old_back N hr]
    have hp : (0:ℝ) < m := by positivity
    linarith [P.dist_bound hi (ht.le.trans hi) hr (r+1)]
  · exact (P.old_bound hm hi (ht.le.trans hi) hr).1
  · rw [P.gap_old_back N hr]
    exact P.old_across hm hi (ht.le.trans hi) hr

theorem vertical_step {i : ℕ} (hm : 1000 ≤ m) (hd : m < d) (hi : i < m) :
    Step (P.left R N i 0) (P.left R N (i+1) 0) := by
  have hm0 : 0 < m := by omega
  apply pay_active ((P.reserve hm).pos _ hi 0 (by omega)).le
    (P.pay_front R N hm0 hd hi (Nat.zero_le _))
  rw [J, J, ← grow_front]
  apply R.vertical (P.valid N hd hi.le (Nat.zero_le _)) (P.legal_front N hm0 hd hi.le)
  rw [grow_front]
  exact P.legal_front N hm0 hd hi

theorem pair_step {i t : ℕ} (hm : 0 < m) (hd : m < d) (hi : i ≤ m) (ht : t < i)
    (a b : ℝ) :
    Step (a^2 • P.J R N i t + b^2 • P.K R N i t)
      ((c (Freeze.gap i t) * a - s (Freeze.gap i t) * b)^2 • P.J R N i (t+1) +
       (s (Freeze.gap i t) * a + c (Freeze.gap i t) * b)^2 • P.K R N (i+1) t) := by
  have h := R.pair (P.valid N hd hi ht.le) (Nat.lt_succ_self _)
    (P.legal_front N hm hd hi) (P.legal_back N hd hi ht) a b
  rw [P.gap_pair, grow_back, grow_front] at h
  exact h

theorem diagonal_step {i : ℕ} (hm : 0 < m) (hd : m < d) (hi : i < m) :
    Step (P.J R N i i) (P.K R N (i+1) i) := by
  rw [J, K, ← grow_front]
  exact R.horizontal (P.valid N hd hi.le le_rfl) (P.legal_front N hm hd hi.le)
    (by rw [front_val, back_val])

end History
end Transpose.Freeze
