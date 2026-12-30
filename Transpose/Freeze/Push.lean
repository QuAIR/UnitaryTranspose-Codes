module

public import Transpose.Freeze.Ready

@[expose] public section

/-! Identifying the terminal boundary of one sweep with the start boundary
of the next, including the newly frozen column and the inactive zero slot. -/
noncomputable section
open Finset
namespace Transpose.Freeze

theorem mark_pad {d h : ℝ} (hd : 0 < d) (hh : 0 < h) {L R : ℕ}
    {l l' r r' : Profile} (hl : ∀ i < L, l' i = l i)
    (hr : ∀ i < R, r' i = r i) (hz : r' R = 0) :
    mark d h L (R+1) l' r' = mark d h L R l r := by
  have h1 : ∏ i ∈ range L, leftFactor h l' i = ∏ i ∈ range L, leftFactor h l i := by
    apply prod_congr rfl
    intro i hi
    rw [leftFactor, leftFactor, hl i (mem_range.mp hi)]
  have h2 : ∏ i ∈ range R, rightFactor h r' i = ∏ i ∈ range R, rightFactor h r i := by
    apply prod_congr rfl
    intro i hi
    rw [rightFactor, rightFactor, dist, dist, hr i (mem_range.mp hi)]
  have h3 : rightFactor h r' R = (h + R + 1 + 1)/(h + R + 1) := by
    simp [rightFactor, dist, hz]
  unfold mark
  rw [prod_range_succ, h1, h2, h3, Nat.cast_succ, ← add_assoc h]
  field_simp

namespace History
variable {d m k : ℕ} (P : History d m) (hm : 0 < m) (hd : m < d) (hk : 3*k ≤ 2*m)

@[simp] theorem pushed_zero : (P.push hd hk).h 0 = m := rfl

@[simp] theorem pushed_succ (i : ℕ) : (P.push hd hk).h (i+1) = P.h i := rfl

include hm in
theorem push_old {r : ℕ} (hr : r < P.n) (t : ℕ) :
    (P.push hd hk).old t 0 (r+1) = P.old m t r := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hm.trans hd
  unfold old
  rw [pushed_succ, show (P.push hd hk).n - 1 - (r+1) = P.n - 1 - r by
    change P.n + 1 - 1 - (r + 1) = _; omega]
  apply mark_pad hd0 (P.pos hm hr)
  · intro i _
    rw [older, older, show r+1+i+1 = r+i+1+1 by omega, pushed_succ]
  · intro j hj
    rcases lt_trichotomy j r with h|h|h
    · have e : r + 1 - 1 - j = (r - 1 - j) + 1 := by omega
      rw [younger, younger, ite_eq_left (by omega), ite_eq_left h, e, pushed_succ]
    · subst j
      simp [younger]
    · obtain rfl : j = r+1 := by omega
      simp [younger]
  · simp [younger]

include hm in
theorem push_fresh (t : ℕ) : (P.push hd hk).old t 0 0 = P.fresh t := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hm.trans hd
  unfold old fresh
  rw [pushed_zero, show (P.push hd hk).n - 1 - 0 = P.n by
    change P.n + 1 - 1 - 0 = _; omega]
  apply mark_pad hd0 (by positivity)
  · intro i _
    simp [older]
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp [younger]
  · simp [younger]

include hm in
theorem push_available (t : ℕ) :
    (P.push hd hk).available t 0 = P.available m t - P.fresh t := by
  have e : ∑ i ∈ range P.n, (P.push hd hk).old t 0 (i+1) =
      ∑ i ∈ range P.n, P.old m t i :=
    sum_congr rfl fun i hi => P.push_old hm hd hk (mem_range.mp hi) t
  unfold available active
  rw [show (P.push hd hk).n = P.n + 1 by rfl, sum_range_succ', e, P.push_fresh hm hd hk]
  ring

end History
namespace History
variable {d m : ℕ} (P : History d m)

theorem old_vertical (hm0 : 1000 ≤ m) {i : ℕ} (hi : i < m) {M : ℝ} (hM : 0 ≤ M) :
    let Δ := fun r => dist (P.h r) (P.younger r i 0) r
    ∃ (w : ℝ) (a b : Profile), w ^ 2 = P.available (i+1) 0 * M ∧
      (∀ r ∈ range P.n, a r ^ 2 = P.old i 0 r * M ∧
        b r ^ 2 = (P.old (i+1) 0 r - P.old i 0 r) * M ∧
        (c (Δ r) * a r - s (Δ r) * b r) ^ 2 = P.old (i+1) 0 r * M ∧
        s (Δ r) * a r + c (Δ r) * b r = 0) ∧
      (∑ r ∈ range P.n, b r ^ 2) + w ^ 2 = P.available i 0 * M := by
  have hp : 0 < m := by omega
  refine vertical (p := P.old i 0) (q := P.old (i+1) 0)
    (Δ := fun r => dist (P.h r) (P.younger r i 0) r) hM ?_ ?_ ?_ ?_
  · exact fun r hr => (P.old_bound hp hi.le (Nat.zero_le _) (mem_range.mp hr)).1
  · intro r hr
    have h0 : (0:ℝ) < m := by positivity
    linarith [P.dist_bound hi.le (Nat.zero_le _) (mem_range.mp hr) r]
  · exact fun r hr => P.old_down hp hi.le (Nat.zero_le _) (mem_range.mp hr)
  · exact ((P.reserve hm0).pos (i+1) hi 0 (Nat.zero_le _)).le

end History

end Transpose.Freeze
