module

public import Transpose.Freeze.Kernel
public import Transpose.Freeze.Carry

@[expose] public section

/-! Exact identification of marks after adding a frozen column. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Freeze
open Cells Compiler Finset
variable {d m k : ℕ}
namespace History
variable (P : History d m) (R : Rules d) (N : ℕ) (hd : m < d) (hk : 3*k ≤ 2*m)

theorem front_push : (P.push hd hk).front N = P.front N + 1 := by
  unfold front
  rw [show (P.push hd hk).n = P.n+1 by rfl]
  omega

theorem slot_push (r : ℕ) : (P.push hd hk).slot N (r+1) = P.slot N r := by
  rw [slot, front_push, slot]
  omega

theorem slot_zero : (P.push hd hk).slot N 0 = P.front N := by
  rw [slot, front_push]; omega

theorem col_push (t : ℕ) : (P.push hd hk).columns N t 0 = P.columns N m t := by
  funext a
  by_cases h : a ≤ N
  · rw [full _ _ h, P.full N h]
  rcases lt_trichotomy a (P.front N) with ha|ha|ha
  · rw [columns_old _ N (by omega : N+1 ≤ a) (by rw [front_push]; omega),
      columns_old P N (by omega : N+1 ≤ a) ha, front_push]
    rw [show P.front N+1-1-a = P.front N-1-a+1 by omega, pushed_succ]
  · subst a
    rw [← P.slot_zero N hd hk, slot_val _ _ (by change 0 < P.n+1; omega),
      P.slot_zero N hd hk, pushed_zero, front_val]
  by_cases h1 : a = P.front N+1
  · subst a
    rw [back_val, ← P.front_push N hd hk, front_val]
  rw [P.after_val N m t (by omega)]
  have hx := P.front_push N hd hk
  by_cases h2 : a = (P.push hd hk).front N + 1
  · subst a; rw [back_val]
  exact after_val _ _ _ _ (by omega)

theorem reserve_push (hm : 0 < m) (t : ℕ) :
    (P.push hd hk).reserved R N t 0 =
      P.fresh t • P.J R N m t + P.reserved R N m t := by
  rw [reserved, show (P.push hd hk).n = P.n+1 by rfl, sum_range_succ',
      P.push_fresh hm hd hk, P.col_push N hd hk, slot_zero, J, reserved, add_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [P.push_old hm hd hk (mem_range.mp hi), slot_push]

theorem left_push (hm : 0 < m) (t : ℕ) :
    (P.push hd hk).left R N t 0 =
      P.reserved R N m t + P.fresh t • P.J R N m t +
        (P.available m t - P.fresh t) • P.K R N m t := by
  rw [left, P.reserve_push R N hd hk hm, P.push_available hm hd hk, J, J,
    P.col_push N hd hk, front_push, add_comm (_ • _) (P.reserved R N m t), K]

end History

end Transpose.Freeze
