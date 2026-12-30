module

public import Transpose.Freeze.Terminal

@[expose] public section

/-! The terminal parent with two zero columns is a valid endpoint.
All the old shares become the corresponding endpoint weights. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Freeze.History
open Cells Compiler Finset

variable {d : ℕ} (T : History d 0) (R : Rules d) (N : ℕ)

theorem prob_full {i : ℕ} (hi : i ≤ N) :
    prob d (T.columns N 0 0) (T.front N+1) i = 0 := by
  unfold prob
  cases i with
  | zero => simp [ct, T.full N (Nat.zero_le _)]
  | succ i =>
    apply mul_eq_zero_of_right
    apply prod_eq_zero (mem_range.mpr (show i < T.front N+1+1 by unfold front; omega))
    rw [ite_eq_right (by omega),ct,ct,T.full N hi,T.full N (show i ≤ N by omega),
        Nat.cast_succ, show (i:ℝ)+1-d-((i:ℝ)-d) = 1 by ring]
    norm_num

theorem terminal_sum (hd : 0 < d) :
    T.left R N 0 0 = ∑ i ∈ range (T.front N+1+1),
      prob d (T.columns N 0 0) (T.front N+1) i • R.mark (T.columns N 0 0) i := by
  let f := fun i => prob d (T.columns N 0 0) (T.front N+1) i • R.mark (T.columns N 0 0) i
  rw [← sum_range_reflect f (T.front N+1+1)]
  simp only [Nat.add_sub_cancel]
  rw [← sum_subset (range_mono (show T.n+2 ≤ T.front N+1+1 by unfold front; omega))
    (f := fun i => f (T.front N+1-i)) (by
      intro i _ hi
      rw [mem_range] at hi
      unfold f
      rw [T.prob_full N (by unfold front; omega),zero_smul])]
  unfold f
  rw [sum_range_succ',sum_range_succ',
    T.prob_short N hd le_rfl le_rfl (show 0 < T.n+2 by omega),
    T.prob_short N hd le_rfl le_rfl (show 1 < T.n+2 by omega),
    T.absent, T.terminal_mark hd, zero_smul, add_zero, Nat.add_sub_cancel]
  unfold left J reserved
  congr 1
  apply sum_congr rfl
  intro r hr
  have h := mem_range.mp hr
  rw [T.prob_short N hd le_rfl le_rfl (show r+2 < T.n+2 by omega),
    T.old_weight h, show T.front N+1-(r+2) = T.slot N r by unfold slot; omega]

theorem terminal_free (hd : 0 < d) :
    ∃ n : ℕ, ∃ e : Op d → Fin n → ℂ, (∀ U, Iso U → Normalized (e U)) ∧
    EqOn (T.left R N 0 0) (variableEnd e) := by
  rw [T.terminal_sum R N hd]
  exact R.free (T.valid N hd le_rfl le_rfl) (T.back_val N 0 0)

end Transpose.Freeze.History
