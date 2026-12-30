module

public import Transpose.Cells.ReadFinal
public import Transpose.Paths.Eval.Feasible

@[expose] public section

/-! Every forward-only circuit is subject to every scalar comparison.
The output conditions are kept separate. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells
open Paths Eval
variable {d q : ℕ} {V : Potential}

theorem Dual.free (dual : Dual d q V) (hd : 2 ≤ d) (h : Feasible .free d q) :
    ∃ a : Columns, Level d q a ∧ payout V d q a ≤ V (seed d) 0 := by
  obtain ⟨T,ρ,hr,hf,_⟩ := Eval.feasible hd h
  obtain ⟨D,hc,hv⟩ := hr.compare hd le_rfl dual
  obtain ⟨a,ha,he,_⟩ := D.terminal hd hc hf V hv
  exact ⟨a,ha,he⟩

theorem Dual.reset (dual : Dual d q V) (hd : 2 ≤ d) (h : Feasible .reset d q) :
    ∃ k : ℕ, 1 ≤ k ∧ d*k+1 = d+q ∧ Level d q (rect d k) ∧
      V (rect d k) k ≤ V (seed d) 0 := by
  obtain ⟨T,ρ,hr,hf,hs⟩ := Eval.feasible hd h
  obtain ⟨k,hk,hw⟩ := hs rfl
  obtain ⟨D,hc,hv⟩ := hr.compare hd le_rfl dual
  obtain ⟨a,ha,he,hu⟩ := D.terminal hd hc hf V hv
  have ht := hu k hw
  obtain ⟨hp,hg⟩ := ha.only hd ht
  rw [payout_single ha hd V ht] at he
  exact ⟨k,hp,hk,hg ▸ ha,he⟩

theorem reset_count (hd : 2 ≤ d) (h : Feasible .reset d q) :
    ∃ n : ℕ, q = n*d+1 := by
  obtain ⟨_,_,_,_,hs⟩ := Eval.feasible hd h
  obtain ⟨k,hk,_⟩ := hs rfl
  cases k with
  | zero => simp at hk; omega
  | succ n =>
    rw [Nat.mul_succ,Nat.mul_comm d n] at hk
    exact ⟨n,by omega⟩

end Transpose.Cells
