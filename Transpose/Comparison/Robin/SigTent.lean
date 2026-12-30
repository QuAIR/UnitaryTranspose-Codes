module

public import Transpose.Comparison.Robin.SigIncrease
public import Transpose.Comparison.Robin.Local

@[expose] public section

/-! The parameter-shifted pressure dominates the local changes prescribed
by any pointwise strict lower bound on its first variation. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig
open Filter
open scoped Topology

theorem adequate (n : ℕ) (r : Marks) (j : ℕ) (hj : j ≤ n)
    (v : ℝ → ℝ) (hv : ∀ x, v x < 4*q (r j) x) :
    (hills n r).Adequate (fun t => h n (Weak.shift r j t)) v := by
  refine ⟨?_,fun s => pressure_local r hj (hv s)⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact fun x => (pressure_rise r hj ht x).le

end Transpose.Robin.Sig
