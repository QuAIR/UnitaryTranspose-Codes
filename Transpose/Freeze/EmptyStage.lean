module

public import Transpose.Freeze.Compile

@[expose] public section

/-! Boundary cases for the short sweeps. With no frozen column, the
input below the bypass is a scalar multiple of the ideal law, even at
internal zeros. At the final shape the two displayed zero columns have
different roles. Only the first is a legal mark. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Freeze
open Cells Finset
variable {d m n : ℕ}

namespace Sweep.Ready
variable {W : Sweep m} (h : W.Ready n) (P : History d m)
include h

/-- If no old marks need to be paid, the only reserved input is at m. -/
theorem empty_law (hm : 1000 ≤ m) (hd : m < d) (hp : P.n = 0) :
    W.inlet n P.available P.share m = P.share 0 ∧
      ∀ i < m, W.inlet n P.available P.share i = (1 - P.share 0) * W.input i := by
  have av (a t : ℕ) : P.available a t = 1 := by simp [History.available,active,hp]
  have s := h.stage P hm hd
  have e : W.Stage n P.available P.share 0 (tolerance m) := by
    refine ⟨s.extent,s.sparse,?_,s.exit⟩
    exact ⟨le_rfl,s.reserve.pos,by intros; simp [av],by intros; simp [av]⟩
  let C := scaleExit W.output (P.available m) P.share n
  have eq : C = 1 - P.share 0 := by
    have ht := e.defect
    rw [e.inlet_cut,av] at ht
    unfold C
    linarith
  refine ⟨by rw [Sweep.inlet,entry_last],?_⟩
  intro i hi
  have hz : (W.excess P.available C i 0).1 = 0 := by
    have hn (j : ℕ) : 0 ≤ (W.excess P.available C j 0).1 :=
      (W.excess_nonneg e.reserve e.exit.scale_pos.le j 0).1
    refine le_antisymm ?_ (hn i)
    have hu := single_le_sum (f := fun j => (W.excess P.available C j 0).1)
      (fun j _ => hn j) (mem_range.mpr hi)
    exact hu.trans (e.excess_bound.trans (by simp))
  have hr := W.entry_raw e.reserve C (P.share 0) hi
  rw [av,one_mul,hz,add_zero] at hr
  rw [← eq]
  exact hr

theorem empty_support (hm : 1000 ≤ m) (hd : m < d) (hp : P.n = 0)
    {a : ℕ} (ha : a < m) (hz : W.input a = 0) : W.inlet n P.available P.share a = 0 := by
  rw [(h.empty_law P hm hd hp).2 a ha,hz,mul_zero]

end Sweep.Ready

namespace History
variable (P : History d m) (N : ℕ)

/-- Equal active heights kill the right-hand mark, including at height zero. -/
theorem equal_height (hd : m < d) {a : ℕ} (ha : a ≤ m) :
    ¬ Legal d (P.columns N a a) (P.front N+1) ∧
    prob d (P.columns N a a) (P.front N+1) (P.front N+1) = 0 := by
  refine ⟨by simp [Legal],?_⟩
  simpa only [Nat.sub_zero,P.absent] using
    P.prob_short N hd ha le_rfl (show 0 < P.n+2 by omega)

variable (T : History d 0)

/-- At the last endpoint every strictly earlier column is nonempty and
the leftover probability is exactly the empty-column mass. -/
theorem first_empty (hd : 0 < d) (hp : ∀ i < T.n, 0 < T.h i) :
    (∀ i < T.front N, 0 < T.columns N 0 0 i) ∧ T.columns N 0 0 (T.front N) = 0 ∧
    Legal d (T.columns N 0 0) (T.front N) ∧
    prob d (T.columns N 0 0) (T.front N+1) (T.front N) = T.available 0 0 := by
  have h (i : ℕ) (hi : i < T.front N) : 0 < T.columns N 0 0 i := by
    rcases le_or_gt i N with hl|hl
    · rw [T.full N hl]
      exact hd
    rw [T.columns_old N hl hi]
    exact hp _ (by unfold front at *; omega)
  refine ⟨h,T.front_val N _ _,?_,?_⟩
  · rw [Legal,T.front_val]
    exact ⟨hd,Or.inr (h _ (by unfold front; omega))⟩
  simpa only [Nat.add_sub_cancel,T.terminal_mark hd] using
    T.prob_short N hd le_rfl le_rfl (show 1 < T.n+2 by omega)

end History
end Transpose.Freeze
