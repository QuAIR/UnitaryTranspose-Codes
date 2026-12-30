module

public import Transpose.Pulse.Cell

@[expose] public section

/-! Internal routes of a full triangular array cancel exactly, even
between arrays that overlap in physical time. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Pulse
open Compiler Cells Sweep Finset
variable {d i N b : ℕ}

theorem clock_telescope {M : Type*} [AddCommGroup M] (d : ℕ) (f : ℕ → M) :
    ∑ j ∈ Icc 1 d, (f j - f (j-1)) = f d - f 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hh : Icc 1 (d+1) = insert (d+1) (Icc 1 d) := by
      ext i; simp only [mem_insert,mem_Icc]; omega
    rw [hh,sum_insert (by simp),ih,Nat.add_sub_cancel]
    abel

def entryT (r : Rules d) (i : ℕ) (u : ℕ → ℝ) : ℤ → Kernel d :=
  ∑ x ∈ Icc 1 d, atTick (tick d i x d) ((u x)^2 • r.mark (board d i x d) i)

def exitT (r : Rules d) (i : ℕ) (u : ℕ → ℝ) : ℤ → Kernel d :=
  ∑ y ∈ Icc 1 d, atTick (tick d i 0 y) ((out d u y)^2 • r.mark (board d i 0 y) (i+1))

theorem array_flow (r : Rules d) (P : Program d N b) (hi : i ≤ N) :
    Flow d 0 (finish d N b) (entryT r i (P.f i)) (exitT r i (P.f i)) := by
  let H := horT r i (P.f i)
  let V := verT r i (P.f i)
  have hf : Flow d 0 (finish d N b)
      (∑ x ∈ Icc 1 d, ∑ y ∈ Icc 1 d, (H x y + V x y))
      (∑ x ∈ Icc 1 d, ∑ y ∈ Icc 1 d, (H x (y-1) + V (x-1) y)) :=
    Flow.sum _ fun x hx => Flow.sum _ fun y hy =>
      cell_flow r P hi (mem_Icc.mp hx).1 (mem_Icc.mp hy).1 (mem_Icc.mp hy).2
  have hh : (∑ x ∈ Icc 1 d, ∑ y ∈ Icc 1 d, (H x y-H x (y-1))) = entryT r i (P.f i) := by
    apply sum_congr rfl
    intro x hx
    rw [clock_telescope d (H x)]
    unfold H horT horK
    rw [(below_diagonal d _ (show 0 < x from (mem_Icc.mp hx).1)).1, horiz,
      entrance _ (mem_Icc.mp hx).2]
    simp
  have hv : (∑ x ∈ Icc 1 d, ∑ y ∈ Icc 1 d, (V x y-V (x-1) y)) = -exitT r i (P.f i) := by
    rw [sum_comm, exitT, ← sum_neg_distrib]
    apply sum_congr rfl
    intro y hy
    have h₀ : vert d (P.f i) d y = 0 := by
      rcases (mem_Icc.mp hy).2.eq_or_lt with h | h
      · rw [h]; exact (diagonal _ P.dim).1
      · exact (below_diagonal d _ h).2
    rw [clock_telescope d (fun x => V x y)]
    unfold V verT verK
    rw [h₀, show (0:ℝ)^2 = 0 by norm_num, zero_smul, atTick_zero, zero_sub]
    rfl
  apply hf.cancel
  rw [sub_eq_add_neg (entryT _ _ _), ← hh, ← hv, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  abel

end Transpose.Pulse
