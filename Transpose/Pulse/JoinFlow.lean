module

public import Transpose.Pulse.ArrayFlow

@[expose] public section

/-! A join holds back a nonnegative surplus and spends one forward
query to grow the active column by a single cell on this route. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Pulse
open Compiler Cells Sweep Finset
variable {d i N b z : ℕ}

def gateT (r : Rules d) (i z : ℕ) (a : ℝ) : ℤ → Kernel d :=
  atTick (tick d i 0 z) (a^2 • r.mark (board d i 0 z) (i+1))

@[simp] theorem gateT_zero (r : Rules d) (i z : ℕ) : gateT r i z 0 = 0 := by simp [gateT]

theorem gate_balance (r : Rules d) (i z : ℕ) {a b x y : ℝ} (h : a^2+b^2 = x^2+y^2) :
    gateT r i z a + gateT r i z b = gateT r i z x + gateT r i z y := by
  unfold gateT
  rw [← atTick_add, ← atTick_add, ← add_smul, ← add_smul, h]

theorem carry_flow (r : Rules d) (hi : i < N) (hz : 1 ≤ z) (hd : z ≤ d)
    (u w : ℕ → ℝ) :
    Flow d 0 (finish d N b) (gateT r i z (carry d u w (z-1)))
      (gateT r i (z-1) (carry d u w (z-1))) := by
  rcases hz.eq_or_lt with h | h
  · subst z
    simp only [Nat.sub_self,carry_zero,gateT_zero]
    exact Flow.zero
  · obtain ⟨hl,hu⟩ := tick_join_range hi hz hd
    unfold gateT
    rw [tick_horizontal d i 0 hz]
    exact Flow.single ((carry_query r i h hd).scale _) (by omega)
      (by unfold finish; omega)

theorem join_flow (r : Rules d) (P : Program d N b) (hi : i < N) :
    Flow d 0 (finish d N b) (exitT r i (P.f i)) (entryT r (i+1) (P.f (i+1))) := by
  let u := P.f i
  let w := P.f (i+1)
  let C := fun z => gateT r i z (carry d u w z)
  let X := fun z => gateT r i z (out d u z)
  let Y := fun z => gateT r i z (w z)
  have hu : mass u d = 1 := P.normalized i hi.le
  have hw : mass w d = 1 := P.normalized (i+1) hi
  have hC : (∑ z ∈ Icc 1 d, (C z - C (z-1))) = 0 := by
    rw [clock_telescope]
    unfold C
    rw [carry_end P.dim hu hw, carry_zero, gateT_zero, gateT_zero, sub_zero]
  have he : entryT r (i+1) (P.f (i+1)) = ∑ z ∈ Icc 1 d, Y z := by
    apply sum_congr rfl
    intro z _
    unfold Y gateT
    rw [board_join,tick_join]
  have hf : Flow d 0 (finish d N b)
      (∑ z ∈ Icc 1 d, (X z+C z)) (∑ z ∈ Icc 1 d, (Y z+C (z-1))) := by
    apply Flow.sum
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hz
    have hh := gate_balance r i z (carry_balance hu hw (P.joined i hi) h₁ h₂)
    change X z + C z = Y z + gateT r i z (carry d u w (z-1)) at hh
    rw [hh]
    exact (Flow.idle (Y z)).add (carry_flow r hi h₁ h₂ u w)
  apply hf.cancel
  rw [he, ← add_zero (exitT r i (P.f i) - _), ← hC]
  change _ = ((∑ z ∈ Icc 1 d, X z) - _) + _
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  abel

theorem whole_flow (r : Rules d) (P : Program d N b) (hi : i ≤ N) :
    Flow d 0 (finish d N b) (entryT r 0 (P.f 0)) (exitT r i (P.f i)) := by
  induction i with
  | zero => exact array_flow r P hi
  | succ i ih =>
    exact ((ih (by omega)).chain (join_flow r P hi)).chain (array_flow r P hi)

end Transpose.Pulse
