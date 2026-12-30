module

public import Transpose.Pulse.JoinFlow
public import Transpose.Compiler.Path

@[expose] public section

/-! Completion at a rectangular boundary and the time-resolved output
available to a shorter final assembly. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Pulse
open Compiler Cells Sweep Finset
variable {d N b : ℕ}

theorem begin_stream (r : Rules d) (hd : 1 ≤ d) :
    entryT r 0 (atom d 1) = atTick 0 (r.mark (seed d) 0) := by
  unfold entryT
  rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hd⟩),tick_first,board_first]
  · simp [atom_one hd le_rfl]
  · intro x hx h
    simp [atom_one hd (mem_Icc.mp hx).1,h]

theorem end_stream (r : Rules d) (N : ℕ) (hd : 1 ≤ d) :
    exitT r N (atom d d) = atTick ((N*d+1:ℕ):ℤ) (r.mark (rect d (N+1)) (N+1)) := by
  unfold exitT
  rw [sum_eq_single_of_mem d (mem_Icc.mpr ⟨hd,le_rfl⟩),tick_last,board_end]
  · simp [atom_last hd]
  · intro x hx h
    simp [atom_last_profile (mem_Icc.mp hx).1 (mem_Icc.mp hx).2,h]

theorem reset_chain (r : Rules d) (hd : 1 ≤ d)
    (h : Chain d N (atom d 1) (atom d d)) : Feasible .reset d (N*d+1) := by
  obtain ⟨P⟩ := h.program hd le_rfl
  have hf := whole_flow r P le_rfl
  rw [P.first,P.last,begin_stream r hd,end_stream r N hd,finish,Nat.sub_self,
    Nat.add_zero] at hf
  obtain ⟨z,hz,hg⟩ := r.reset (N+1) (by omega)
  exact hf.toPath.reset r.initial z hz hg

theorem upper_reset (hr : ∀ d : ℕ, 2 ≤ d → Nonempty (Rules d)) : Upper .reset (1/2) :=
  upper_of_compiler (fun d _ hd h => reset_chain (hr d hd).some (by omega) h)

theorem out_knot_zero {j : ℕ} (hj : 1 ≤ j) (hb : j < b) (hd : b ≤ d) :
    out d (atom d b) j = 0 := by
  let u := out d (atom d b)
  have h₁ : 1 ≤ b := by omega
  have hz : mass u (b-1) = 0 := (cut _ h₁ hd).trans (atom_exit h₁ hd)
  have hm := mass_mono u (show j ≤ b-1 by omega)
  have he : mass u j = mass u (j-1) + (u j)^2 := by
    simpa only [Nat.sub_add_cancel hj] using mass_succ u (j-1)
  change u j = 0
  nlinarith [mass_nonneg u (j-1)]

def partialExit (r : Rules d) (N b : ℕ) : ℤ → Kernel d :=
  ∑ h ∈ range (d-b+1), atTick ((N*d+1+h:ℕ):ℤ)
    ((out d (atom d b) (d-h))^2 • r.mark (stop d (N+1) h) (N+1))

theorem partial_stream (r : Rules d) (N : ℕ) (hb : 1 ≤ b) (hd : b ≤ d) :
    exitT r N (atom d b) = partialExit r N b := by
  unfold exitT partialExit
  have hs : Icc b d ⊆ Icc 1 d := by
    intro j hj; exact mem_Icc.mpr ⟨hb.trans (mem_Icc.mp hj).1,(mem_Icc.mp hj).2⟩
  rw [← sum_subset hs]
  · refine sum_bij' (fun j _ => d-j) (fun h _ => d-h) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
    · intro h hh; rw [mem_range] at hh; rw [mem_Icc]; omega
    · intro j hj; rw [mem_Icc] at hj; omega
    · intro h hh; rw [mem_range] at hh; omega
    · intro j hj
      have hj' := (mem_Icc.mp hj).2
      rw [board_stop, tick_out, Nat.sub_sub_self hj', Nat.succ_mul,
        Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_sub hj']
      congr 1
      ring
  · intro j hj hj'
    simp only [mem_Icc] at hj hj'
    rw [out_knot_zero hj.1 (by omega) hd]
    simp

/-- The partial exit is a sum over heights h, each with its own clock
N*d+1+h and the prescribed probability at the corresponding vacancy d-h. -/
theorem prefix_flow (r : Rules d) (hb : 1 ≤ b) (hd : b ≤ d)
    (h : Chain d N (atom d 1) (atom d b)) :
    Flow d 0 ((N*d+1+(d-b):ℕ):ℤ)
      (atTick 0 (r.mark (seed d) 0)) (partialExit r N b) := by
  obtain ⟨P⟩ := h.program hb hd
  have hf := whole_flow r P le_rfl
  rw [P.first,P.last,begin_stream r P.dim,partial_stream r N hb hd] at hf
  exact hf

end Transpose.Pulse
