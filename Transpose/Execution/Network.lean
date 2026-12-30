module

public import Transpose.Execution.Bridge
public import Transpose.Execution.Parallel
public import Transpose.Execution.Kraus
public import Transpose.Execution.Dummy
public import Transpose.Execution.Discard

@[expose] public section

/-!
# From local network transformations to the query ledger

The finite-system processes lower to fixed slots, and then to the actual
library sequence. In a variable-environment protocol an early stop can be
padded with further ordinary queries. Its dummy outputs stay in memory.
-/
noncomputable section
set_option autoImplicit false
namespace Transpose.Execution
open Matrix Compiler

variable {d m q : ℕ} {W : Op d → Frame d m}

/-- Collect the new memory label into one finite register. -/
def padded (stop : Fin m → Bool) (b : Fin d) (W : Op d → Frame d m)
    (U : Op d) : Frame d (Fintype.card (Register d m)) :=
  (paddedCall stop b U * W U).submatrix
    ((Fintype.equivFin (Register d m)).symm.prodCongr (Equiv.refl _)) id

/-- Exactly one query is added regardless of the recorded branch. -/
theorem padded_realizes (hw : Realizes d q m W) (stop : Fin m → Bool) (b : Fin d) :
    Realizes d (q+1) _ (padded stop b W) :=
  Process.realizes_iff.mp (((Process.fromSlots hw).seq (paddedCall_process stop b)).route
    ((Fintype.equivFin (Register d m)).symm.prodCongr (Equiv.refl _)) (Equiv.refl _))

/-- The action on the data is identity on stopped branches and U on active
branches. The hidden outcomes are summed without postselection. -/
theorem padded_data (stop : Fin m → Bool) (b : Fin d) {U : Op d} (hu : Iso U)
    (W : Op d → Frame d m) (X : Op d) :
    data (padded stop b W U) X =
      Matrix.of (fun r s => ∑ j, ∑ l, (∑ i, ((if stop i then 1 else U) * branch (W U) i) r j *
        star (((if stop i then 1 else U) * branch (W U) i) s l)) * X j l) := by
  ext r s
  simp only [data, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  let A := paddedCall stop b U * W U
  calc
    _ = ∑ ia : Register d m, A (ia,r) j * star (A (ia,s) l) := by
      apply Fintype.sum_equiv (Fintype.equivFin (Register d m)).symm
      intro a
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun i _ => paddedCall_coherence stop b hu (W U) i r s j l)

/-- A call on a fresh state after delivery preserves the complete data channel. -/
theorem stopped_data (b : Fin d) {U : Op d} (hu : Iso U) (W : Op d → Frame d m) (X : Op d) :
    data (padded (fun _ => true) b W U) X = data (W U) X := by
  rw [padded_data _ _ hu]
  simp [data, branch]

/-- This closure applies to the variable-environment task. The appended
memory may depend on U and is not required to reset. -/
theorem free_pad (hd : 0 < d) {r : ℕ} (hqr : q ≤ r) (h : Feasible .free d q) :
    Feasible .free d r := by
  induction r, hqr using Nat.le_induction with
  | base => exact h
  | succ p _ ih =>
    obtain ⟨k, V, hv, he⟩ := ih
    have hh := padded_realizes hv (fun _ => true) ⟨0,hd⟩
    refine ⟨_, _, hh, (exact_free_iff hd hh).mpr ?_⟩
    intro U hu X
    rw [stopped_data _ hu]
    exact (exact_free_iff hd hv).mp he U hu X

/-- Any process ending on the memory and data wires has a single sequence
whose oracle events and restricted matrix give its two physical projections. -/
theorem Process.toSequence {d m : ℕ+} {V : Op d → Frame d m}
    (h : Process d q V) :
    ∃ s : Sequence d m, Legal s ∧ calls s = q ∧
      ∀ U (hu : Iso U), run s U hu = V U :=
  compile (d := d) (m := m) (Process.realizes_iff.mp h)

/-- A nonempty preparation stage has enough output dimensions to store
the input in memory during every query on its fixed layout. -/
theorem preparation_width {p : ℕ} {P : Op d → Matrix (Fin m) Unit ℂ}
    (prep : Process d (p+1) P) : d ≤ m := by
  cases prep with
  | @slot _ _ _ _ k _ prev A ha =>
    have hr := iso_card ha
    have hp := iso_card (prev.iso (U := 1) (by simp [Iso]))
    simp only [Fintype.card_unit, Register, Fintype.card_prod, Fintype.card_fin] at hp hr
    exact (Nat.le_mul_of_pos_left d (Nat.pos_of_mul_pos_right hp)).trans hr

open scoped Kronecker

/-- The same compiled sequence works for every finite reference. The first
identity tests arbitrary entangled vectors. The second tests all matrices,
including mixed states, before tracing out any workspace. -/
theorem Process.toSequence_with_reference {d m : ℕ+} {V : Op d → Frame d m}
    (h : Process d q V) :
    ∃ s : Sequence d m, Legal s ∧ calls s = q ∧
      ∀ (R : Type*) [Fintype R] [DecidableEq R] (U : Op d) (hu : Iso U),
        let S := matrix s U hu ⊗ₖ (1 : Matrix R R ℂ)
        let B := input d m ⊗ₖ (1 : Matrix R R ℂ)
        let T := V U ⊗ₖ (1 : Matrix R R ℂ)
        (∀ ψ, S *ᵥ (B *ᵥ ψ) = T *ᵥ ψ) ∧
        (∀ ρ : Matrix (Fin d × R) (Fin d × R) ℂ, S * (B * ρ * Bᴴ) * Sᴴ = T * ρ * Tᴴ) := by
  obtain ⟨s, hs, hq, he⟩ := Process.toSequence (d := d) (m := m) h
  refine ⟨s, hs, hq, ?_⟩
  intro R _ _ U hu S B T
  have hst : S * B = T := by
    dsimp only [S, B, T]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← run, he U hu]
  constructor
  · intro ψ
    rw [Matrix.mulVec_mulVec, hst]
  · intro ρ
    rw [← hst, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

end Transpose.Execution
