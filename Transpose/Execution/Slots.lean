module

public import Transpose.Execution.Operators
public import Transpose.Execution.Ledger
public import Transpose.Execution.Padding
public import Transpose.Model.Channel

@[expose] public section

/-!
# The slot model and fixed-layout sequences

A library sequence and its event ledger have a common source. Restrict its
matrix to the input subspace with memory initialized in basis state zero.
Everything is compared as a matrix, without quotienting phases or testing
only basis probabilities.
-/
noncomputable section
set_option autoImplicit false
namespace Transpose.Execution
open Matrix Compiler

variable {d m : ℕ+} {q : ℕ}

/-- Initialize only the memory. The data is supplied by the caller. -/
def input (d m : ℕ+) : Frame d m := env d (basisEnv ⟨0, m.property⟩)

theorem input_iso (d m : ℕ+) : Iso (input d m) :=
  env_iso d (norm_basisEnv _)

/-- The complete isometry from logical input to memory and data. -/
def run (s : Sequence d m) (U : Op d) (hu : Iso U) : Frame d m :=
  matrix s U hu * input d m

theorem run_native (A : Known d m) (U : Op d) (hu : Iso U) :
    run (native A) U hu = A.val * input d m := by
  rw [run, matrix_native]

theorem run_next (s : Sequence d m) (A : Known d m) (U : Op d) (hu : Iso U) :
    run (.seq (.seq s (query d m)) (native A)) U hu =
      A.val * (forward m U * run s U hu) := by
  rw [run, matrix_seq, matrix_seq, matrix_query, matrix_native, run,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- Read back any legal sequence as a circuit of the paper, with the exact
number of queries reported by the library on that same sequence. -/
theorem Legal.realizes {s : Sequence d m} (hs : Legal s) :
    ∃ W : Op d → Frame d m, Realizes d (calls s) m W ∧
      ∀ U (hu : Iso U), run s U hu = W U := by
  induction hs with
  | initial A =>
    refine ⟨fun _ => A.val * input d m, ?_, run_native A⟩
    rw [calls_native]
    exact .initial _ (A.property.comp (input_iso d m))
  | next _ A ih =>
    obtain ⟨W, hw, he⟩ := ih
    refine ⟨fun U => A.val * (forward m U * W U), ?_, ?_⟩
    · rw [calls_next]
      exact .next hw A.val A.property
    · intro U hu
      rw [run_next, he U hu]

/-- Construct a single sequence on any fixed layout large enough for the
final memory. The intermediate equalities retain all columns of the frame. -/
theorem compile_padded {n : ℕ} {W : Op d → Frame d n}
    (hw : Realizes d q n W) (hn : n ≤ m) :
    ∃ s : Sequence d m, Legal s ∧ calls s = q ∧
      ∀ U (hu : Iso U), run s U hu = widen d (emb hn) * W U := by
  induction hw with
  | initial A ha =>
    obtain ⟨G, hg, he⟩ := extend (input_iso d m) ((widen_iso d (emb_iso hn)).comp ha)
    let B : Known d m := ⟨G, hg⟩
    exact ⟨native B, .initial B, calls_native B, fun U hu => (run_native B U hu).trans he⟩
  | next prev A ha ih =>
    have hp := (memory_le d.property ha).trans hn
    obtain ⟨s, hs, hq, he⟩ := ih hp
    obtain ⟨G, hg, hgA⟩ := padded_gate ha hp hn
    let B : Known d m := ⟨G, hg⟩
    refine ⟨_, .next hs B, (calls_next s B).trans (congrArg Nat.succ hq), ?_⟩
    intro U hu
    rw [run_next, he U hu, ← Matrix.mul_assoc (forward _ _), widen_forward,
      Matrix.mul_assoc (widen _ _), ← Matrix.mul_assoc B.val, show B.val = G from rfl,
      hgA, Matrix.mul_assoc]

/-- The fixed layout can use exactly the final memory dimension, without
any extra query. Only unitary inputs belong to the oracle's domain. -/
theorem compile {W : Op d → Frame d m} (hw : Realizes d q m W) :
    ∃ s : Sequence d m, Legal s ∧ calls s = q ∧
      ∀ U (hu : Iso U), run s U hu = W U := by
  obtain ⟨s, hs, hq, he⟩ := compile_padded (d := d) (m := m) hw (le_refl _)
  refine ⟨s, hs, hq, fun U hu => ?_⟩
  rw [he U hu, widen_self, Matrix.one_mul]

end Transpose.Execution
