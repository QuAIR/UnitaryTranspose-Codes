module

public import Transpose.Execution.Slots
public import Transpose.Model.Reference

@[expose] public section

/-!
# The same attainable query counts in the library and in the slot model

The reset test uses the zero memory state, up to a device-dependent phase.
The other test compares the reduced data channel on every matrix. In each
test the sequence is fixed before the device is supplied.
-/
noncomputable section
set_option autoImplicit false
namespace Transpose.Execution
open Matrix Compiler

variable {d m : ℕ+} {q : ℕ}

/-- The terminal requirements on the actual sequence. -/
def Output (rule : EndRule) (s : Sequence d m) : Prop :=
  match rule with
  | .reset => ∀ U (hu : Iso U), ∃ z : ℂ, star z * z = 1 ∧
      run s U hu = target U (z • basisEnv ⟨0, m.property⟩)
  | .free => ∀ U (hu : Iso U), ∀ X, data (run s U hu) X = Uᵀ * X * bar U

/-- This predicate quantifies over finite memories and the fixed-order
sublanguage of actual Lean-QuantumAlg sequences. -/
def Available (rule : EndRule) (d : ℕ+) (q : ℕ) : Prop :=
  ∃ (m : ℕ+) (s : Sequence d m), Legal s ∧ calls s = q ∧ Output rule s

/-- Channel equality forces one common environment for all input vectors. -/
theorem output_free_iff (s : Sequence d m) :
    Output .free s ↔ ∀ U (hu : Iso U),
      ∃ e : Fin m → ℂ, Normalized e ∧ run s U hu = target U e := by
  constructor
  · intro h U hu
    exact choi_target ⟨0,m.property⟩ (data_iff.mp (h U hu))
  · intro h U hu
    obtain ⟨e, he, hv⟩ := h U hu
    rw [hv]
    exact data_iff.mpr (target_choi he U)

/-- Read back an implementation before applying any arbitrary-circuit bound. -/
theorem Available.toFeasible {rule : EndRule} (h : Available rule d q) : Feasible rule d q := by
  obtain ⟨m, s, hs, rfl, ho⟩ := h
  obtain ⟨W, hw, he⟩ := hs.realizes
  refine ⟨m, W, hw, ?_⟩
  cases rule with
  | reset =>
    refine ⟨_, norm_basisEnv ⟨0, m.property⟩, fun U hu => ?_⟩
    rw [← he U hu]
    exact ho U hu
  | free =>
    intro U hu
    rw [← he U hu]
    exact (output_free_iff s).mp ho U hu

/-- Compile any feasible count, including any calls made before the logical
input is touched. The fixed state in the reset criterion is moved to zero
by a known final unitary. -/
theorem of_feasible {rule : EndRule} (h : Feasible rule d q) : Available rule d q := by
  cases rule with
  | reset =>
    obtain ⟨m, hm, W, hw, ho⟩ := (feasible_reset_iff d.property).mp h
    obtain ⟨s, hs, hq, he⟩ := compile (d := d) (m := ⟨m, hm⟩) hw
    refine ⟨⟨m,hm⟩, s, hs, hq, fun U hu => ?_⟩
    rw [he U hu]
    exact ho U hu
  | free =>
    obtain ⟨m, W, hw, ho⟩ := (feasible_free_iff d.property).mp h
    have hm := memory_nonempty d.property hw
    obtain ⟨s, hs, hq, he⟩ := compile (d := d) (m := ⟨m, hm⟩) hw
    refine ⟨⟨m,hm⟩, s, hs, hq, fun U hu => ?_⟩
    rw [he U hu]
    exact ho U hu

/-- No loss or gain of feasible counts in either direction. -/
theorem feasible_iff (rule : EndRule) {d q : ℕ} (hd : 0 < d) :
    Available rule ⟨d,hd⟩ q ↔ Feasible rule d q :=
  ⟨Available.toFeasible, of_feasible (d := ⟨d,hd⟩)⟩

theorem feasible_counts (rule : EndRule) {d : ℕ} (hd : 0 < d) :
    {q | Available rule ⟨d,hd⟩ q} = {q | Feasible rule d q} :=
  Set.ext (fun _ => feasible_iff rule hd)

end Transpose.Execution
