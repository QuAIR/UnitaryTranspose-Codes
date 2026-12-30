module

public import Transpose.Execution.Wires

@[expose] public section

/-!
# Counting occurrences of the forward oracle

Only the device coordinate is counted. Native operations are still present
in the event trace. They cannot incur or cancel a query.
-/
noncomputable section
set_option autoImplicit false
namespace Transpose.Execution
open QuantumAlg (UnitarySequence ResourcePool)

variable {d m : ℕ+}

def callEvent (d m : ℕ+) :
    QuantumAlg.Resource.Event (.quantum (gates d m) (device d)) := .oracle ()

/-- Read the declared coordinate from the sequence's own resource pool. -/
def calls (s : Sequence d m) : ℕ :=
  ResourcePool.count (callEvent d m) s.eventCost

theorem calls_eq_trace (s : Sequence d m) :
    calls s = List.count (callEvent d m) s.eventTrace := by
  unfold calls
  rw [← UnitarySequence.ofList_eventTrace_eq_eventCost, ResourcePool.count_ofList]

theorem calls_seq (s t : Sequence d m) :
    calls (.seq s t) = calls s + calls t := by
  rw [calls_eq_trace, calls_eq_trace, calls_eq_trace]
  change List.count _ (s.eventTrace ++ t.eventTrace) = _
  exact List.count_append

theorem calls_query (d m : ℕ+) : calls (query d m) = 1 := by
  rw [calls_eq_trace]
  change List.count (callEvent d m) [callEvent d m] = 1
  simp

theorem calls_native (A : Known d m) : calls (native A) = 0 := by
  rw [calls_eq_trace]
  change List.count (callEvent d m) [.gate ()] = 0
  simp [callEvent]

/-- Fixed causal order. Each additional slot contributes exactly one query,
followed by a single arbitrary known unitary on the entire layout. -/
inductive Legal : Sequence d m → Prop where
  | initial (A : Known d m) : Legal (native A)
  | next {s : Sequence d m} (prev : Legal s) (A : Known d m) :
      Legal (.seq (.seq s (query d m)) (native A))

theorem calls_next (s : Sequence d m) (A : Known d m) :
    calls (.seq (.seq s (query d m)) (native A)) = calls s + 1 := by
  rw [calls_seq, calls_seq, calls_query, calls_native, Nat.add_zero]

end Transpose.Execution
