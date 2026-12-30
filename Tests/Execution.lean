import Results

/-!
Boundary checks for actual oracle placement and counting. These use
nonbinary wires, including the case of equal memory and data dimensions.
-/
noncomputable section
set_option autoImplicit false
open Matrix Transpose Transpose.Execution
namespace ExecutionTests

abbrev three : ℕ+ := ⟨3, by decide⟩
abbrev two : ℕ+ := ⟨2, by decide⟩

/-- A known gate at either side of the query contributes no oracle event. -/
theorem one_call (A B : Known three two) :
    let s : Sequence three two := .seq (.seq (native A) (query three two)) (native B)
    Legal s ∧ List.count (callEvent three two) s.eventTrace = 1 ∧
      ∀ (U : Op three) (hu : Iso U),
        run s U hu = B.val * (forward two U * (A.val * input three two)) := by
  refine ⟨.next (.initial A) B, ?_, ?_⟩
  · rw [← calls_eq_trace, calls_next, calls_native]
  · intro U hu
    rw [run_next, run_native]

/-- Swapping equally sized wires or controlling a query on a memory value
would give a different operator. Every diagonal block must be U. -/
theorem every_block (U : Op three) (hu : Iso U) (a b i j : Fin three) :
    matrix (query three three) U hu (a,i) (b,j) = if a = b then U i j else 0 := by
  have h (n : ℕ) (a b : Fin n) (z : ℂ) :
      (1 : Op n) a b * z = if a = b then z else 0 := by
    simp [Matrix.one_apply, ite_mul]
  rw [matrix_query]
  exact h three a b (U i j)

/-- Empty and two-wire parallel layers cost exactly zero and two slots. -/
theorem parallel_cost : Process 3 0 (parallel 0) ∧
    Process 3 2 (fun U => Matrix.of fun x y : Fin 2 → Fin 3 =>
      U (x 0) (y 0) * U (x 1) (y 1)) := by
  refine ⟨serialize 3 0, (serialize 3 2).congr ?_⟩
  intro U
  ext x y
  simp [parallel, Fin.prod_univ_two]

/-- The stopped branch keeps even off-diagonal data coherences. The active
branch receives U in the same slot. -/
theorem two_branches (U : Op 3) (hu : Iso U) (W : Matrix (Bool × Fin 3) (Fin 3) ℂ)
    (r s i j : Fin 3) :
    let V := paddedCall id 0 U * W
    (∑ a, V ((true,a),r) i * star (V ((true,a),s) j)) =
      W (true,r) i * star (W (true,s) j) ∧
    (∑ a, V ((false,a),r) i * star (V ((false,a),s) j)) =
      (U * branch W false) r i * star ((U * branch W false) s j) := by
  constructor
  · simpa [branch] using paddedCall_coherence id 0 hu W true r s i j
  · simpa using paddedCall_coherence id 0 hu W false r s i j

end ExecutionTests
