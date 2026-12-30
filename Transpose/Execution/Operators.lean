module

public import Transpose.Execution.Wires

@[expose] public section

/-!
# Matrices of the declared operations

The two matrix coordinates are obtained by splitting the actual selected wire
and its complement. A query acts by the supplied U on the selected wire and by
identity on the memory, including for coherent superpositions of memory values.
-/
noncomputable section
set_option autoImplicit false
namespace Transpose.Execution
open Matrix
open QuantumAlg (UnitarySequence UnitaryOperator GateModel OracleModel)

variable {d m : ℕ+}

/-- The operator is read directly from the executed library sequence. -/
def matrix (s : Sequence d m) (U : Op d) (hu : Iso U) :
    Matrix (Register d m) (Register d m) ℂ :=
  (s.toUnitary (interpret (d := d) U hu)).val.submatrix
    (coordinates d m).symm (coordinates d m).symm

theorem matrix_seq (s t : Sequence d m) (U : Op d) (hu : Iso U) :
    matrix (.seq s t) U hu = matrix t U hu * matrix s U hu := by
  unfold matrix
  rw [UnitarySequence.toUnitary_seq, Matrix.submatrix_mul_equiv]
  rfl

theorem matrix_native (A : Known d m) (U : Op d) (hu : Iso U) :
    matrix (native A) U hu = A.val := by
  change (GateModel.Application.canonical (gates d m) A).operator.val.submatrix
    (coordinates d m).symm (coordinates d m).symm = _
  rw [GateModel.Application.gateApplication_canonical_operator]
  rfl

theorem memory_eq (x y : Register d m) :
    ((call d m).embedding.splitBasis ((coordinates d m).symm x)).2 =
      ((call d m).embedding.splitBasis ((coordinates d m).symm y)).2 ↔ x.1 = y.1 := by
  constructor
  · intro h
    have h0 : (0 : Fin 2) ∈ (call d m).embedding.selectionᶜ := by
      apply Finset.mem_compl.mpr
      intro hmem
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hmem
      exact (by decide : (1 : Fin 2) ≠ 0) ha
    exact congrFun h ⟨0, h0⟩
  · intro h
    funext ⟨i, hi⟩
    have hn : i ≠ 1 := by
      intro he
      subst i
      exact Finset.mem_compl.mp hi
        (Finset.mem_map_of_mem (call d m).embedding.position (Finset.mem_univ 0))
    obtain rfl : i = 0 := by omega
    exact h

theorem matrix_query (d m : ℕ+) (U : Op d) (hu : Iso U) :
    matrix (query d m) U hu = forward m U := by
  have hr : (call d m).occurrence.operator (interpret (d := d) U hu) =
      onBasis (R := (socket d).layout.register) (single d) U hu :=
    UnitaryOperator.unitaryOperator_reindex_cancel (R := (socket d).layout.register)
      (S := (port d).register) (socket d).indexEquiv _
  ext x y
  change (call d m).operator (interpret (d := d) U hu)
    ((coordinates d m).symm x) ((coordinates d m).symm y) = _
  rw [OracleModel.Application.oracle_application_operator_entry]
  rw [hr]
  change U x.2 y.2 * _ = (1 : Op m) x.1 y.1 * U x.2 y.2
  rw [Matrix.one_apply, mul_comm]
  congr 1
  by_cases h : x.1 = y.1
  · rw [ite_eq_left ((memory_eq (d := d) (m := m) x y).mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt (memory_eq (d := d) (m := m) x y).mp h), ite_eq_right h]

end Transpose.Execution
