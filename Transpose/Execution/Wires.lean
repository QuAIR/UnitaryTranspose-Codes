module

public import QuantumAlg.Core.Base.UnitaryCircuit
public import QuantumAlg.Core.Base.Gate.Placement.Canonical
public import QuantumAlg.Core.Base.Gate.Unitary.Reindex
public import Transpose.Model.Basic

@[expose] public section

/-!
# Two wires for the fixed-order oracle model

The first wire is the whole finite memory. Only the second wire, of dimension
d, is offered to the device. Known operations act on both wires. Their tokens
carry their own matrices, while the single query token takes its meaning from
the interpretation of the device supplied at execution time.
-/
noncomputable section
set_option autoImplicit false

namespace Transpose.Execution
open Matrix
open QuantumAlg (QuantumSignature QuantumLayout GateModel OracleModel UnitaryOperator
  UnitarySequence ResourcePool)

/-- Memory has physical identity 0 and the query wire has identity 1. -/
abbrev signature (d m : ℕ+) : QuantumSignature where
  systemCount := 2
  dimension i := if i = 0 then m else d

abbrev layout (d m : ℕ+) : QuantumLayout 2 := (signature d m).canonicalPlacement.layout

/-- The manuscript writes the memory index first. -/
def coordinates (d m : ℕ+) : (layout d m).register.Index ≃ Register d m where
  toFun x := (x 0, x 1)
  invFun a i := if h : i = 0 then Fin.cast (by subst i; rfl) a.1
    else Fin.cast (by have hi : i = 1 := by omega
                      subst i; rfl) a.2
  left_inv x := by
    funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  right_inv _ := rfl

/-- Regard a square isometry as a unitary in the specified basis. -/
def onBasis {R : QuantumAlg.Register} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : R.Index ≃ ι) (A : Matrix ι ι ℂ) (ha : Iso A) : UnitaryOperator R := by
  refine ⟨A.submatrix b b, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, show A * Aᴴ = 1 from mul_eq_one_comm.mp ha,
    Matrix.submatrix_one_equiv]

/-- The known operations may be arbitrary unitaries, fixed independently of U. -/
abbrev Known (d m : ℕ+) := {A : Matrix (Register d m) (Register d m) ℂ // Iso A}

abbrev gates (d m : ℕ+) : GateModel where
  Token := Known d m
  Coordinate := Unit
  coordinateDecidableEq := inferInstance
  signature _ := signature d m
  operator A := onBasis (R := (signature d m).register) (coordinates d m) A.val A.property
  coordinate _ := ()

abbrev port (d : ℕ+) : QuantumSignature where
  systemCount := 1
  dimension _ := d

/-- No inverse, complex conjugate or controlled call is available. -/
abbrev device (d : ℕ+) : OracleModel where
  Query := Unit
  Coordinate := Unit
  coordinateDecidableEq := inferInstance
  signature _ := port d
  coordinate _ := ()

def socket (d : ℕ+) : (port d).Placement :=
  (port d).place (fun _ => 1) (fun _ _ _ => Subsingleton.elim _ _)

def single (d : ℕ+) : (socket d).layout.register.Index ≃ Fin d where
  toFun x := x 0
  invFun x _ := x
  left_inv x := by funext i; rw [Subsingleton.elim i 0]
  right_inv _ := rfl

def interpret {d : ℕ+} (U : Op d) (hu : Iso U) : (device d).Interpretation where
  operator _ := UnitaryOperator.reindex (R := (socket d).layout.register)
    (S := (port d).register) (socket d).indexEquiv
    (onBasis (R := (socket d).layout.register) (single d) U hu)

/-- The selection has one position, even when both wire dimensions coincide. -/
def call (d m : ℕ+) : OracleModel.Application (device d) (layout d m) where
  occurrence := ⟨(), socket d⟩
  embedding := {
    position := ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩
    wire_eq := fun _ => rfl }

abbrev Sequence (d m : ℕ+) := UnitarySequence (gates d m) (device d) (layout d m)

def query (d m : ℕ+) : Sequence d m := .leaf (.oracle (call d m))

def native {d m : ℕ+} (A : Known d m) : Sequence d m :=
  .leaf (.gate (GateModel.Application.canonical (gates d m) A))

end Transpose.Execution
