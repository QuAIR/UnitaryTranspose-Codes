module

public import Transpose.Execution.Routing

@[expose] public section

/-!
# Padding a stopped classical branch

The first component indexes the retained branch. A fresh d-level system
is initialized in basis state b. On a stopped branch two known swaps put
that system through the device and restore the data. On every other branch
the device acts on the data. There is one unconditional call in either case.
-/
noncomputable section
set_option autoImplicit false
namespace Transpose.Execution
open Matrix
open scoped Kronecker

variable {I X : Type} {d q : ℕ}

/-- Memory (branch, fresh register), then the data wire. -/
abbrev WithDummy (I : Type) (d : ℕ) := (I × Fin d) × Fin d

/-- A known permutation controlled only by the retained classical record. -/
def exchange (d : ℕ) (stop : I → Bool) : Equiv.Perm (WithDummy I d) where
  toFun x := if stop x.1.1 then ((x.1.1,x.2),x.1.2) else x
  invFun x := if stop x.1.1 then ((x.1.1,x.2),x.1.2) else x
  left_inv := by
    rintro ⟨⟨i,a⟩,r⟩
    cases h : stop i <;> simp [h]
  right_inv := by
    rintro ⟨⟨i,a⟩,r⟩
    cases h : stop i <;> simp [h]

def insertDummy (b : Fin d) (x : I × Fin d) : WithDummy I d := ((x.1,b),x.2)

variable [DecidableEq I]

/-- Restrict the routed operator to a fresh initialized ancilla. -/
def paddedCall (stop : I → Bool) (b : Fin d) (U : Op d) :
    Matrix (WithDummy I d) (I × Fin d) ℂ :=
  ((1 : Matrix (I × Fin d) (I × Fin d) ℂ) ⊗ₖ U).submatrix
    (exchange d stop) ((exchange d stop) ∘ insertDummy b)

theorem insertDummy_iso [Fintype I] (b : Fin d) :
    Iso ((1 : Matrix (WithDummy I d) (WithDummy I d) ℂ).submatrix
      (Equiv.refl _) (insertDummy b)) := by
  rw [Iso, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_one, Matrix.one_mul]
  ext ⟨i,r⟩ ⟨j,s⟩
  simp [Matrix.one_apply, insertDummy]

theorem paddedCall_process [Fintype I] (stop : I → Bool) (b : Fin d) :
    Process d 1 (paddedCall stop b) := by
  have h := ((Process.wire d (I × Fin d)).route (exchange d stop) (exchange d stop))
  apply ((Process.known _ (insertDummy_iso b)).seq h).congr
  intro U
  rw [Matrix.mul_submatrix_one (Equiv.refl _)]
  rfl

/-- Only the diagonal blocks in the recorded classical branch can occur. -/
theorem paddedCall_entry (stop : I → Bool) (b : Fin d) (U : Op d)
    (i j : I) (a r s : Fin d) :
    paddedCall stop b U ((i,a),r) (j,s) =
      if i = j then (if stop i then U else 1) a b * (if stop i then 1 else U) r s
      else 0 := by
  by_cases e : i = j
  · subst j
    cases h : stop i <;>
      simp [paddedCall, exchange, insertDummy, Matrix.one_apply, h, mul_comm]
  · cases h : stop i <;> cases k : stop j <;>
      simp [paddedCall, exchange, insertDummy, h, k, e]

/-- Extract a retained branch of an arbitrary matrix of input amplitudes. -/
def branch (W : Matrix (I × Fin d) X ℂ) (i : I) : Matrix (Fin d) X ℂ :=
  W.submatrix (Prod.mk i) id

theorem paddedCall_mul [Fintype I] (stop : I → Bool) (b : Fin d) (U : Op d)
    (W : Matrix (I × Fin d) X ℂ) (i : I) (a r : Fin d) (x : X) :
    (paddedCall stop b U * W) ((i,a),r) x =
      (if stop i then U else 1) a b * ((if stop i then 1 else U) * branch W i) r x := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, paddedCall_entry, branch,
    ite_mul, Finset.sum_ite_irrel, Finset.mul_sum, mul_assoc]

/-- Forgetting the fresh register gives the desired data action on each
classical branch. The equality holds for every input coherence, including
off-diagonal ones. A stopped branch incurs no change on the data wire. -/
theorem paddedCall_coherence [Fintype I] (stop : I → Bool) (b : Fin d) {U : Op d}
    (hu : Iso U) (W : Matrix (I × Fin d) X ℂ) (i : I) (r s : Fin d) (x y : X) :
    (∑ a, (paddedCall stop b U * W) ((i,a),r) x *
      star ((paddedCall stop b U * W) ((i,a),s) y)) =
    ((if stop i then 1 else U) * branch W i) r x *
      star (((if stop i then 1 else U) * branch W i) s y) := by
  let D := if stop i then U else 1
  have hD : Iso D := by unfold D; split; exact hu; simp [Iso]
  have hb : ∑ a, star (D a b) * D a b = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun (show Dᴴ * D = 1 from hD) b) b
  conv_rhs => rw [← one_mul (_ * _), ← hb, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [paddedCall_mul, paddedCall_mul, star_mul]
  unfold D
  ring

end Transpose.Execution
