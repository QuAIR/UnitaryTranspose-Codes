module

public import Transpose.Paths.Partial
public import Transpose.Compiler.Sum

@[expose] public section

/-! A marked child defines a kernel by contraction with a single matrix
unit. We keep the trace in the denominator real for the Gram scalings. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Compiler Matrix Finset
open scoped Kronecker ComplexOrder
variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}

/-- Without the trace normalization. -/
def bare (R : Op d → Sq α) (P : Sq (α × Fin d)) : Kernel d :=
  fun U V => Matrix.of fun i j =>
    trace ((((R U)ᴴ * R V) ⊗ₖ Matrix.single i j (1:ℂ)) * P)

def edge (R : Op d → Sq α) (P : Sq (α × Fin d)) : Kernel d :=
  ((d:ℝ) / (trace P).re) • bare R P

omit [DecidableEq α] in
theorem edge_apply (R : Op d → Sq α) (P : Sq (α × Fin d))
    (U V : Op d) (i j : Fin d) : edge R P U V i j =
    ((d:ℝ)/(trace P).re) • trace ((((R U)ᴴ * R V) ⊗ₖ Matrix.single i j (1:ℂ)) * P) :=
  rfl

omit [DecidableEq α] in
theorem bare_apply (R : Op d → Sq α) (P : Sq (α × Fin d))
    (U V : Op d) (i j : Fin d) : bare R P U V i j =
    ∑ a, ∑ b, ((R U)ᴴ * R V) a b * P (b,j) (a,i) := by
  simp only [bare, Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, kronecker_apply, Matrix.single_apply, ite_and,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_irrel, sum_const_zero]
  simp

omit [DecidableEq α] in
theorem bare_add (R : Op d → Sq α) (P Q : Sq (α × Fin d)) :
    bare R (P+Q) = bare R P + bare R Q := by
  funext U V
  ext i j
  simp only [bare, Matrix.of_apply, Matrix.mul_add, trace_add, Pi.add_apply, Matrix.add_apply]

omit [DecidableEq α] in
theorem bare_smul (R : Op d → Sq α) (a : ℝ) (P : Sq (α × Fin d)) :
    bare R (a • P) = a • bare R P := by
  funext U V
  ext i j
  simp only [bare, Matrix.of_apply, Matrix.mul_smul, trace_smul, Pi.smul_apply, Matrix.smul_apply]

omit [DecidableEq α] in
theorem bare_sum (R : Op d → Sq α) {ι : Type} (s : Finset ι) (F : ι → Sq (α × Fin d)) :
    bare R (∑ i ∈ s, F i) = ∑ i ∈ s, bare R (F i) := by
  funext U V
  ext i j
  simp only [bare, Matrix.of_apply, Matrix.mul_sum, trace_sum, Finset.sum_apply, Matrix.sum_apply]

theorem bare_zero (R : Op d → Sq α) : bare R 0 = 0 := by
  funext U V
  ext i j
  simp [bare]

omit [DecidableEq α] in
theorem bare_up (R : Op d → Sq α) (F : Sq α) :
    bare R (up (Fin d) F) = Compiler.scalar (fun U V => trace ((R U)ᴴ * R V * F)) := by
  funext U V
  ext i j
  rw [bare_apply]
  by_cases h : i = j <;>
    simp [Compiler.scalar, Matrix.trace, Matrix.mul_apply, h, Ne.symm]

omit [DecidableEq α] in
theorem Proj.nonneg_trace {P : Sq α} (p : Proj P) : 0 ≤ trace P := by
  have h : Pᴴ * P = P := by rw [p.adj,p.idempotent]
  rw [← h]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => star_mul_self_nonneg (P j i)

omit [DecidableEq α] in
theorem Proj.real_trace {P : Sq α} (p : Proj P) : ((trace P).re:ℂ) = trace P := by
  apply Complex.conj_eq_iff_re.mp
  change star (trace P) = trace P
  rw [← Matrix.trace_conjTranspose, p.adj]

omit [DecidableEq α] in
theorem Proj.pos_trace {P : Sq α} (p : Proj P) (hn : P ≠ 0) : 0 < (trace P).re := by
  apply (Complex.pos_iff.mp _).1
  refine lt_of_le_of_ne p.nonneg_trace ?_
  intro h
  exact hn (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by
    rw [p.adj,p.idempotent,h]))

omit [DecidableEq α] in
theorem trace_of_last {κ : Type} [Fintype κ] [DecidableEq κ] {P : Sq α} {L : Sq (α × κ)} {s : ℝ}
    (hs : last L = s • P) : (trace L).re = s * (trace P).re := by
  rw [← trace_last, hs, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

end Transpose.Paths
