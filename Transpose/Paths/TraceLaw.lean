module

public import Transpose.Paths.Resolve

@[expose] public section

/-! A finite calculation of the partial traces after adding a cell.
No classification of irreducible representations is required. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset Filter Topology
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A : Sq (ι × κ)} {B : Sq ((ι × κ) × κ)}

theorem avoid_fin (s : Finset ℝ) : ∀ᶠ z in cofinite, z ∉ s := by
  rw [eventually_cofinite]
  simp

def flux (s : Split A) (z : ℝ) : Sq ι := 1 + last (s.res z)

def correction (a z : ℝ) : ℝ := (1-((z-a)⁻¹)^2)⁻¹

theorem correction_ok (a : ℝ) :
    ∀ᶠ z in cofinite, 1-((z-a)⁻¹)^2 ≠ 0 := by
  filter_upwards [eventually_cofinite_ne a, eventually_cofinite_ne (a+1),
    eventually_cofinite_ne (a-1)] with z h h1 h2
  have hn := sub_ne_zero.mpr h
  have hp : (z-a-1)*(z-a+1) ≠ 0 :=
    mul_ne_zero (by intro he; apply h1; linarith) (by intro he; apply h2; linarith)
  intro he
  field_simp at he
  apply hp
  linarith

theorem trace_shift (e : Exchange (up κ A) B (swap ι κ)) (s : Split A) (t : Split B)
    (a : ℝ) : ∀ᶠ z in cofinite,
    s.p a * flux t z = correction a z • (s.p a * up κ (flux s z) * s.p a) := by
  filter_upwards [avoid_fin s.support, avoid_fin t.support, correction_ok a] with z ha hb hn
  have h := congrArg last (e.compressed (s.liftBy κ) t ha hb a)
  simp only [Split.liftBy_p, Split.liftBy_res, last_left, last_right, last_smul, last_add,
    last_interchange, last_swap, Matrix.mul_one, (s.proj a).idempotent] at h
  have hh : up κ (flux s z) = 1 + up κ (last (s.res z)) := by
    rw [flux, up, add_kronecker, one_kronecker_one]
    rfl
  rw [hh, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, (s.proj a).idempotent,
    flux, Matrix.mul_add, Matrix.mul_one, correction, eq_inv_smul_iff₀ hn, sub_smul,
    one_smul, sub_eq_iff_eq_add]
  rw [add_assoc, ← h]

/-- A sector P is characterized by a scalar function on its partial trace. -/
def Law (s : Split A) (P : Sq ι) (f : ℝ → ℝ) : Prop :=
  ∀ᶠ z in cofinite, P * flux s z = f z • P

theorem Law.child {s : Split A} {P : Sq ι} {f : ℝ → ℝ}
    (law : Law s P f) (e : Exchange (up κ A) B (swap ι κ)) (t : Split B)
    (hc : up κ P * A = A * up κ P) (a : ℝ) :
    Law t (up κ P * s.p a) (fun z => correction a z * f z) := by
  unfold Law at law ⊢
  filter_upwards [law, trace_shift e s t a] with z hl ht
  have hp := congrArg (up κ) hl
  rw [up_mul,up_smul] at hp
  rw [Matrix.mul_assoc, ht, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    s.commutes a hc, Matrix.mul_assoc (s.p a) (up κ P), hp, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc (s.p a) (up κ P), s.commutes a hc, ← Matrix.mul_assoc,
    (s.proj a).idempotent, smul_smul]

end Transpose.Paths
