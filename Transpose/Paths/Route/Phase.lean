module

public import Transpose.Paths.Route.Moment

@[expose] public section

/-! A unit-modulus scalar coefficient of the analytical representation
has the same right rank-one character through every group element.
The central exponent is fixed by the query count, without covariance. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Compiler Matrix Finset

private theorem multiply_phase {z w : ℂ} (hz : UnitPhase z) (hw : UnitPhase w) : UnitPhase (z*w) := by
  rw [UnitPhase,star_mul,mul_assoc,← mul_assoc (star z),hz,one_mul,hw]

namespace Theory
variable {d q : ℕ} {T : Theory d}

/-- The generator of the center includes one compensating determinant
for the conjugate input. -/
def Central (T : Theory d) (q : ℕ) : Prop :=
  last T.A = ((d:ℂ) + q - 1) • (1 : Sq T.ι)

theorem central_start (d : ℕ) : (Theory.start d).Central 0 := by
  change last (originA d) = ((d:ℂ) + (0:ℕ) - 1) • (1 : Op d)
  have h : last (1 : Sq (Fin d × Fin d)) = (d:ℝ) • (1 : Op d) := by
    simpa only [up_one,Fintype.card_fin] using last_up (κ := Fin d) (1 : Op d)
  rw [originA,last_sub,h,last_ent,Nat.cast_zero,add_zero,sub_smul,one_smul,
    ← Complex.coe_smul, Complex.ofReal_natCast]

theorem Central.next (h : T.Central q) : T.next.Central (q+1) := by
  change last (fuse T.A) = ((d:ℂ) + ((q+1:ℕ):ℂ) - 1) • (1 : Sq (T.ι × Fin d))
  have hu (z : ℂ) :
      up (Fin d) (z • (1 : Sq T.ι)) = z • (1 : Sq (T.ι × Fin d)) := by
    rw [← up_one]
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases hij : i = j <;> simp [hij,Matrix.one_apply]
  unfold Central at h
  rw [fuse,last_add,last_interchange,h,hu,last_swap,Nat.cast_succ]
  module

def translate (T : Theory d) (G : Sq T.ι →ₗ[ℂ] ℂ) (U : Op d) : Sq T.ι →ₗ[ℂ] ℂ where
  toFun X := G (T.R U * X)
  map_add' := by intro X Y; rw [Matrix.mul_add, map_add]
  map_smul' := by intro z X; rw [Matrix.mul_smul,map_smul]; rfl

theorem Central.phase_at_one (h : T.Central q) (hd : 0 < d) (G : Sq T.ι →ₗ[ℂ] ℂ)
    (hu : ∀ U, Iso U → UnitPhase (G (T.R U))) :
    ∃ k : ℕ, d*k+1=d+q ∧ ∀ P : Op d, Line P →
      G (gen T.A P) = (k:ℂ)*G 1 ∧
      ∀ z : ℂ, UnitPhase z → z * G (T.R (turn P z)) = z^k * G 1 := by
  have hc : G 1 ≠ 0 := by
    rw [← T.one]
    exact (hu _ (by rw [Iso,conjTranspose_one,Matrix.one_mul])).ne
  have hw (P : Op d) (hp : Line P) (z : ℂ) (hz : UnitPhase z) :
      UnitPhase (z * G (T.R (turn P z))) := multiply_phase hz (hu _ (turn_iso hp.toProj hz))
  obtain ⟨k,_,hk⟩ := finite_pair_scalar hd (momentMatrix T.A G) (G 1) T.degree
    (fun P hp => by rw [moment_pair]; exact (T.modes hp).moment_index G (hw P hp))
  have ht := moment_trace T.A G
  unfold Central at h
  rw [hk,h,trace_smul,Matrix.trace_one,Fintype.card_fin,map_smul,smul_eq_mul,smul_eq_mul] at ht
  have he : (d:ℂ) * k + 1 = (d:ℂ) + q := by
    apply mul_right_cancel₀ hc
    linear_combination ht
  refine ⟨k,by exact_mod_cast he,?_⟩
  intro P hp
  have hn : G (gen T.A P) = (k:ℂ) * G 1 := by
    rw [← moment_pair, hk, pair_scalar_line _ hp]
  exact ⟨hn,(T.modes hp).moment_mode G (hw P hp) hc hn⟩

theorem Central.phase (h : T.Central q) (hd : 0 < d) (F : Sq T.ι →ₗ[ℂ] ℂ)
    (hu : ∀ U, Iso U → UnitPhase (F (T.R U))) :
    ∃ k : ℕ, d*k+1=d+q ∧ ∀ U P : Op d, Iso U → Line P →
      F (T.R U * gen T.A P) = (k:ℂ)*F (T.R U) ∧
      ∀ z : ℂ, UnitPhase z → z * F (T.R (U * turn P z)) = z^k * F (T.R U) := by
  obtain ⟨k,hk,_⟩ := h.phase_at_one hd F hu
  refine ⟨k,hk,?_⟩
  intro U P hv hp
  have he (V : Op d) (hw : Iso V) : UnitPhase (T.translate F U (T.R V)) := by
    change UnitPhase (F (T.R U * T.R V))
    rw [← T.mul]
    exact hu _ (hv.comp hw)
  obtain ⟨l,hl,hm⟩ := h.phase_at_one hd (T.translate F U) he
  have hkl : k = l := Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel (hk.trans hl.symm))
  subst l
  simpa only [translate, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one,T.mul] using hm P hp

end Theory
end Transpose.Paths
