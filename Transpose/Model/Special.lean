module

public import Transpose.Model.Reference
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-! Restricting the test set to determinant one makes no difference in a
fixed-slot circuit. No controlled use of an unknown gate is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Transpose
open Matrix
open scoped Kronecker
variable {d m q : ℕ} {W : Op d → Frame d m} {U : Op d}

theorem Realizes.homogeneous (h : Realizes d q m W) (z : ℂ) (U : Op d) :
    W (z • U) = z^q • W U := by
  induction h with
  | initial A _ => rw [pow_zero,one_smul]
  | @next q m n W hw A ha ih =>
    dsimp only
    rw [ih,forward,forward,kronecker_smul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_smul,Matrix.mul_smul,smul_smul,pow_succ']

theorem special_factor (hd : 0 < d) (hu : Iso U) :
    ∃ z : ℂ, star z * z = 1 ∧ ∃ V : Op d, Iso V ∧ V.det = 1 ∧ z • V = U := by
  have hh := congrArg Matrix.det (show Uᴴ * U = 1 from hu)
  rw [det_mul,det_conjTranspose,det_one] at hh
  have hn : ‖U.det‖ = 1 := by
    have he := congrArg norm hh
    rw [norm_mul,norm_star,norm_one] at he
    nlinarith [norm_nonneg U.det]
  obtain ⟨t,ht⟩ := (Complex.norm_eq_one_iff U.det).mp hn
  let z := Complex.exp (((t / (d:ℝ) : ℝ) : ℂ) * Complex.I)
  have hz : star z * z = 1 := by
    rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    simp [z,Complex.norm_exp]
  have hp : z^d = U.det := by
    have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    unfold z
    rw [←Complex.exp_natCast_mul,←ht,Complex.ofReal_div,Complex.ofReal_natCast]
    congr 1
    field_simp
  refine ⟨z,hz,star z • U,?_,?_,?_⟩
  · rw [Iso,conjTranspose_smul,star_star,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      mul_comm z,hz,one_smul]
    exact hu
  · rw [det_smul,Fintype.card_fin,←star_pow,hp,hh]
  · rw [smul_smul,mul_comm,hz,one_smul]

def ExactSU (rule : EndRule) (W : Op d → Frame d m) : Prop :=
  match rule with
  | .reset => ∃ e : Fin m → ℂ, Normalized e ∧ ∀ U : Op d, Iso U → U.det = 1 →
      ∃ z : ℂ, star z * z = 1 ∧ W U = target U (z • e)
  | .free => ∀ U : Op d, Iso U → U.det = 1 → ∃ e : Fin m → ℂ, Normalized e ∧ W U = target U e

theorem phase_shift (hw : Realizes d q m W) {z : ℂ} (hz : star z * z = 1)
    {e : Fin m → ℂ} (ha : W U = target U e) :
    ∃ c : ℂ, star c * c = 1 ∧ W (z • U) = target (z • U) (c • e) := by
  refine ⟨z^q * star z,?_,?_⟩
  · rw [star_mul,star_star,star_pow]
    calc
      _ = (star z * z)^q * (star z * z) := by rw [mul_pow];ring
      _ = _ := by rw [hz,one_pow,one_mul]
  rw [hw.homogeneous,ha]
  ext ⟨a,i⟩ j
  simp only [Matrix.smul_apply,smul_eq_mul,target,Matrix.of_apply,Pi.smul_apply]
  calc
    _ = z^q * (e a * U j i) * (star z * z) := by rw [hz,mul_one]
    _ = _ := by ring

theorem exact_special_iff (hd : 0 < d) (hw : Realizes d q m W) (rule : EndRule) :
    ExactSU rule W ↔ Exact rule W := by
  cases rule with
  | free =>
    constructor
    · intro hs U hu
      obtain ⟨z,hz,V,hv,h1,rfl⟩ := special_factor hd hu
      obtain ⟨e,he,ha⟩ := hs V hv h1
      obtain ⟨c,hc,hb⟩ := phase_shift hw hz ha
      exact ⟨c • e,he.phase hc,hb⟩
    · exact fun h U hu _ => h U hu
  | reset =>
    constructor
    · rintro ⟨e,he,h⟩
      refine ⟨e,he,fun U hu => ?_⟩
      obtain ⟨z,hz,V,hv,h1,rfl⟩ := special_factor hd hu
      obtain ⟨b,hb,ha⟩ := h V hv h1
      obtain ⟨c,hc,hg⟩ := phase_shift hw hz ha
      rw [smul_smul] at hg
      refine ⟨c*b,?_,hg⟩
      rw [star_mul,←mul_assoc,mul_assoc (star b),hc,mul_one,hb]
    · rintro ⟨e,he,h⟩
      exact ⟨e,he,fun U hu _ => h U hu⟩
end Transpose
