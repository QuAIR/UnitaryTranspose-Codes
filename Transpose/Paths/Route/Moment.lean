module

public import Transpose.Paths.Theory
public import Transpose.Compiler.PhasePoly

@[expose] public section

/-! A scalar functional of a representation has a single phase mode
on every rank-one subgroup when its modulus there is one. An integral
first moment on all lines forces the whole moment matrix to be scalar. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Compiler Matrix Finset Polynomial
variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}

def momentMatrix (A : Sq (α × Fin d)) (G : Sq α →ₗ[ℂ] ℂ) : Op d :=
  Matrix.of fun j i => G (Matrix.of fun a b => A (a,j) (b,i))

omit [Fintype α] [DecidableEq α] in
theorem moment_pair (A : Sq (α × Fin d)) (G : Sq α →ₗ[ℂ] ℂ) (P : Op d) :
    pair (momentMatrix A G) P = G (gen A P) := by
  have hg : gen A P = ∑ i, ∑ j, P i j • (Matrix.of fun a b => A (a,j) (b,i)) := by
    ext a b
    simp only [gen_apply, Matrix.sum_apply,Matrix.smul_apply, of_apply,smul_eq_mul]
  rw [hg]
  simp only [map_sum, map_smul, pair,momentMatrix,of_apply,smul_eq_mul]

omit [Fintype α] [DecidableEq α] in
theorem moment_trace (A : Sq (α × Fin d)) (G : Sq α →ₗ[ℂ] ℂ) :
    trace (momentMatrix A G) = G (last A) := by
  have hg : last A = ∑ i, (Matrix.of fun a b => A (a,i) (b,i)) := by
    ext a b
    simp only [last_apply, Matrix.sum_apply,of_apply]
  rw [hg,map_sum]
  rfl

theorem finite_pair_scalar (hd : 0 < d) (X : Op d) (s : ℂ) (N : ℕ)
    (h : ∀ P : Op d, Line P → ∃ k ≤ N, pair X P = (k:ℂ)*s) :
    ∃ k ≤ N, X = ((k:ℂ)*s) • (1 : Op d) := by
  have hf : {z | ∃ P, Line P ∧ pair X P = z}.Finite := by
    refine (Set.finite_range (fun i : Fin (N+1) => (i.val:ℂ) * s)).subset ?_
    rintro _ ⟨P,hP,rfl⟩
    obtain ⟨n,hn,he⟩ := h P hP
    exact ⟨⟨n,Nat.lt_succ_of_le hn⟩,he.symm⟩
  let i : Fin d := ⟨0,hd⟩
  obtain ⟨k,hk,he⟩ := h (point (Pi.single i 1)) (point_line (by simp))
  rw [pair_coord] at he
  refine ⟨k,hk,?_⟩
  ext a b
  by_cases hab : a = b
  · subst b
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,mul_one,← he]
    by_cases hai : a = i
    · rw [hai]
    exact (line_finite X hf hai).1
  rw [Matrix.smul_apply, Matrix.one_apply_ne hab,smul_zero]
  exact (line_finite X hf hab).2

theorem pair_scalar_line (z : ℂ) {P : Op d} (hp : Line P) :
    pair (z • (1 : Op d)) P = z := by
  have hh : (∑ i, P i i) = 1 := hp.unit
  simp [pair,Matrix.one_apply,mul_ite,← Finset.sum_mul,hh]

namespace Modes
variable {R : Op d → Sq α} {A : Sq (α × Fin d)} {P : Op d} {N : ℕ}
variable (m : Modes R A P N) (G : Sq α →ₗ[ℂ] ℂ)

theorem moment_eval (z : ℂ) (hz : UnitPhase z) :
    (∑ i, z^(m.k i) * G (m.amp i)) = z * G (R (turn P z)) := by
  simpa only [map_smul,map_sum,smul_eq_mul] using congrArg G (m.eval z hz).symm

include m in
theorem moment_index (hu : ∀ z, UnitPhase z → UnitPhase (z * G (R (turn P z)))) :
    ∃ k ≤ N, G (gen A P) = (k:ℂ) * G 1 := by
  have he := wave_single m.k (fun i => G (m.amp i)) N m.bound (fun z hz => by
    rw [m.moment_eval G z hz]
    exact hu z hz)
  obtain ⟨k,hk,hh⟩ := he
  refine ⟨k,hk,?_⟩
  rw [m.first, ← m.total, map_sum, map_sum]
  simpa only [map_smul,smul_eq_mul] using hh

include m in
theorem moment_mode {k : ℕ} (hu : ∀ z, UnitPhase z → UnitPhase (z * G (R (turn P z))))
    (hG : G 1 ≠ 0) (hk : G (gen A P) = (k:ℂ)*G 1) (z : ℂ) (hz : UnitPhase z) :
    z * G (R (turn P z)) = z^k * G 1 := by
  let f := wave m.k (fun i => G (m.amp i))
  have h1 : f.eval 1 = G 1 := by
    rw [show f = wave m.k (fun i => G (m.amp i)) from rfl, Paths.eval_one,
      ← map_sum,m.total]
  have h2 : (derivative f).eval 1 = (k:ℂ)*G 1 := by
    rw [show f = wave m.k (fun i => G (m.amp i)) from rfl, deriv_wave, ← hk, m.first, map_sum]
    simp only [map_smul,smul_eq_mul]
  have h3 (t : ℂ) (ht : UnitPhase t) : f.eval t = t * G (R (turn P t)) := by
    rw [show f = wave m.k (fun i => G (m.amp i)) from rfl, eval_wave,m.moment_eval G t ht]
  obtain ⟨n,hn⟩ := Compiler.uniphase f (fun t ht => by rw [h3 t ht]; exact hu t ht)
  rw [h1] at hn
  rw [hn,derivative_mul,derivative_C,derivative_pow,derivative_X] at h2
  have he : (n:ℂ) * G 1 = (k:ℂ) * G 1 := by simpa [mul_comm] using h2
  have hn' : n = k := by exact_mod_cast mul_right_cancel₀ hG he
  rw [← h3 z hz,hn,hn',eval_mul,eval_C,eval_pow,eval_X,mul_comm]

end Modes
end Transpose.Paths
