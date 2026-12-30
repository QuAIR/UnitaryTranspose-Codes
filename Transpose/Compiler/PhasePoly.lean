module

public import Transpose.Compiler.House
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Circle

@[expose] public section

/-! A polynomial of modulus one on the unit circle has only one term.
The proof is algebraic, using a polynomial conjugate reciprocal. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Compiler
open Polynomial

theorem infinite_phases : {t : ℂ | star t * t = 1}.Infinite := by
  let f (r : ℝ) : ℂ := (1+Complex.I*r) / (1-Complex.I*r)
  have hp (r : ℝ) : 1+Complex.I*r ≠ (0:ℂ) := by
    intro h; simpa using congrArg Complex.re h
  have hm (r : ℝ) : 1-Complex.I*r ≠ (0:ℂ) := by
    intro h; simpa using congrArg Complex.re h
  have hi : Function.Injective f := by
    intro a b h
    have he := (div_eq_div_iff (hm a) (hm b)).mp h
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination he / 2
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨r,rfl⟩
  change star (f r) * f r = 1
  have he : star (f r) = (1-Complex.I*r)/(1+Complex.I*r) := by
    simp [f,sub_eq_add_neg]
  rw [he]
  simpa only [inv_div,f] using inv_mul_cancel₀ (div_ne_zero (hp r) (hm r))

theorem reciprocal (P : ℂ[X]) :
    ∃ (N : ℕ) (Q : ℂ[X]), ∀ t : ℂ, star t*t = 1 →
       Q.eval t = t^N * star (P.eval t) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨n,P,hP⟩ := hp
    obtain ⟨m,Q,hQ⟩ := hq
    refine ⟨n+m, X^m*P + X^n*Q,?_⟩
    intro t ht
    rw [eval_add, eval_mul, eval_pow, eval_X, hP t ht, eval_mul, eval_pow, eval_X,
      hQ t ht, eval_add, star_add, pow_add]
    ring
  | monomial n a =>
    refine ⟨n, C (star a),?_⟩
    intro t ht
    have hh : t^n * (star t)^n = 1 := by rw [← mul_pow, mul_comm t, ht, one_pow]
    rw [← C_mul_X_pow_eq_monomial,eval_mul,eval_C,eval_C,eval_pow,eval_X,star_mul,
      star_pow, ← mul_assoc, hh,one_mul]

theorem factor_X {P Q : ℂ[X]} {n : ℕ} (h : P * Q = X^n) :
    ∃ k : ℕ, P = C (P.eval 1) * X^k := by
  induction n generalizing P Q with
  | zero =>
    rw [pow_zero] at h
    have hu : IsUnit (P*Q) := h.symm ▸ isUnit_one
    obtain ⟨a,_,ha⟩ := Polynomial.isUnit_iff.mp (isUnit_of_mul_isUnit_left hu)
    exact ⟨0,by rw [← ha,eval_C,pow_zero,mul_one]⟩
  | succ n ih =>
    rw [pow_succ'] at h
    have hd : X ∣ P*Q := ⟨_,h⟩
    rcases Polynomial.prime_X.dvd_or_dvd hd with ⟨p,hp⟩ | ⟨q,hq⟩
    · rw [hp,mul_assoc] at h
      obtain ⟨k,hk⟩ := ih (mul_left_cancel₀ X_ne_zero h)
      refine ⟨k+1,?_⟩
      rw [hp,eval_mul,eval_X,one_mul,pow_succ']
      exact (congrArg (X * ·) hk).trans (by ring)
    · rw [hq,mul_left_comm] at h
      exact ih (mul_left_cancel₀ X_ne_zero h)

theorem uniphase (P : ℂ[X]) (h : ∀ t : ℂ, star t*t = 1 →
    star (P.eval t) * P.eval t = 1) :
    ∃ k : ℕ, P = C (P.eval 1) * X^k := by
  obtain ⟨n,Q,hQ⟩ := reciprocal P
  apply factor_X (Q := Q) (n := n)
  apply Polynomial.eq_of_infinite_eval_eq
  apply infinite_phases.mono
  intro t ht
  change (P*Q).eval t = (X^n).eval t
  rw [eval_mul,hQ t ht,eval_pow,eval_X,mul_comm (P.eval t),mul_assoc,h t ht,mul_one]

end Transpose.Compiler
