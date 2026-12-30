module

public import Transpose.Comparison.Robin.SigPressure
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! The critical points are finite. A product of positive denominators
converts stationarity into a polynomial equation with constant term one. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig
open Real Finset

theorem q_scaled (a z : ℝ) :
    4 * q a z * (1 + exp (-a/2) * exp (z/2))^2 = 2 * exp (-a/2) * exp (z/2) := by
  have e : exp ((a-z)/2) = (exp (-a/2) * exp (z/2))⁻¹ := by
    rw [← Real.exp_add,← Real.exp_neg]
    congr 1
    ring
  rw [q,p,e]
  field_simp
  ring

theorem rational_slope (r : Marks) (I : Finset ℕ) :
    ∃ f g : Polynomial ℝ, f.eval 0 = 1 ∧ g.eval 0 = 1 ∧
      ∀ z, f.eval (exp (z/2)) = (1-4*∑ i ∈ I, q (r i) z)*g.eval (exp (z/2)) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨1,1,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨f,g,hf,hg,h⟩ := ih
    let w : Polynomial ℝ := Polynomial.C (exp (-r i/2)) * Polynomial.X
    let d := (1+w)^2
    refine ⟨f*d-2*w*g,g*d,?_,?_,?_⟩
    · simp [d,w,hf]
    · simp [d,w,hg]
    intro z
    simp only [d,w,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one,Polynomial.eval_pow,
      Polynomial.eval_ofNat,h z,Finset.sum_insert hi]
    linarith only [congrArg (fun v => v * g.eval (exp (z/2))) (q_scaled (r i) z)]

theorem slope_finite (n : ℕ) (r : Marks) : {z | slope n r z = 0}.Finite := by
  obtain ⟨f,g,hf,_,h⟩ := rational_slope r (Finset.range (n+1))
  have hn : f ≠ 0 := by
    intro he
    simp [he] at hf
  have hi : Function.Injective (fun z : ℝ => exp (z/2)) := by
    intro a b hab
    have := Real.exp_injective hab
    linarith
  refine ((Polynomial.finite_setOfPred_isRoot hn).preimage hi.injOn).subset ?_
  intro z (hz : slope n r z = 0)
  change f.eval (exp (z/2)) = 0
  rw [h]
  unfold slope at hz
  rw [hz,zero_mul]

theorem maxima_finite (n : ℕ) (r : Marks) : {z | IsLocalMax (h n r) z}.Finite :=
  (slope_finite n r).subset fun _ h => slope_zero h

theorem minima_finite (n : ℕ) (r : Marks) : {z | IsLocalMin (h n r) z}.Finite :=
  (slope_finite n r).subset fun z (h : IsLocalMin _ z) => h.hasDerivAt_eq_zero (h_has n r z)

end Transpose.Robin.Sig
