module

public import Transpose.Paths.Residue
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-! Exact interpolation of finite Fourier expressions on a rank-one
phase subgroup. A scalar polynomial of unit modulus has a single mode. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Polynomial Finset

def UnitPhase (z : ℂ) := star z * z = 1

theorem UnitPhase.ne {z : ℂ} (hz : UnitPhase z) : z ≠ 0 := by
  intro h
  simp [UnitPhase,h] at hz

theorem phase_infinite : {z | UnitPhase z}.Infinite := by
  let f : ℝ → ℂ := fun t => ((t:ℂ)+Complex.I)/(t-Complex.I)
  have hm (t : ℝ) : (t:ℂ)-Complex.I ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp at hh
  have hp (t : ℝ) : (t:ℂ)+Complex.I ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp at hh
  have hf : Function.Injective f := by
    intro a b h
    have he := (div_eq_div_iff (hm a) (hm b)).mp h
    apply Complex.ofReal_injective
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((a:ℂ)-b)*(2*Complex.I) = 0 by linear_combination -he)).resolve_right
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  refine (Set.infinite_range_of_injective hf).mono ?_
  rintro _ ⟨t,rfl⟩
  change star (f t) * f t = 1
  simp only [f, Complex.star_def, map_div₀, map_add, map_sub, Complex.conj_ofReal,
    Complex.conj_I, sub_neg_eq_add, ← sub_eq_add_neg]
  field_simp [hm t, hp t]

theorem poly_ext_phase {p q : ℂ[X]} (h : ∀ z, UnitPhase z → p.eval z = q.eval z) : p = q :=
  p.eq_of_infinite_eval_eq q (phase_infinite.mono fun z hz => h z hz)

variable {α : Type} [Fintype α]

def wave (k : α → ℕ) (f : α → ℂ) : ℂ[X] := ∑ i, C (f i) * X ^ k i

theorem eval_wave (k : α → ℕ) (f : α → ℂ) (z : ℂ) :
    (wave k f).eval z = ∑ i, z ^ k i * f i := by
  simp [wave,eval_finsetSum,mul_comm (G := ℂ)]

theorem eval_one (k : α → ℕ) (f : α → ℂ) :
    (wave k f).eval 1 = ∑ i, f i := by simp [eval_wave]

theorem deriv_wave (k : α → ℕ) (f : α → ℂ) :
    (derivative (wave k f)).eval 1 = ∑ i, (k i:ℂ)*f i := by
  rw [wave, map_sum, eval_finsetSum]
  apply sum_congr rfl
  intro i _
  simp [derivative_X_pow, mul_comm (G := ℂ)]

theorem wave_first (k : α → ℕ) (f g : α → ℂ)
    (h : ∀ z, UnitPhase z → (∑ i, z ^ k i * f i) = ∑ i, z ^ k i * g i) :
    (∑ i, (k i:ℂ)*f i) = ∑ i, (k i:ℂ)*g i := by
  have he : wave k f = wave k g := by
    apply poly_ext_phase
    simpa only [eval_wave] using h
  rw [← deriv_wave, he, deriv_wave]

theorem wave_single (k : α → ℕ) (f : α → ℂ) (N : ℕ) (hn : ∀ i, k i ≤ N)
    (hu : ∀ z, UnitPhase z → UnitPhase (∑ i, z^(k i) * f i)) :
    ∃ n ≤ N, (∑ i, (k i:ℂ) * f i) = (n:ℂ) * ∑ i, f i := by
  let g := wave (fun i => N-k i) (fun i => star (f i))
  have he : wave k f * g = X^N := by
    apply poly_ext_phase
    intro z hz
    have hr : g.eval z = z^N * star (∑ i, z^(k i)*f i) := by
      unfold g
      rw [eval_wave, star_sum, Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      have h1 : z^(k i) * star (z^(k i)) = 1 := by
        rw [star_pow, ← mul_pow, mul_comm z, show star z * z = 1 from hz, one_pow]
      rw [star_mul, mul_comm (star (f i)), ← mul_assoc, ← pow_sub_mul_pow z (hn i),
        mul_assoc (z^(N-k i)), h1, mul_one]
    rw [eval_mul,hr,eval_wave,eval_pow,eval_X, mul_comm, mul_assoc, hu z hz, mul_one]
  obtain ⟨n,hl,ha⟩ := (dvd_prime_pow prime_X N).mp (show wave k f ∣ X^N from ⟨g,he.symm⟩)
  obtain ⟨u,hu'⟩ := ha.symm
  obtain ⟨c,_,hc⟩ := (Polynomial.isUnit_iff.mp u.isUnit)
  have hq : wave k f = C c * X^n := by rw [hc,mul_comm,hu']
  refine ⟨n,hl,?_⟩
  rw [← deriv_wave, ← eval_one k, hq]
  simp [derivative_X_pow,mul_comm (G := ℂ)]

end Transpose.Paths
