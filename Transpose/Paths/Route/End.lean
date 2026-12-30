module

public import Transpose.Paths.Route.Basic

@[expose] public section

/-! Completeness of the child projections yields a scalar kernel on the
logical register. The environment is the vectorization of R(U)F. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Compiler Matrix Finset
open scoped Kronecker ComplexOrder
variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}
variable {R : Op d → Sq α} {F : Sq α} {B : ℕ → Sq (α × Fin d)} {r : ℕ → ℝ}
variable {I : Finset ℕ}

def terminal (R : Op d → Sq α) (F : Sq α) : Kernel d :=
  ((trace F).re)⁻¹ • bare R (up (Fin d) F)

theorem weighted_edge (R : Op d → Sq α) {P : Sq (α × Fin d)} {a : ℝ}
    (hF : Proj F) (hn : F ≠ 0) (hp : Proj P) (hs : last P = ((d:ℝ)*a) • F) :
    a • edge R P = ((trace F).re)⁻¹ • bare R P := by
  by_cases hz : P = 0
  · rw [hz,edge,bare_zero,smul_zero,smul_zero,smul_zero]
  have hf := (hF.pos_trace hn).ne'
  have hb := (hp.pos_trace hz).ne'
  have he : a * ((d:ℝ)/(trace P).re) = ((trace F).re)⁻¹ := by
    rw [← mul_div_assoc, div_eq_iff hb, inv_mul_eq_div, eq_div_iff hf, trace_of_last hs]
    ring
  rw [edge, smul_smul, he]

theorem terminal_resolution (R : Op d → Sq α) (hF : Proj F) (hn : F ≠ 0)
    (hB : ∀ i ∈ I, Proj (B i)) (hs : ∀ i ∈ I, last (B i) = ((d:ℝ)*r i) • F)
    (hres : ∑ i ∈ I, B i = up (Fin d) F) :
    (∑ i ∈ I, r i • edge R (B i)) = terminal R F := by
  rw [terminal, ← hres, bare_sum, Finset.smul_sum]
  exact sum_congr rfl fun i hi => weighted_edge R hF hn (hB i hi) (hs i hi)

theorem terminal_up (_hd : 0 < d) (R : Op d → Sq α) (hF : Proj F) (hn : F ≠ 0) :
    edge R (up (Fin d) F) = terminal R F := by
  have hp : Proj (up (Fin d) F) :=
    ⟨by rw [up_adj,hF.adj], by rw [← up_mul,hF.idempotent]⟩
  have hs : last (up (Fin d) F) = ((d:ℝ)*1) • F := by simp
  simpa only [one_smul, terminal] using weighted_edge R hF hn hp hs

omit [DecidableEq α] in
theorem terminal_gram (R : Op d → Sq α) (hF : Proj F) (U V : Op d) :
    terminal R F U V =
      (((trace F).re)⁻¹ • trace ((R U * F)ᴴ * (R V * F))) • (1 : Op d) := by
  have he : trace ((R U * F)ᴴ * (R V * F)) = trace ((R U)ᴴ * R V * F) := by
    rw [conjTranspose_mul, hF.adj, ← Matrix.mul_assoc, trace_mul_cycle,
      ← Matrix.mul_assoc F F, hF.idempotent, Matrix.mul_assoc, trace_mul_comm]
  rw [terminal, bare_up, he]
  simp only [Pi.smul_apply, Compiler.scalar, smul_assoc]

def routeEnv (R : Op d → Sq α) (F : Sq α) (U : Op d) (i : Fin (Fintype.card (α × α))) : ℂ :=
  let x := (Fintype.equivFin (α × α)).symm i
  (Real.sqrt (trace F).re)⁻¹ • (R U * F) x.2 x.1

omit [DecidableEq α] in
theorem routeEnv_gram (R : Op d → Sq α) (hF : Proj F) (U V : Op d) :
    (∑ i, star (routeEnv R F U i) * routeEnv R F V i) =
    ((trace F).re)⁻¹ • trace ((R U * F)ᴴ * (R V * F)) := by
  have hn := (Complex.nonneg_iff.mp hF.nonneg_trace).1
  let c := (Real.sqrt (trace F).re)⁻¹
  have he : c*c = ((trace F).re)⁻¹ := by
    rw [← sq, show c = (Real.sqrt (trace F).re)⁻¹ from rfl, inv_pow, Real.sq_sqrt hn]
  let f : α × α → ℂ := fun x => star ((R U * F) x.2 x.1) * ((R V * F) x.2 x.1)
  have hf : trace ((R U * F)ᴴ * (R V * F)) = ∑ x, f x := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [hf, Finset.smul_sum]
  apply Fintype.sum_equiv (Fintype.equivFin (α × α)).symm
  intro i
  simp only [routeEnv, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [he]

theorem routeEnv_norm (hR : ∀ U, Iso U → Iso (R U)) (hF : Proj F) (hn : F ≠ 0)
    (U : Op d) (hu : Iso U) : Normalized (routeEnv R F U) := by
  have hr := hR U hu
  unfold Iso at hr
  rw [Normalized, routeEnv_gram R hF, conjTranspose_mul, hF.adj, ← Matrix.mul_assoc,
    Matrix.mul_assoc F, hr, Matrix.mul_one, hF.idempotent, Complex.real_smul, Complex.ofReal_inv,
    ← hF.real_trace, Complex.ofReal_re, inv_mul_cancel₀ (by exact_mod_cast (hF.pos_trace hn).ne')]

theorem route_free (_hd : 0 < d) (hR : ∀ U, Iso U → Iso (R U)) (hF : Proj F) (hn : F ≠ 0)
    (hB : ∀ i ∈ I, Proj (B i)) (hs : ∀ i ∈ I, last (B i) = ((d:ℝ)*r i) • F)
    (hres : ∑ i ∈ I, B i = up (Fin d) F) :
    ∃ n : ℕ, ∃ e : Op d → Fin n → ℂ, (∀ U, Iso U → Normalized (e U)) ∧
      EqOn (∑ i ∈ I, r i • edge R (B i)) (variableEnd e) := by
  refine ⟨_,routeEnv R F,routeEnv_norm hR hF hn,?_⟩
  rw [terminal_resolution R hF hn hB hs hres]
  intro U V _ _
  rw [terminal_gram R hF, variableEnd, Compiler.scalar, routeEnv_gram R hF]

theorem route_reset (hd : 0 < d) {z : Op d → ℂ}
    (hF : Proj F) (hn : F ≠ 0) (hz : ∀ U, Iso U → R U * F = z U • F) :
    EqOn (edge R (up (Fin d) F)) (phase z) := by
  rw [terminal_up hd R hF hn]
  intro U V hu hv
  rw [terminal_gram R hF, hz U hu, hz V hv, conjTranspose_smul, hF.adj, Matrix.smul_mul,
    Matrix.mul_smul, hF.idempotent, trace_smul, trace_smul, Complex.real_smul,
    Complex.ofReal_inv, hF.real_trace, phase, Compiler.scalar]
  congr 1
  have ht : trace F ≠ 0 := by rw [← hF.real_trace]; exact_mod_cast (hF.pos_trace hn).ne'
  simp only [smul_eq_mul]
  field_simp

end Transpose.Paths
