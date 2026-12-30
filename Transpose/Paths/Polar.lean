module

public import Transpose.Compiler.House
public import Transpose.Paths.Residue

@[expose] public section

/-! Rank-one tests distinguish all entries of a matrix. If their outputs
are confined to a finite set the matrix is scalar. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset Compiler
open scoped ComplexOrder
variable {κ : Type} [Fintype κ] [DecidableEq κ]

structure Line (P : Sq κ) : Prop extends Proj P where
  unit : trace P = 1

def point (w : κ → ℂ) : Sq κ := (star w ⬝ᵥ w)⁻¹ • vecMulVec w (star w)

omit [DecidableEq κ] in
theorem point_line {w : κ → ℂ} (hw : w ≠ 0) : Line (point w) := by
  have hn : star w ⬝ᵥ w ≠ 0 := fun h => hw (dotProduct_star_self_eq_zero.mp h)
  have hs : star (star w ⬝ᵥ w) = star w ⬝ᵥ w := by rw [← Matrix.star_dotProduct w w]
  have ht : trace (vecMulVec w (star w)) = star w ⬝ᵥ w := by
    simp [trace, dotProduct, vecMulVec_apply,mul_comm]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [point,conjTranspose_smul,star_inv₀,hs,outer_adj]
  · rw [point, Matrix.smul_mul, Matrix.mul_smul, outer_square, inv_smul_smul₀ hn]
  · rw [point, Matrix.trace_smul,ht,smul_eq_mul,inv_mul_cancel₀ hn]

def pair (X P : Sq κ) : ℂ := ∑ i, ∑ j, P i j * X j i

def lineVec (i j : κ) (z : ℂ) : κ → ℂ :=
  Pi.single i 1 + Pi.single j z

omit [Fintype κ] in
theorem lineVec_ne {i j : κ} (h : i ≠ j) (z : ℂ) : lineVec i j z ≠ 0 := by
  intro he
  have := congrFun he i
  simp [lineVec,h] at this

theorem lineVec_norm {i j : κ} (h : i ≠ j) (z : ℂ) :
    star (lineVec i j z) ⬝ᵥ lineVec i j z = 1+star z*z := by
  simp [lineVec,star_add,dotProduct,add_mul,mul_add,Finset.sum_add_distrib,
    Pi.single_apply,h,Ne.symm h,ite_mul,mul_ite]

theorem pairing_line (X : Sq κ) {i j : κ} (h : i ≠ j) (z : ℂ) :
    pair X (point (lineVec i j z)) =
    (1+star z*z)⁻¹ * (X i i + star z * X j i + z * X i j + (z*star z)*X j j) := by
  have hv : ∀ a, lineVec i j z a = (if a = i then 1 else 0) + (if a = j then z else 0) :=
    fun a => by simp [lineVec,Pi.single_apply]
  simp only [pair,point,lineVec_norm h, Matrix.smul_apply,smul_eq_mul, vecMulVec_apply,
    Pi.star_apply, hv, star_add,apply_ite (fun a : ℂ => star a),star_one,star_zero]
  simp [add_mul,mul_add,Finset.sum_add_distrib,ite_mul,mul_ite]
  ring

theorem const_finite {f : ℂ → ℂ} (hc : Continuous f) (hf : (Set.range f).Finite) (x y : ℂ) :
    f x = f y := by
  let _ : DiscreteTopology (Set.range f) := hf.isDiscrete.to_subtype
  have hs := (isPreconnected_range hc.rangeFactorization).subsingleton
  exact congrArg Subtype.val (hs (Set.mem_range_self x) (Set.mem_range_self y))

theorem line_finite (X : Sq κ) (hf : {z | ∃ P, Line P ∧ pair X P = z}.Finite)
    {i j : κ} (h : i ≠ j) : X i i = X j j ∧ X i j = 0 := by
  have hn (z : ℂ) : 1 + star z*z ≠ 0 := by
    rw [← lineVec_norm h]
    exact fun hh => (lineVec_ne h z) (dotProduct_star_self_eq_zero.mp hh)
  let f := fun z : ℂ => pair X (point (lineVec i j z))
  have hc : Continuous f := by
    unfold f
    simp_rw [pairing_line X h]
    fun_prop (disch := exact hn _)
  have hh : (Set.range f).Finite := hf.subset (by
    rintro _ ⟨z,rfl⟩
    exact ⟨_,point_line (lineVec_ne h z),rfl⟩)
  have eq (z : ℂ) : X i i + star z * X j i + z * X i j + z*star z*X j j =
      (1+star z*z)*X i i := by
    have he := const_finite hc hh z 0
    simp only [f,pairing_line X h] at he
    simp only [star_zero,mul_zero,zero_mul,add_zero,inv_one,one_mul] at he
    rw [← div_eq_inv_mul, div_eq_iff (hn z), mul_comm (X i i)] at he
    exact he
  have h1 := eq 1
  have h2 := eq (-1)
  have h3 := eq Complex.I
  simp only [star_neg,star_one,neg_mul,one_mul,mul_neg,neg_neg,mul_one] at h1 h2
  simp only [Complex.star_def,Complex.conj_I,neg_mul,mul_neg,Complex.I_mul_I,neg_neg,one_mul] at h3
  have h4 : X i i = X j j := by linear_combination -(h1 + h2) / 2
  refine ⟨h4,?_⟩
  have h5 : Complex.I * (X i j - X j i) = 0 := by linear_combination h3 + h4
  have h6 := (mul_eq_zero.mp h5).resolve_left Complex.I_ne_zero
  linear_combination (h1 + h4 + h6)/2

theorem pair_coord (X : Sq κ) (i : κ) :
    pair X (point (Pi.single i 1)) = X i i := by
  simp [pair,point,dotProduct,Pi.single_apply,vecMulVec_apply,ite_mul,mul_ite]

theorem pair_separates (X : Sq κ) (h : ∀ P, Line P → pair X P = 0) : X = 0 := by
  have hf : {z | ∃ P, Line P ∧ pair X P = z}.Finite := by
    apply (Set.finite_singleton (0:ℂ)).subset
    rintro _ ⟨P,hP,rfl⟩
    exact h P hP
  ext i j
  rw [Matrix.zero_apply]
  by_cases he : i = j
  · subst j
    rw [← pair_coord X i]
    exact h _ (point_line (by simp))
  exact (line_finite X hf he).2

end Transpose.Paths
