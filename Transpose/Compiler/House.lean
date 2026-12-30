module

public import Transpose.Compiler.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Finite-dimensional isometry extension for arbitrary index sets. Each
rank-one unitary increases the dimension of a common fixed subspace. -/
noncomputable section
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
namespace Transpose.Compiler
variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem inner_mv {α : Type} [Fintype α] (M : Matrix ι α ℂ) (x : α → ℂ) (y : ι → ℂ) :
    star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y) := by
  rw [dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]

omit [DecidableEq ι] in
theorem iso_mv {α : Type} [Fintype α] [DecidableEq α] {M : Matrix ι α ℂ}
    (h : Iso M) (x y : α → ℂ) :
    star (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = star x ⬝ᵥ y := by
  rw [inner_mv, mulVec_mulVec, show Mᴴ*M=1 from h, one_mulVec]

omit [DecidableEq ι] in
theorem outer_square (w : ι → ℂ) : vecMulVec w (star w) * vecMulVec w (star w) =
    (star w ⬝ᵥ w) • vecMulVec w (star w) := by
  rw [Matrix.vecMulVec_mul_vecMulVec]
  ext i j
  simp [vecMulVec_apply, mul_left_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem outer_adj (w : ι → ℂ) : (vecMulVec w (star w))ᴴ = vecMulVec w (star w) := by
  ext i j
  simp [vecMulVec_apply, star_mul]

omit [DecidableEq ι] in
theorem outer_mv (w z : ι → ℂ) : vecMulVec w (star w) *ᵥ z = (star w ⬝ᵥ z) • w := by
  rw [Matrix.vecMulVec_mulVec]
  funext i
  exact mul_comm _ _

def house (w : ι → ℂ) (a : ℂ) : Matrix ι ι ℂ :=
  1 - a⁻¹ • vecMulVec w (star w)

theorem house_iso {w : ι → ℂ} {a : ℂ} (ha : a ≠ 0)
    (he : star w ⬝ᵥ w = a + star a) : Iso (house w a) := by
  have hb : star a ≠ 0 := by simpa
  have hc : (star a)⁻¹ * (a⁻¹ * (a + star a)) = (star a)⁻¹ + a⁻¹ := by field_simp
  unfold Iso house
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, outer_adj, star_inv₀,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, outer_square, he, smul_smul a⁻¹, smul_smul, hc, add_smul]
  abel

theorem house_mv (w z : ι → ℂ) (a : ℂ) :
    house w a *ᵥ z = z - (a⁻¹ * (star w ⬝ᵥ z)) • w := by
  rw [house, sub_mulVec, one_mulVec, smul_mulVec, outer_mv, smul_smul]

theorem align {x y : ι → ℂ} (he : star x ⬝ᵥ x = star y ⬝ᵥ y) (hne : x ≠ y) :
    ∃ M : Matrix ι ι ℂ, Iso M ∧ M *ᵥ x = y ∧
      (∀ z : ι → ℂ, star x ⬝ᵥ z = star y ⬝ᵥ z → M *ᵥ z = z) ∧
      star x ⬝ᵥ y ≠ star y ⬝ᵥ y := by
  let w := x-y
  let a := star w ⬝ᵥ x
  have h : star w ⬝ᵥ w = a + star a := by
    change star (x-y) ⬝ᵥ (x-y) = star (x-y) ⬝ᵥ x + star (star (x-y) ⬝ᵥ x)
    rw [← Matrix.star_dotProduct x (x-y), star_sub, sub_dotProduct,
      dotProduct_sub, dotProduct_sub, sub_dotProduct, he]
    abel
  have ha : a ≠ 0 := by
    intro hh
    have hz : w = 0 := dotProduct_star_self_eq_zero.mp (by rw [h,hh,star_zero,add_zero])
    exact hne (sub_eq_zero.mp hz)
  refine ⟨house w a, house_iso ha h, ?_, ?_, ?_⟩
  · rw [house_mv, show star w ⬝ᵥ x = a from rfl, inv_mul_cancel₀ ha, one_smul]
    exact sub_sub_cancel x y
  · intro z hz
    have hs : star w ⬝ᵥ z = 0 := by
      rw [show w = x-y from rfl, star_sub, sub_dotProduct, hz, sub_self]
    rw [house_mv, hs, mul_zero, zero_smul, sub_zero]
  · intro hxy
    have h' : star y ⬝ᵥ x = star y ⬝ᵥ y := by
      rw [Matrix.star_dotProduct y x, hxy, ← Matrix.star_dotProduct y y]
    apply ha
    change star (x-y) ⬝ᵥ x = 0
    rw [star_sub, sub_dotProduct, h', he, sub_self]

def fixedPairs (x y : κ → ι → ℂ) : Submodule ℂ (ι → ℂ) where
  carrier := {z | ∀ i, star (x i) ⬝ᵥ z = star (y i) ⬝ᵥ z}
  add_mem' := by
    intro a b ha hb i
    rw [dotProduct_add, dotProduct_add, ha i, hb i]
  zero_mem' := by intro i; rw [dotProduct_zero, dotProduct_zero]
  smul_mem' := by
    intro c z hz i
    rw [dotProduct_smul, dotProduct_smul, hz i]

theorem transport_unitary (x y : κ → ι → ℂ)
    (h : ∀ i j, star (x i) ⬝ᵥ x j = star (y i) ⬝ᵥ y j) :
    ∃ M : Matrix ι ι ℂ, Iso M ∧ ∀ i, M *ᵥ x i = y i := by
  classical
  let r (M : Matrix ι ι ℂ) := fixedPairs (fun i => M *ᵥ x i) y
  let P (k : ℕ) := ∃ M : Matrix ι ι ℂ, Iso M ∧ Module.finrank ℂ (r M) = k
  have hone : Iso (1 : Matrix ι ι ℂ) := by simp [Iso]
  have hh : P (Module.finrank ℂ (r 1)) := ⟨1,hone,rfl⟩
  obtain ⟨M,hM,hmax⟩ := Nat.findGreatest_spec (r 1).finrank_le hh
  refine ⟨M,hM,?_⟩
  intro i
  by_contra hne
  obtain ⟨U,hU,hu,hf,hn⟩ := align ((iso_mv hM _ _).trans (h i i)) hne
  have hg : r M < r (U*M) := by
    refine lt_of_le_not_ge ?_ ?_
    · intro z hz j
      have hfix := hf z (hz i)
      change star ((U*M) *ᵥ x j) ⬝ᵥ z = star (y j) ⬝ᵥ z
      rw [← mulVec_mulVec, ← hfix, iso_mv hU, hfix]
      exact hz j
    · intro he
      apply hn
      have hm : y i ∈ r (U*M) := by
        intro j
        change star ((U*M) *ᵥ x j) ⬝ᵥ y i = star (y j) ⬝ᵥ y i
        rw [← mulVec_mulVec, ← hu, iso_mv hU, iso_mv hM, h, hu]
      exact he hm i
  have hl := Submodule.finrank_lt_finrank_of_lt hg
  have hh' : P (Module.finrank ℂ (r (U*M))) := ⟨U*M,hU.comp hM,rfl⟩
  rw [hmax] at hl
  exact (Nat.le_findGreatest (r (U*M)).finrank_le hh').not_gt hl

end Transpose.Compiler
