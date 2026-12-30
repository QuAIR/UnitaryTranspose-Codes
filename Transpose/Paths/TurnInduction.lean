module

public import Transpose.Paths.Theory

@[expose] public section

/-! Rank-one phases generate the unitary group. A fixed-subspace
argument avoids diagonalizing non-Hermitian matrices. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Compiler
open scoped ComplexOrder
variable {d : ℕ}

theorem turn_align {x y : Fin d → ℂ} (he : star x ⬝ᵥ x = star y ⬝ᵥ y) (hne : x ≠ y) :
    ∃ P : Op d, ∃ z : ℂ, Line P ∧ UnitPhase z ∧ turn P z *ᵥ x = y ∧
      (∀ v : Fin d → ℂ, star x ⬝ᵥ v = star y ⬝ᵥ v → turn P z *ᵥ v = v) ∧
      star x ⬝ᵥ y ≠ star y ⬝ᵥ y := by
  let w := x-y
  let a := star w ⬝ᵥ x
  have hw : w ≠ 0 := sub_ne_zero.mpr hne
  have hn : star w ⬝ᵥ w ≠ 0 := fun h => hw (dotProduct_star_self_eq_zero.mp h)
  have h : star w ⬝ᵥ w = a + star a := by
    change star (x-y) ⬝ᵥ (x-y) = star (x-y) ⬝ᵥ x + star (star (x-y) ⬝ᵥ x)
    rw [← Matrix.star_dotProduct x (x-y), star_sub, sub_dotProduct,
      dotProduct_sub, dotProduct_sub, sub_dotProduct, he]
    abel
  have ha : a ≠ 0 := by
    intro hh
    exact hn (by rw [h,hh,star_zero,add_zero])
  have ha' : star a ≠ 0 := by simpa
  let z := -star a / a
  have hz : UnitPhase z := by
    simp only [UnitPhase,z,star_div₀,star_neg,star_star]
    field_simp
  have hh : turn (point w) z = house w a := by
    have hp : (z-1) * (star w ⬝ᵥ w)⁻¹ = -a⁻¹ := by
      have hm := h ▸ hn
      rw [show z = -star a / a from rfl, h]
      field_simp
      ring
    rw [turn,sub_add_eq_add_sub,add_sub_assoc,
      show z • point w - point w = (z-1) • point w by rw [sub_smul,one_smul],point,smul_smul,hp,
      neg_smul,← sub_eq_add_neg,house]
  refine ⟨point w,z,point_line hw,hz,?_,?_,?_⟩
  · rw [hh, house_mv, show star w ⬝ᵥ x = a from rfl, inv_mul_cancel₀ ha, one_smul]
    exact sub_sub_cancel x y
  · intro v hv
    have hs : star w ⬝ᵥ v = 0 := by
      rw [show w = x-y from rfl, star_sub, sub_dotProduct, hv, sub_self]
    rw [hh,house_mv, hs, mul_zero, zero_smul, sub_zero]
  · intro hxy
    have h' : star y ⬝ᵥ x = star y ⬝ᵥ y := by
      rw [Matrix.star_dotProduct y x, hxy, ← Matrix.star_dotProduct y y]
    apply ha
    change star (x-y) ⬝ᵥ x = 0
    rw [star_sub, sub_dotProduct, h', he, sub_self]

theorem turn_induction (G : Op d → Prop)
    (g₁ : G 1) (gs : ∀ {P z U}, Line P → UnitPhase z → Iso U → G U → G (turn P z * U))
    {V : Op d} (hv : Iso V) : G V := by
  classical
  let r (M : Op d) := fixedPairs (fun x => M *ᵥ x) (fun x => V *ᵥ x)
  let H (k : ℕ) := ∃ M : Op d, Iso M ∧ G M ∧ Module.finrank ℂ (r M) = k
  have hone : Iso (1 : Op d) := by simp [Iso]
  have hh : H (Module.finrank ℂ (r 1)) := ⟨1,hone,g₁,rfl⟩
  obtain ⟨M,hM,gM,hmax⟩ := Nat.findGreatest_spec (r 1).finrank_le hh
  suffices M = V by rwa [← this]
  apply Matrix.ext_of_mulVec_single
  intro i
  by_contra hne
  let x : Fin d → ℂ := Pi.single i 1
  obtain ⟨P,z,hP,hz,hu,hf,hn⟩ := turn_align
    ((iso_mv hM x x).trans (iso_mv hv x x).symm) hne
  have hU := turn_iso hP.toProj hz
  have hg : r M < r (turn P z*M) := by
    refine lt_of_le_not_ge ?_ ?_
    · intro w hw j
      have hfix := hf w (hw x)
      change star ((turn P z*M) *ᵥ j) ⬝ᵥ w = star (V *ᵥ j) ⬝ᵥ w
      rw [← mulVec_mulVec, ← hfix, iso_mv hU, hfix]
      exact hw j
    · intro he
      apply hn
      have hm : V *ᵥ x ∈ r (turn P z*M) := by
        intro j
        change star ((turn P z*M) *ᵥ j) ⬝ᵥ V *ᵥ x = star (V *ᵥ j) ⬝ᵥ V *ᵥ x
        rw [← mulVec_mulVec, ← hu, iso_mv hU, iso_mv hM, hu, iso_mv hv]
      exact he hm x
  have hl := Submodule.finrank_lt_finrank_of_lt hg
  have hh' : H (Module.finrank ℂ (r (turn P z*M))) :=
    ⟨turn P z*M,hU.comp hM,gs hP hz hM gM,rfl⟩
  rw [hmax] at hl
  exact (Nat.le_findGreatest (r (turn P z*M)).finrank_le hh').not_gt hl

end Transpose.Paths
