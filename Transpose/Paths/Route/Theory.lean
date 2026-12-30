module

public import Transpose.Paths.Route.Block
public import Transpose.Cells.Basic

@[expose] public section

/-! The two legal orders of additions define equivalent histories.
Their intertwiner is also the off-diagonal component of a single query. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Theory
open Compiler Matrix Finset Cells
open scoped Kronecker ComplexOrder
variable {d : ℕ} (T : Theory d) {F : Sq T.ι} {a b : ℝ}

private theorem scaled_gram {ι : Type} [Fintype ι] {X Y : Sq ι} {r : ℝ}
    (hr : r ≠ 0) (h : Xᴴ * X = r^2 • Y) :
    (r⁻¹ • X)ᴴ * (r⁻¹ • X) = Y := by
  rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, h,
    smul_smul, ← sq, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hr)]

private theorem second_column {ι : Type} [Fintype ι] [DecidableEq ι]
    {S L W : Sq ι} {δ β : ℝ} (hinv : S*S=1) (hβ : β ≠ 0) (hβ2 : β^2=1-δ^2)
    (h : S*L = δ • L + β • W) :
    S*W = β • L - δ • W := by
  have hs : β • (S*W) = L - δ • (S * L) := by
    rw [← Matrix.mul_smul, show β • W = S*L - δ • L by rw [h,add_sub_cancel_left],
      Matrix.mul_sub, ← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.mul_smul]
  apply sub_eq_zero.mp
  suffices β • (S * W - (β • L - δ • W)) = 0 from (smul_eq_zero.mp this).resolve_left hβ
  rw [smul_sub, hs, smul_sub, smul_smul β β, ← sq, hβ2,h]
  module

theorem tile_diamond (hf : Proj F) (h : T.Sym F) (hgap : 1 < b-a) :
    ∃ W : Sq ((T.ι × Fin d) × Fin d), T.next.next.Sym W ∧
      Wᴴ*W = T.tile2 F a b ∧ W*Wᴴ = T.tile2 F b a ∧ last W = 0 ∧
      swap T.ι (Fin d) * T.tile2 F a b =
        (1/(b-a)) • T.tile2 F a b + cosine (b-a) • W ∧
      swap T.ι (Fin d) * W =
        cosine (b-a) • T.tile2 F a b - (1/(b-a)) • W := by
  have hpos : 0 < b-a := by linarith
  have hab : b ≠ a := by linarith
  have hs : 0 < 1-(1/(b-a))^2 := by
    have ht := (div_lt_one hpos).mpr hgap
    have hh : 0 < 1/(b-a) := one_div_pos.mpr hpos
    nlinarith
  let β := cosine (b-a)
  have hn : β ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hβ2 : β^2 = 1-(1/(b-a))^2 := Real.sq_sqrt hs.le
  let W := β⁻¹ • T.crossingTile F a b
  have ha : swap T.ι (Fin d) * T.tile2 F a b = (1/(b-a)) • T.tile2 F a b + β • W := by
    unfold W
    rw [smul_inv_smul₀ hn, T.crossingTile_eq hf h hab, across, one_div, add_sub_cancel]
  refine ⟨W,(T.crossingTile_sym h a b).smul _,?_,?_,?_,ha,second_column swap_swap hn hβ2 ha⟩
  · apply scaled_gram hn
    rw [T.crossingTile_gram hf h hab,hβ2,one_div]
  · have he : Wᴴ = β⁻¹ • T.crossingTile F b a := by
      unfold W
      rw [conjTranspose_smul, star_trivial,T.crossingTile_adj hf h]
    have hg : (T.crossingTile F b a)ᴴ * T.crossingTile F b a = β^2 • T.tile2 F b a := by
      rw [T.crossingTile_gram hf h hab.symm,hβ2,one_div,← neg_sub b a,inv_neg,neg_sq]
    have hc := scaled_gram hn hg
    rw [← he,conjTranspose_conjTranspose] at hc
    exact hc
  · unfold W
    rw [last_smul,T.crossingTile_last h hab,smul_zero]

end Transpose.Paths.Theory
