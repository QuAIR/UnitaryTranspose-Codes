module

public import Transpose.Paths.Route.Step
public import Transpose.Paths.Theory

@[expose] public section

/-! The kernel of a marked edge is unchanged when the history is
transported along an intertwiner. This works even across ambient spaces,
via the earlier rectangular form of the contraction identity. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Theory
open Compiler Matrix Finset
open scoped Kronecker


variable {d : ℕ} (T : Theory d) {F G D : Sq T.ι}

def tile (F : Sq T.ι) (a : ℝ) : Sq (T.ι × Fin d) :=
  up (Fin d) F * T.sp.p a

theorem tile_sym (h : T.Sym F) (a : ℝ) : T.next.Sym (T.tile F a) :=
  (T.up_sym h).mul (T.p_sym a)

theorem tile_proj (hf : Proj F) (h : T.Sym F) (a : ℝ) : Proj (T.tile F a) := by
  have hp : Proj (up (Fin d) F) :=
    ⟨by rw [up_adj,hf.adj], by rw [← up_mul,hf.idempotent]⟩
  exact hp.product (T.sp.proj a) (T.natural_p h a)

theorem tile_orth (h : T.Sym F) {a b : ℝ} (hab : a ≠ b) :
    T.tile F a * T.tile F b = 0 := by
  rw [tile,tile, Matrix.mul_assoc, ← Matrix.mul_assoc (T.sp.p a),
    ← T.natural_p h a, Matrix.mul_assoc, T.sp.orth hab, Matrix.mul_zero, Matrix.mul_zero]

theorem tile_lift (hf : Proj F) (a : ℝ) : up (Fin d) F * T.tile F a = T.tile F a := by
  rw [tile, ← Matrix.mul_assoc, ← up_mul,hf.idempotent]

theorem tile_extend (hd : T.Sym D) (hf : Dᴴ*D=F) (hg : D*Dᴴ=G) (a : ℝ) :
    ∃ E : Sq (T.ι × Fin d), T.next.Sym E ∧ Eᴴ*E = T.tile F a ∧ E*Eᴴ = T.tile G a := by
  refine ⟨T.tile D a,T.tile_sym hd a,?_,?_⟩
  · unfold tile
    rw [conjTranspose_mul, (T.sp.proj a).adj, up_adj, ← T.natural_p hd.star a,
      Matrix.mul_assoc, ← Matrix.mul_assoc (T.sp.p a), ← T.natural_p hd a,
      Matrix.mul_assoc (up (Fin d) D), (T.sp.proj a).idempotent,
      ← Matrix.mul_assoc, ← up_mul,hf]
  · unfold tile
    rw [conjTranspose_mul, (T.sp.proj a).adj, up_adj, Matrix.mul_assoc,
      ← Matrix.mul_assoc (T.sp.p a), (T.sp.proj a).idempotent,
      ← T.natural_p hd.star a, ← Matrix.mul_assoc, ← up_mul,hg]

theorem tile_congr (hd : T.Sym D) (hf : Dᴴ*D=F) (hg : D*Dᴴ=G) (a : ℝ) :
    EqOn (edge T.R (T.tile F a)) (edge T.R (T.tile G a)) := by
  let M := up (Fin d) D * T.sp.p a
  have h₁ : up (Fin d) Dᴴ * M = T.tile F a := by
    rw [tile, ← hf, up_mul, Matrix.mul_assoc]
  have h₂ : M * up (Fin d) Dᴴ = T.tile G a := by
    unfold M
    rw [Matrix.mul_assoc, ← T.natural_p hd.star a, ← Matrix.mul_assoc, ← up_mul,hg]
    rfl
  have htr : trace (T.tile F a) = trace (T.tile G a) := by
    rw [← h₁, ← h₂, trace_mul_comm]
  have he (U V : Op d) (hu : Iso U) (hv : Iso V) :
      (T.R U)ᴴ * T.R V * Dᴴ = Dᴴ * ((T.R U)ᴴ * T.R V) := by
    have huv : Iso Uᴴ := by rw [Iso,conjTranspose_conjTranspose,iso_reverse hu]
    rw [← T.adj, ← T.mul, hd.star _ (huv.comp hv)]
  have hb := bare_move he M
  change EqOn (bare T.R (up (Fin d) Dᴴ * M)) (bare T.R (M * up (Fin d) Dᴴ)) at hb
  rw [h₁,h₂] at hb
  intro U V hu hv
  simp only [edge, Pi.smul_apply, htr, hb U V hu hv]

end Transpose.Paths.Theory
