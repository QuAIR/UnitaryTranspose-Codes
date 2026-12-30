module

public import Transpose.Paths.Route.Tile

@[expose] public section

/-! Restrict the two-step exchange identity to a fixed prior history.
The off-diagonal partial trace is zero by sandwiching the partial trace
of the swap between orthogonal first-step spectral projections. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Theory
open Compiler Matrix Finset
open scoped Kronecker ComplexOrder
variable {d : ℕ} (T : Theory d) {F : Sq T.ι} {a b : ℝ}

def following : Split (fuse T.A) := T.next.sp

def tile2 (F : Sq T.ι) (a b : ℝ) : Sq ((T.ι × Fin d) × Fin d) :=
  up (Fin d) (T.tile F a) * T.following.p b

theorem tile2_eq (F : Sq T.ι) (a b : ℝ) :
    T.tile2 F a b = T.next.tile (T.tile F a) b := rfl

def crossingTile (F : Sq T.ι) (a b : ℝ) : Sq ((T.ι × Fin d) × Fin d) :=
  up (Fin d) (T.tile F b) * swap T.ι (Fin d) * up (Fin d) (T.tile F a)

theorem crossingTile_sym (h : T.Sym F) (a b : ℝ) :
    T.next.next.Sym (T.crossingTile F a b) :=
  ((T.next.up_sym (T.tile_sym h b)).mul T.swap_sym).mul (T.next.up_sym (T.tile_sym h a))

theorem crossingTile_adj (hf : Proj F) (h : T.Sym F) (a b : ℝ) :
    (T.crossingTile F a b)ᴴ = T.crossingTile F b a := by
  rw [crossingTile,crossingTile,conjTranspose_mul,conjTranspose_mul,swap_adj,up_adj,up_adj,
    (T.tile_proj hf h a).adj, (T.tile_proj hf h b).adj, Matrix.mul_assoc]

theorem crossingTile_last (h : T.Sym F) (hab : b ≠ a) :
    last (T.crossingTile F a b) = 0 := by
  rw [crossingTile,last_right,last_left,last_swap, Matrix.mul_one,T.tile_orth h hab]

theorem tile2_joint (hf : Proj F) (h : T.Sym F) (a b : ℝ) :
    Joint (up (Fin d) T.A) (fuse T.A) (T.tile2 F a b) a b := by
  have hp : Proj (T.tile2 F a b) :=
    T.next.tile_proj (T.tile_proj hf h a) (T.tile_sym h a) b
  have h₁ : T.A * T.tile F a = a • T.tile F a := by
    rw [tile, ← Matrix.mul_assoc, ← T.natural h, Matrix.mul_assoc, T.sp.act, Matrix.mul_smul]
  have h₂ : fuse T.A * up (Fin d) (T.tile F a) =
      up (Fin d) (T.tile F a) * fuse T.A := (T.next.natural (T.tile_sym h a)).symm
  exact ⟨hp, by rw [tile2, ← Matrix.mul_assoc, ← up_mul,h₁,up_smul,Matrix.smul_mul],
    by rw [tile2, ← Matrix.mul_assoc,h₂,Matrix.mul_assoc, T.following.act,Matrix.mul_smul]⟩

private theorem compress_across {ι : Type} [Fintype ι] [DecidableEq ι]
    {H X Y S V : Sq ι} (hid : H*H=H) (hs : S*H=H*S) (hy : H*Y=Y*H)
    (he : Y*S*X = across S (X*V) a b) :
    H*Y*S*(H*X) = across S (H*X*V) a b := by
  have hp : H*Y*S*(H*X) = H*(Y*S*X) := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (H*Y) S, hs, ← Matrix.mul_assoc (H*Y) H,
      Matrix.mul_assoc H Y H, ← hy, ← Matrix.mul_assoc H H,hid]
    simp only [Matrix.mul_assoc]
  rw [hp, he, across, across, Matrix.mul_sub, Matrix.mul_smul,
    ← Matrix.mul_assoc H S,← hs, Matrix.mul_assoc S H,← Matrix.mul_assoc H X]

theorem crossingTile_eq (hf : Proj F) (h : T.Sym F) (hab : b ≠ a) :
    T.crossingTile F a b = across (swap T.ι (Fin d)) (T.tile2 F a b) a b := by
  have e : Exchange (up (Fin d) T.A) (fuse T.A) (swap T.ι (Fin d)) := T.exchange
  have he := e.adjacent_support (T.sp.liftBy (Fin d)) T.following hab
  simp only [Split.liftBy_p] at he
  have hs : swap T.ι (Fin d) * up (Fin d) (up (Fin d) F) =
      up (Fin d) (up (Fin d) F) * swap T.ι (Fin d) := swap_comm F (1 : Op d)
  have hy : up (Fin d) (up (Fin d) F) * up (Fin d) (T.sp.p b) =
      up (Fin d) (T.sp.p b) * up (Fin d) (up (Fin d) F) := by
    rw [← up_mul,← up_mul,T.natural_p h b]
  have hid : up (Fin d) (up (Fin d) F) * up (Fin d) (up (Fin d) F) =
      up (Fin d) (up (Fin d) F) := by rw [← up_mul,← up_mul,hf.idempotent]
  simp only [crossingTile,tile2,tile,up_mul]
  exact compress_across hid hs hy he

theorem crossingTile_gram (hf : Proj F) (h : T.Sym F) (hab : b ≠ a) :
    (T.crossingTile F a b)ᴴ * T.crossingTile F a b =
      (1-((b-a)⁻¹)^2) • T.tile2 F a b := by
  have e : Exchange (up (Fin d) T.A) (fuse T.A) (swap T.ι (Fin d)) := T.exchange
  rw [T.crossingTile_eq hf h hab, e.across_norm (T.tile2_joint hf h a b)]

end Transpose.Paths.Theory
