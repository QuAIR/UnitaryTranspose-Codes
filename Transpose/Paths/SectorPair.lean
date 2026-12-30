module

public import Transpose.Paths.SectorEq
public import Transpose.Paths.SectorSingle
public import Transpose.Paths.Route.Theory

@[expose] public section

/-! Exchange of two legal orders, simultaneously as a change of
history and as a physical step using one forward call. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Sector
open Matrix Cells Compiler
variable {d i j : ℕ} {T : Theory d} (p : Sector T)

theorem two_eq (hi : Legal d p.h i) (hne : j ≠ i) :
    (p.child hi).cell j = T.tile2 p.P (ct p.h i) (ct p.h j) := by
  change T.next.tile (p.cell i) (ct (grow p.h i) j) = _
  rw [ct_ne _ hne]
  rfl

theorem diamond (hij : i < j) (hi : Legal d p.h i) (hj : Legal d p.h j) :
    ((p.child hi).child (hj.stays hij.ne')).Same ((p.child hj).child (hi.stays hij.ne)) := by
  obtain ⟨W,hw,hl,hr,_⟩ := T.tile_diamond p.proj p.inv (p.v.gap hj hij)
  refine ⟨grow_comm _ i j,W,hw,?_,?_⟩
  · exact hl.trans (p.two_eq hi hij.ne').symm
  · exact hr.trans (p.two_eq hj hij.ne).symm

theorem pair (hij : i < j) (hi : Legal d p.h i) (hj : Legal d p.h j) (x y : ℝ) :
    Step (x^2 • p.mark i + y^2 • p.mark j)
      ((cosine (gap p.h i j)*x - (1/gap p.h i j)*y)^2 • (p.child hj).mark i +
       ((1/gap p.h i j)*x + cosine (gap p.h i j)*y)^2 • (p.child hi).mark j) := by
  obtain ⟨W,_,hl,hr,hz,ha,hb⟩ := T.tile_diamond p.proj p.inv (p.v.gap hj hij)
  obtain ⟨s,hs,hsi⟩ := (p.child hi).cell_pos (hj.stays hij.ne')
  obtain ⟨t,ht,htj⟩ := (p.child hj).cell_pos (hi.stays hij.ne)
  have ht₁ := p.two_eq hi hij.ne'
  have ht₂ := p.two_eq hj hij.ne
  have hL : Proj (T.tile2 p.P (ct p.h i) (ct p.h j)) := ht₁ ▸ (p.child hi).cell_proj j
  have hp : up (Fin d) (p.cell i) * T.tile2 p.P (ct p.h i) (ct p.h j) =
      T.tile2 p.P (ct p.h i) (ct p.h j) := (p.child hi).val_absorb (ct p.h j)
  have hq : up (Fin d) (p.cell j) * T.tile2 p.P (ct p.h j) (ct p.h i) =
      T.tile2 p.P (ct p.h j) (ct p.h i) := (p.child hj).val_absorb (ct p.h i)
  have h₁ : last (T.tile2 p.P (ct p.h i) (ct p.h j)) = s • p.cell i :=
    (congrArg last ht₁.symm).trans hsi
  have h₂ : last (T.tile2 p.P (ct p.h j) (ct p.h i)) = t • p.cell j :=
    (congrArg last ht₂.symm).trans htj
  unfold mark
  rw [ht₁,ht₂]
  exact route_pair (R := T.R) (p.cell_proj i) (p.cell_proj j) (p.cell_orth hij.ne)
    (fun U hu => (p.val_inv _ U hu).symm) hL hp hq h₁ h₂ hs.ne' ht.ne' hl hr hz ha hb x y

end Transpose.Paths.Sector
