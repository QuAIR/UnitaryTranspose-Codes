module

public import Transpose.Paths.ReadValue
public import Transpose.Paths.SectorPair
public import Transpose.Paths.Eval.Positive

@[expose] public section

/-! Two successive cells, extended by zero for every illegal choice.
This allows summation on a common finite index set at a fixed time. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Sector
open Matrix Finset Cells Eval
variable {d q i j : ℕ} {T : Theory d} (p : Sector T)

def two (i j : ℕ) : JointMat T := T.tile2 p.P (ct p.h i) (ct (grow p.h i) j)

theorem two_child (hi : Legal d p.h i) (j : ℕ) :
    p.two i j = (p.child hi).cell j := rfl

theorem two_step (i j : ℕ) :
    Joint (up (Fin d) T.A) (fuse T.A) (p.two i j) (ct p.h i) (ct (grow p.h i) j) :=
  T.tile2_joint p.proj p.inv _ _

theorem two_proj (i j : ℕ) : Proj (p.two i j) := (p.two_step i j).toProj

theorem two_ok (hp : Centered T p.P) (i j : ℕ) : Compatible₂ T (p.two i j) := by
  intro X hx
  have ha : up (Fin d) (up (Fin d) X) * T.following.p (ct (grow p.h i) j) =
      T.following.p (ct (grow p.h i) j) * up (Fin d) (up (Fin d) X) :=
    T.next.natural_p (T.up_sym hx) _
  have hb := p.centered_cell hp i X hx
  change up (Fin d) (up (Fin d) X) * (up (Fin d) (p.cell i) *
    T.following.p (ct (grow p.h i) j)) =
    up (Fin d) (p.cell i) * T.following.p (ct (grow p.h i) j) * up (Fin d) (up (Fin d) X)
  rw [← Matrix.mul_assoc, ← up_mul,hb,up_mul,Matrix.mul_assoc,ha,← Matrix.mul_assoc]

theorem two_orth (h : i ≠ j) : p.two i j * p.two j i = 0 :=
  sep T.exchange.hermA (p.two_proj i j) (p.two_step i j).first (p.two_step j i).first
    (p.v.ct_mono.injective.ne h)

theorem two_zero (hi : ¬ Legal d p.h i) (j : ℕ) : p.two i j = 0 := by
  change up (Fin d) (p.cell i) * _ = _
  rw [p.cell_zero hi,up_zero,Matrix.zero_mul]

theorem two_zero' (hi : Legal d p.h i) (hj : ¬ Legal d (grow p.h i) j) : p.two i j = 0 :=
  (p.child hi).cell_zero hj

theorem two_total (l : Level d q p.h) (i : ℕ) :
    ∑ j ∈ range (q+3), p.two i j = up (Fin d) (p.cell i) := by
  by_cases hi : Legal d p.h i
  · exact (p.child hi).exhaustion (l.child hi).width
  · rw [p.cell_zero hi,up_zero]
    exact sum_eq_zero fun j _ => p.two_zero hi j

theorem two_relation (h : i ≠ j) :
    swap T.ι (Fin d) * p.two i j - p.two j i * swap T.ι (Fin d) =
    (gap p.h i j)⁻¹ • (p.two i j + p.two j i) := by
  have hab := p.v.ct_mono.injective.ne h
  have ht := T.crossingTile_adj p.proj p.inv (ct p.h j) (ct p.h i)
  rw [T.crossingTile_eq p.proj p.inv hab,T.crossingTile_eq p.proj p.inv hab.symm,
    across,across,conjTranspose_sub,conjTranspose_mul,conjTranspose_smul,star_trivial,
    swap_adj,(T.tile2_joint p.proj p.inv _ _).adj,← neg_sub (ct p.h j) (ct p.h i),
    inv_neg,neg_smul] at ht
  rw [two,two,ct_ne _ h.symm,ct_ne _ h,gap,smul_add]
  rw [sub_neg_eq_add] at ht
  exact sub_eq_iff_eq_add.mpr (by
    rw [sub_eq_iff_eq_add'.mp (Eq.symm ht)]
    abel)

theorem two_solo (h : ((ct (grow p.h i) j - ct p.h i)⁻¹)^2 = 1) :
    swap T.ι (Fin d) * p.two i j * swap T.ι (Fin d) = p.two i j := by
  have e : Exchange (up (Fin d) T.A) (fuse T.A) (swap T.ι (Fin d)) := T.exchange
  have hh := extremal e (p.two_step i j) h
  have ht := congrArg Matrix.conjTranspose hh
  rw [conjTranspose_mul,swap_adj,(p.two_proj i j).adj,conjTranspose_smul,star_trivial,
    (p.two_proj i j).adj] at ht
  rw [hh,Matrix.smul_mul,ht,smul_smul,← sq,h,one_smul]

end Transpose.Paths.Sector
