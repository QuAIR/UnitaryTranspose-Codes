module

public import Transpose.Paths.SectorTotal
public import Transpose.Paths.Route.Step
public import Transpose.Paths.Route.Start

@[expose] public section

/-! Initial and single-path rules. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Sector
open Matrix Finset Cells Compiler
open scoped ComplexOrder
theorem extremal {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B S X : Sq ι} {a b : ℝ} (e : Exchange A B S) (g : Joint A B X a b)
    (h : ((b-a)⁻¹)^2 = 1) : S*X = (b-a)⁻¹ • X := by
  have he := e.across_norm g
  rw [h,sub_self,zero_smul,Matrix.conjTranspose_mul_self_eq_zero,across,sub_eq_zero] at he
  exact he
variable {d i j : ℕ} {T : Theory d} (p : Sector T)

theorem initial (hd : 2 ≤ d) :
    EqOn ((origin hd).mark 0) (Compiler.start d) := by
  let s : Split (originA d) := (Theory.start d).sp
  change EqOn (edge bar (up (Fin d) (1 : Op d) * s.p (ct (seed d) 0))) (Compiler.start d)
  rw [up_one,Matrix.one_mul,seed_content (by omega)]
  exact route_start (by omega) _

theorem sequential (hi : Legal d p.h i) (j : ℕ) :
    Joint (up (Fin d) T.A) T.next.A ((p.child hi).cell j)
      (ct p.h i) (ct (grow p.h i) j) := by
  refine ⟨(p.child hi).cell_proj j,?_,(p.child hi).val_act _⟩
  let Q : Sq ((T.ι × Fin d) × Fin d) := T.next.sp.p (ct (grow p.h i) j)
  change up (Fin d) T.A * (up (Fin d) (p.atVal (ct p.h i)) * Q) =
    (ct p.h i) • (up (Fin d) (p.atVal (ct p.h i)) * Q)
  rw [← Matrix.mul_assoc,← up_mul, p.val_act, up_smul,Matrix.smul_mul]

theorem single (hi : Legal d p.h i) (hj : Legal d (grow p.h i) j)
    (h : ((ct (grow p.h i) j - ct p.h i)⁻¹)^2 = 1) :
    Step (p.mark i) ((p.child hi).mark j) := by
  have he := extremal T.exchange (p.sequential hi j) h
  obtain ⟨r,hr,hL⟩ := (p.child hi).cell_pos hj
  exact route_single (R := T.R) ((p.child hi).cell_proj j) hL hr.ne' he h

theorem vertical (hi : Legal d p.h i) (hj : Legal d (grow p.h i) i) :
    Step (p.mark i) ((p.child hi).mark i) := by
  apply p.single hi hj
  rw [ct_grow,sub_right_comm,sub_self]
  norm_num

theorem horizontal (hi : Legal d p.h i) (h : p.h i = p.h (i+1)) :
    Step (p.mark i) ((p.child hi).mark (i+1)) := by
  have hl : Legal d (grow p.h i) (i+1) := by
    rw [Legal,grow_ne _ (by omega : i+1 ≠ i),Nat.add_sub_cancel,grow_self,← h]
    exact ⟨hi.1,Or.inr (Nat.lt_succ_self _)⟩
  apply p.single hi hl
  rw [ct_ne _ (by omega : i+1 ≠ i),ct,ct,← h,Nat.cast_succ,sub_sub_sub_cancel_right,
    add_sub_cancel_left,inv_one,one_pow]

end Transpose.Paths.Sector
