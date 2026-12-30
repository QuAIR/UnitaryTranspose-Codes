module

public import Transpose.Paths.Theory
public import Transpose.Paths.OriginLaw
public import Transpose.Paths.Route.Basic

@[expose] public section

/-! A sector is a nonzero projection with known shape and partial trace.
We keep full ambient matrices throughout. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset Cells Filter
variable {d i w : ℕ} {T : Theory d}

theorem Proj.up_proj {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {P : Sq ι} (hp : Proj P) : Proj (up κ P) :=
  ⟨by rw [up_adj,hp.adj],by rw [← up_mul,hp.idempotent]⟩

theorem Proj.zero_of_last {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {P : Sq (ι × κ)} (hp : Proj P) (h : last P = 0) : P = 0 := by
  by_contra hn
  have ht := hp.pos_trace hn
  rw [← trace_last,h,Matrix.trace_zero,Complex.zero_re] at ht
  exact (lt_irrefl _) ht

structure Sector (T : Theory d) where
  dim : 2 ≤ d
  h : Columns
  v : Valid d h
  P : Sq T.ι
  proj : Proj P
  nz : P ≠ 0
  inv : T.Sym P
  law : ∀ {w : ℕ}, h w = 0 → Law T.sp P (branch d h w)

namespace Sector

def origin (hd : 2 ≤ d) : Sector (Theory.start d) where
  dim := hd
  h := seed d
  v := by
    refine ⟨by simp [seed],by simp [seed],?_,1,by simp [seed]⟩
    intro i j h
    by_cases hj : j = 0
    · simp [hj,show i = 0 by omega]
    · simp [seed,hj]
  P := 1
  proj := ⟨conjTranspose_one,Matrix.one_mul _⟩
  nz := by
    change (1 : Op d) ≠ 0
    have : NeZero d := ⟨by omega⟩
    exact one_ne_zero
  inv := fun U _ => by rw [Matrix.one_mul,Matrix.mul_one]
  law := fun hw => origin_law hd _ hw

variable (p : Sector T)
def atVal (a : ℝ) : Sq (T.ι × Fin d) := up (Fin d) p.P * T.sp.p a
def cell (i : ℕ) := p.atVal (ct p.h i)

theorem val_proj (a : ℝ) : Proj (p.atVal a) :=
  p.proj.up_proj.product (T.sp.proj a) (T.natural_p p.inv a)

theorem val_inv (a : ℝ) : T.next.Sym (p.atVal a) :=
  (T.up_sym p.inv).mul (T.p_sym a)

theorem val_zero (hw : p.h w = 0) (a : ℝ) (ha : ∀ i ≤ w, a ≠ ct p.h i) :
    p.atVal a = 0 := by
  apply (p.val_proj a).zero_of_last
  exact (Law.trace (p.law hw) (branch_zero d hw a ha)).trans (zero_smul _ _)

theorem cell_trace (hw : p.h w = 0) (hi : i ≤ w) :
    last (p.cell i) = ((d:ℝ)*prob d p.h w i) • p.P :=
  Law.trace (p.law hw) (branch_pole (Nat.lt_of_succ_le (le_trans (by decide) p.dim)) p.v hw hi)

theorem cell_proj (i : ℕ) : Proj (p.cell i) := p.val_proj _

theorem cell_zero (hi : ¬ Legal d p.h i) : p.cell i = 0 := by
  obtain ⟨w,hw⟩ := p.v.finite
  have hw' := p.v.zero hw (le_max_left w i)
  apply (p.cell_proj i).zero_of_last
  rw [p.cell_trace hw' (le_max_right w i),prob_zero p.v hi (le_max_right _ _),mul_zero,zero_smul]

theorem cell_pos (hi : Legal d p.h i) :
    ∃ r : ℝ, 0 < r ∧ last (p.cell i) = r • p.P := by
  obtain ⟨w,hw⟩ := p.v.finite
  have hpos : 0 < d := lt_of_lt_of_le (by decide) p.dim
  have hw' := hi.le p.v hw
  exact ⟨_,mul_pos (by exact_mod_cast hpos) (prob_pos p.v hi hw'),p.cell_trace hw hw'⟩

theorem cell_ne (hi : Legal d p.h i) : p.cell i ≠ 0 := by
  obtain ⟨r,hr,h⟩ := p.cell_pos hi
  intro he
  rw [he,last_zero] at h
  exact (smul_ne_zero hr.ne' p.nz) h.symm

def child (hi : Legal d p.h i) : Sector T.next where
  dim := p.dim
  h := grow p.h i
  v := p.v.next hi
  P := p.cell i
  proj := p.cell_proj i
  nz := p.cell_ne hi
  inv := p.val_inv _
  law := by
    intro w hw
    have hwi : w ≠ i := by rintro rfl; simp at hw
    rw [grow_ne p.h hwi] at hw
    have hiw : i < w := lt_of_le_of_ne (hi.le p.v hw) hwi.symm
    exact Law.change (Law.child (p.law hw) T.exchange T.next.sp (T.natural p.inv)
      (ct p.h i)) (branch_shift d p.h hiw)

end Sector
end Transpose.Paths
