module

public import Transpose.Paths.SectorTotal
public import Transpose.Paths.Route.Tile

@[expose] public section

/-! Changing a history by an intertwining partial isometry preserves
every outgoing kernel and can itself be extended by one cell. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Cells Compiler
variable {d i : ℕ} {T : Theory d}

namespace Sector
def Same (p q : Sector T) : Prop :=
  p.h = q.h ∧ ∃ W : Sq T.ι, T.Sym W ∧ Wᴴ * W = p.P ∧ W * Wᴴ = q.P

theorem same_refl (p : Sector T) : p.Same p :=
  ⟨rfl,p.P,p.inv,by rw [p.proj.adj,p.proj.idempotent],by rw [p.proj.adj,p.proj.idempotent]⟩

variable {p q r : Sector T}

theorem Same.symm (h : p.Same q) : q.Same p := by
  obtain ⟨e,W,hw,hl,hr⟩ := h
  exact ⟨e.symm,Wᴴ,hw.star,by rw [conjTranspose_conjTranspose,hr],
    by rw [conjTranspose_conjTranspose,hl]⟩

theorem Same.trans (h : p.Same q) (k : q.Same r) : p.Same r := by
  obtain ⟨e,W,hw,hl,hr⟩ := h
  obtain ⟨f,D,hd,hx,hy⟩ := k
  have he := support_of_gram q.proj hx
  have hf : Wᴴ * q.P = Wᴴ := support_of_gram q.proj (by rw [conjTranspose_conjTranspose,hr])
  refine ⟨e.trans f,D*W,hd.mul hw,?_,?_⟩
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Wᴴ,hx,hf,hl]
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc D,hr,he,hy]

theorem Same.mark (h : p.Same q) (i : ℕ) : EqOn (p.mark i) (q.mark i) := by
  obtain ⟨e,W,hw,hl,hr⟩ := h
  change EqOn (edge T.R (T.tile p.P (ct p.h i))) (edge T.R (T.tile q.P (ct q.h i)))
  rw [e]
  exact T.tile_congr hw hl hr _

theorem Same.child (h : p.Same q) (hi : Legal d p.h i) (hj : Legal d q.h i) :
    (p.child hi).Same (q.child hj) := by
  obtain ⟨e,W,hw,hl,hr⟩ := h
  refine ⟨congrArg (fun f => grow f i) e,?_⟩
  change ∃ E : Sq T.next.ι, T.next.Sym E ∧ Eᴴ*E = T.tile p.P (ct p.h i) ∧
    E*Eᴴ = T.tile q.P (ct q.h i)
  rw [e]
  exact T.tile_extend hw hl hr _

end Sector

structure State (d : ℕ) where
  T : Theory d
  p : Sector T

namespace State
variable {s t u : State d}

def shape (s : State d) := s.p.h
def mark (s : State d) (i : ℕ) := s.p.mark i

def child (s : State d) (i : ℕ) : State d := by
  classical
  exact if hi : Legal d s.shape i then ⟨s.T.next,s.p.child hi⟩ else s

theorem child_eq (hi : Legal d s.shape i) :
    s.child i = ⟨s.T.next,s.p.child hi⟩ := dite_eq_left hi

theorem step (hi : Legal d s.shape i) : (s.child i).shape = grow s.shape i := by
  rw [child_eq hi]
  rfl

inductive Same : State d → State d → Prop where
  | mk {T : Theory d} {p q : Sector T} (h : p.Same q) : Same ⟨T,p⟩ ⟨T,q⟩

theorem equiv : Equivalence (Same (d := d)) where
  refl s := Same.mk s.p.same_refl
  symm := by rintro _ _ ⟨h⟩; exact .mk h.symm
  trans := by rintro _ _ _ ⟨h⟩ ⟨k⟩; exact .mk (h.trans k)

theorem Same.eq_shape (h : s.Same t) : s.shape = t.shape := by
  cases h with | mk k => exact k.1

theorem Same.respects (h : s.Same t) (i : ℕ) : EqOn (s.mark i) (t.mark i) := by
  cases h with | mk k => exact k.mark i

theorem Same.extend (h : s.Same t) (hi : Legal d s.shape i) : (s.child i).Same (t.child i) := by
  have hj : Legal d t.shape i := h.eq_shape ▸ hi
  rw [child_eq hi,child_eq hj]
  cases h with | mk k => exact .mk (k.child hi hj)

end State
end Transpose.Paths
