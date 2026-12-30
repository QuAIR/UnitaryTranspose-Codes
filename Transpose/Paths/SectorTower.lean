module

public import Transpose.Paths.SectorPair
public import Transpose.Paths.SectorReset
public import Transpose.Cells.TowerPathRules

@[expose] public section

/-! The abstract local rules are realized by the finite tensor tower.
There is no hypothesis of access to a conjugate, an inverse, a
controlled oracle or a supplied program. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Cells Compiler
variable {d i j : ℕ}

theorem State.diamond (s : State d) (hij : i < j) (hi : Legal d s.shape i)
    (hj : Legal d s.shape j) :
    ((s.child i).child j).Same ((s.child j).child i) := by
  rw [State.child_eq hi,State.child_eq hj]
  have h₁ : Legal d (State.mk s.T.next (s.p.child hi)).shape j := hj.stays hij.ne'
  have h₂ : Legal d (State.mk s.T.next (s.p.child hj)).shape i := hi.stays hij.ne
  rw [State.child_eq h₁,State.child_eq h₂]
  exact .mk (s.p.diamond hij hi hj)

def tower (hd : 2 ≤ d) : Tower d where
  State := State d
  shape := State.shape
  valid := fun s => s.p.v
  origin := ⟨_,Sector.origin hd⟩
  first := rfl
  child := State.child
  step := State.step
  same := State.Same
  equiv := State.equiv
  eq_shape := State.Same.eq_shape
  extend := State.Same.extend
  diamond := fun {s} => State.diamond s
  mark := State.mark
  respects := State.Same.respects
  initial := Sector.initial hd
  vertical := by
    intro s i hi hj
    rw [State.child_eq hi]
    exact s.p.vertical hi hj
  horizontal := by
    intro s i hi he
    rw [State.child_eq hi]
    exact s.p.horizontal hi he
  pair := by
    intro s i j hij hi hj x y
    rw [State.child_eq hi,State.child_eq hj]
    exact s.p.pair hij hi hj x y
  reset := fun {s N} _ e => s.p.reset e
  free := fun {s w} hw => s.p.free hw

theorem local_rules (d : ℕ) (hd : 2 ≤ d) : Nonempty (Rules d) :=
  Tower.rules hd (tower hd)

end Transpose.Paths
