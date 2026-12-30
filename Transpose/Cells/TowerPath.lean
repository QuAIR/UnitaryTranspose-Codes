module

public import Transpose.Cells.TowerPathMoves
public import Transpose.Cells.Tower

@[expose] public section

/-! States obtained in different growth orders agree modulo the tower's
equivalence. This uses no uniqueness assumption for unreachable states. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells
variable {d i j : ℕ} {h t : Columns} {l k : List ℕ}

theorem Growth.snoc (p : Growth d t h l) (hi : Legal d t i) :
    Growth d (grow t i) h (l ++ [i]) := by
  induction p with
  | done => exact .take hi .done
  | take hj _ ih => exact .take hj ih

namespace Tower
variable (T : Tower d)

def run (s : T.State) (l : List ℕ) := l.foldl T.child s

theorem run_cons (s : T.State) (i : ℕ) (l : List ℕ) :
    T.run s (i::l) = T.run (T.child s i) l := rfl

theorem child_shape {s : T.State} (e : T.shape s = h) (hi : Legal d h i) :
    T.shape (T.child s i) = grow h i := by
  rw [T.step (by rwa [e]), e]

theorem run_shape (p : Growth d t h l) {s : T.State} (e : T.shape s = h) :
    T.shape (T.run s l) = t := by
  induction p generalizing s with
  | done => exact e
  | take hi _ ih => exact ih (T.child_shape e hi)

theorem run_same (p : Growth d t h l) {s u : T.State} (e : T.shape s = h)
    (r : T.same s u) : T.same (T.run s l) (T.run u l) := by
  induction p generalizing s u with
  | done => exact r
  | take hi _ ih =>
    exact ih (T.child_shape e hi) (T.extend r (by rwa [e]))

theorem moved (p : Moves d t h l k) {s : T.State} (e : T.shape s = h) :
    T.same (T.run s l) (T.run s k) := by
  induction p generalizing s with
  | refl => exact T.equiv.refl _
  | trans _ _ ih₁ ih₂ => exact T.equiv.trans (ih₁ e) (ih₂ e)
  | cons hi _ ih => exact ih (T.child_shape e hi)
  | @swap h i j l hi hj hij rest =>
    have r : T.same (T.child (T.child s i) j) (T.child (T.child s j) i) := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact T.diamond hlt (by rwa [e]) (by rwa [e])
      · exact T.equiv.symm (T.diamond hgt (by rwa [e]) (by rwa [e]))
    exact T.run_same rest (T.child_shape (T.child_shape e hi) (hj.stays hij.symm)) r

theorem order_independent (p : Growth d t h l) (q : Growth d t h k)
    {s : T.State} (e : T.shape s = h) : T.same (T.run s l) (T.run s k) :=
  T.moved (q.connected p) e

open Classical in
def order (d : ℕ) (h : Columns) := if v : Valid d h then v.from_seed.choose else []

theorem order_valid (v : Valid d h) : Growth d h (seed d) (order d h) := by
  rw [order,dite_eq_left v]
  exact v.from_seed.choose_spec

def rep (h : Columns) : T.State := T.run T.origin (order d h)

theorem rep_shape (v : Valid d h) : T.shape (T.rep h) = h :=
  T.run_shape (order_valid v) T.first

theorem rep_origin : T.same (T.rep (seed d)) T.origin := by
  have v : Valid d (seed d) := T.first ▸ T.valid T.origin
  exact T.order_independent (order_valid v) .done T.first

theorem rep_child (v : Valid d h) (hi : Legal d h i) :
    T.same (T.child (T.rep h) i) (T.rep (grow h i)) := by
  have hr := T.order_independent ((order_valid v).snoc hi) (order_valid (v.next hi)) T.first
  unfold run at hr
  rw [List.foldl_append] at hr
  exact hr

end Tower
end Transpose.Cells
