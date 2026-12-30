module

public import Transpose.Paths.SectorTotal
public import Transpose.Paths.TowerPathSector
public import Transpose.Paths.Eval.Interface

@[expose] public section

/-! A resolution records all nonzero diagrams at a time, including
multiplicities. Equal diagrams are combined before applying positivity. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells
open Finset
variable {d q i : ℕ} {h : Columns}

structure Level (d q : ℕ) (h : Columns) : Prop extends Valid d h where
  width : h (q+1) = 0
  size : ∑ i ∈ range (q+1), h i = d-1+q

theorem Level.child (l : Level d q h) (hi : Legal d h i) :
    Level d (q+1) (grow h i) := by
  have hx := hi.le l.toValid l.width
  refine ⟨l.toValid.next hi,?_,?_⟩
  · rw [grow_ne h (by omega : q+1+1 ≠ i)]
    exact l.toValid.zero l.width (by omega)
  have hc : ∀ j, grow h i j = h j + if j = i then 1 else 0 := by
    intro j
    by_cases hj : j=i
    · subst j; simp
    simp [grow_ne h hj,hj]
  simp_rw [hc]
  rw [sum_add_distrib,sum_range_succ,l.width,l.size]
  simp [show i < q+1+1 by omega,Nat.add_assoc]

def choices (d q : ℕ) (h : Columns) : Finset ℕ := by
  classical
  exact (range (q+2)).filter (Legal d h)

theorem Level.choices_iff (l : Level d q h) : i ∈ choices d q h ↔ Legal d h i := by
  classical
  rw [choices,mem_filter,mem_range]
  exact ⟨And.right,fun hi => ⟨Nat.lt_succ_of_le (hi.le l.toValid l.width),hi⟩⟩

end Transpose.Cells

namespace Transpose.Paths
open Matrix Finset Cells Eval
variable {d q : ℕ} {T : Theory d}

def Centered (T : Theory d) (P : Sq T.ι) := ∀ X, T.Sym X → X * P = P * X

structure Resolution (T : Theory d) (q : ℕ) where
  J : Type
  [fin : Fintype J]
  part : J → Sector T
  level : ∀ j, Level d q (part j).h
  total : ∑ j, (part j).P = 1
  orth : ∀ i j, i ≠ j → (part i).P * (part j).P = 0

attribute [instance] Resolution.fin

namespace Resolution

def central (D : Resolution T q) := ∀ i, Centered T (D.part i).P

def initial (hd : 2 ≤ d) : Resolution (Theory.start d) 0 where
  J := Unit
  part := fun _ => Sector.origin hd
  level := by
    intro i
    refine ⟨(Sector.origin hd).v,?_,?_⟩
    · change seed d 1 = 0
      simp [seed]
    · rw [sum_range_one]; rfl
  total := by rw [Fintype.sum_unique]; rfl
  orth := by intro i j hn; exact (hn (Subsingleton.elim i j)).elim

theorem initial_central (hd : 2 ≤ d) : (initial hd).central := by
  intro i X _
  change X*1 = 1*X
  rw [Matrix.mul_one,Matrix.one_mul]

variable (D : Resolution T q)

def kids (i : D.J) := choices d q (D.part i).h
abbrev Kid := (i : D.J) × ↥(D.kids i)

def descendant (x : D.Kid) : Sector T.next :=
  (D.part x.1).child ((D.level x.1).choices_iff.mp x.2.property)

theorem choice_sum (i : D.J) :
    ∑ k ∈ D.kids i, (D.part i).cell k = up (Fin d) (D.part i).P := by
  classical
  rw [← (D.part i).exhaustion (D.level i).width, kids, choices]
  refine sum_subset (filter_subset _ _) ?_
  intro j hj hn
  exact (D.part i).cell_zero (fun h => hn (mem_filter.mpr ⟨hj,h⟩))

theorem kids_total : ∑ x : D.Kid, (D.descendant x).P = 1 := by
  rw [Fintype.sum_sigma]
  have ht (i : D.J) :
      ∑ k : ↥(D.kids i), (D.descendant ⟨i,k⟩).P = up (Fin d) (D.part i).P := by
    rw [← D.choice_sum i,sum_subtype (D.kids i) (p := fun x => x ∈ D.kids i) (fun _ => Iff.rfl)]
    rfl
  simp_rw [ht]
  change ∑ x, up (Fin d) (D.part x).P = 1
  rw [← up_sum,D.total,up_one]

theorem kids_orth (x y : D.Kid) (hn : x ≠ y) :
    (D.descendant x).P * (D.descendant y).P = 0 := by
  rcases x with ⟨i,k⟩
  rcases y with ⟨j,l⟩
  by_cases hij : i = j
  · subst j
    exact (D.part i).cell_orth (i := k.val) (j := l.val)
      (fun h => hn (by rw [Subtype.ext h]))
  change (D.part i).cell k * (D.part j).cell l = 0
  rw [Sector.cell,Sector.cell,Sector.atVal,Sector.atVal,
    T.natural_p (D.part i).inv,Matrix.mul_assoc, ← Matrix.mul_assoc (up _ _),
    ← up_mul,D.orth i j hij,up_zero,Matrix.zero_mul,Matrix.mul_zero]

def extend : Resolution T.next (q+1) where
  J := D.Kid
  part := D.descendant
  level := fun x => (D.level x.1).child ((D.level x.1).choices_iff.mp x.2.property)
  total := D.kids_total
  orth := D.kids_orth

end Resolution
end Transpose.Paths
