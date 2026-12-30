module

public import Transpose.Compiler.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Zero-based columns. A label consists of a parent and the proposed next
cell, which has not yet been consumed. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells
open Compiler Finset
abbrev Columns := ℕ → ℕ

def seed (d : ℕ) : Columns := fun i => if i = 0 then d-1 else 0
def rect (d N : ℕ) : Columns := fun i => if i < N then d else 0
def grow (h : Columns) (i : ℕ) : Columns := fun j => if j = i then h j + 1 else h j
def ct (h : Columns) (i : ℕ) : ℝ := (i:ℝ) - h i
def gap (h : Columns) (i j : ℕ) : ℝ := ct h j - ct h i

structure Valid (d : ℕ) (h : Columns) : Prop where
  base : d-1 ≤ h 0
  atMost : h 0 ≤ d
  sorted : Antitone h
  finite : ∃ w, h w = 0

def Legal (d : ℕ) (h : Columns) (i : ℕ) : Prop :=
  h i < d ∧ (i = 0 ∨ h i < h (i-1))

/-- w is the index of a zero column. Include every index 0 through w. -/
def prob (d : ℕ) (h : Columns) (w i : ℕ) : ℝ :=
  ((d:ℝ) + ct h i) / ((d:ℝ) * ((w:ℝ)+1-ct h i)) *
    ∏ j ∈ range (w+1), if j = i then 1 else 1 - 1 / (ct h i - ct h j)

def cosine (k : ℝ) := Real.sqrt (1 - (1/k)^2)

/-- Interface to the finite array schedules. -/
structure Rules (d : ℕ) where
  mark : Columns → ℕ → Kernel d
  initial : EqOn (mark (seed d) 0) (start d)
  vertical : ∀ {h i}, Valid d h → Legal d h i → Legal d (grow h i) i →
    Step (mark h i) (mark (grow h i) i)
  horizontal : ∀ {h i}, Valid d h → Legal d h i → h i = h (i+1) →
    Step (mark h i) (mark (grow h i) (i+1))
  pair : ∀ {h i j}, Valid d h → i < j → Legal d h i → Legal d h j → ∀ x y : ℝ,
    Step (x^2 • mark h i + y^2 • mark h j)
      ((cosine (gap h i j)*x - (1/gap h i j)*y)^2 • mark (grow h j) i +
       ((1/gap h i j)*x + cosine (gap h i j)*y)^2 • mark (grow h i) j)
  reset : ∀ N : ℕ, 1 ≤ N → ∃ z : Op d → ℂ, (∀ U, Iso U → star (z U)*z U = 1) ∧
    EqOn (mark (rect d N) N) (phase z)
  free : ∀ {h w}, Valid d h → h w = 0 → ∃ n : ℕ, ∃ e : Op d → Fin n → ℂ,
    (∀ U, Iso U → Normalized (e U)) ∧
    EqOn (∑ i ∈ range (w+1), prob d h w i • mark h i) (variableEnd e)

end Transpose.Cells
