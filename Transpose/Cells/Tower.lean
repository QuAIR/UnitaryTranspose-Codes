module

public import Transpose.Cells.Columns

@[expose] public section

/-! A physical representation for a diagram may depend on the order
of its cells. Adjacent valid interchanges suffice to remove this choice. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells
open Compiler Finset

structure Tower (d : ℕ) where
  State : Type 1
  shape : State → Columns
  valid : ∀ s, Valid d (shape s)
  origin : State
  first : shape origin = seed d
  child : State → ℕ → State
  step : ∀ {s i}, Legal d (shape s) i → shape (child s i) = grow (shape s) i
  same : State → State → Prop
  equiv : Equivalence same
  eq_shape : ∀ {s t}, same s t → shape s = shape t
  extend : ∀ {s t i}, same s t → Legal d (shape s) i → same (child s i) (child t i)
  diamond : ∀ {s i j}, i < j → Legal d (shape s) i → Legal d (shape s) j →
    same (child (child s i) j) (child (child s j) i)
  mark : State → ℕ → Kernel d
  respects : ∀ {s t}, same s t → ∀ i : ℕ, EqOn (mark s i) (mark t i)
  initial : EqOn (mark origin 0) (start d)
  vertical : ∀ {s i}, Legal d (shape s) i → Legal d (grow (shape s) i) i →
    Step (mark s i) (mark (child s i) i)
  horizontal : ∀ {s i}, Legal d (shape s) i → shape s i = shape s (i+1) →
    Step (mark s i) (mark (child s i) (i+1))
  pair : ∀ {s i j}, i < j → Legal d (shape s) i → Legal d (shape s) j → ∀ x y : ℝ,
    Step (x^2 • mark s i + y^2 • mark s j)
      ((cosine (gap (shape s) i j)*x - (1/gap (shape s) i j)*y)^2 • mark (child s j) i +
       ((1/gap (shape s) i j)*x + cosine (gap (shape s) i j)*y)^2 • mark (child s i) j)
  reset : ∀ {s N}, 1 ≤ N → shape s = rect d N → ∃ z : Op d → ℂ,
    (∀ U, Iso U → star (z U)*z U = 1) ∧ EqOn (mark s N) (phase z)
  free : ∀ {s w}, shape s w = 0 → ∃ n : ℕ, ∃ e : Op d → Fin n → ℂ,
    (∀ U, Iso U → Normalized (e U)) ∧ EqOn
      (∑ i ∈ range (w+1), prob d (shape s) w i • mark s i) (variableEnd e)

end Transpose.Cells
