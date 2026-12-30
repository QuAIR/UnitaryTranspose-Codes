module

public import Transpose.Compiler.Basic

@[expose] public section

/-! Signed boundary balance at each integer clock tick. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Compiler

variable {d : ℕ}

def atTick (s : ℤ) (K : Kernel d) (t : ℤ) : Kernel d :=
  if t = s then K else 0

def Flow (d : ℕ) (lo hi : ℤ) (I O : ℤ → Kernel d) : Prop :=
  ∃ X Y : ℤ → Kernel d, (∀ t, Step (X t) (Y (t+1))) ∧
    (∀ t, X t - Y t = I t - O t) ∧
    (∀ t, t ≤ lo → Y t = 0) ∧ (∀ t, hi ≤ t → X t = 0)

end Transpose.Compiler
