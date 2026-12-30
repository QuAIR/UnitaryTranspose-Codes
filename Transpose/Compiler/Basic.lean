module

public import Transpose.Model.Basic

@[expose] public section

/-! Kernel-level declarations for compiling arbitrary finite direct sums
of exact query routes. Kernels are only compared on pairs of unitaries. -/
noncomputable section
set_option autoImplicit false
open Matrix
namespace Transpose.Compiler

abbrev Kernel (d : ℕ) := Op d → Op d → Op d

variable {d : ℕ}

def EqOn (K L : Kernel d) : Prop :=
  ∀ U V : Op d, Iso U → Iso V → K U V = L U V

def gram {ι : Type} [Fintype ι] (A : Op d → Matrix ι (Fin d) ℂ) : Kernel d :=
  fun U V => (A U)ᴴ * A V

def after {m : ℕ} (A : Op d → Frame d m) (U : Op d) : Frame d m :=
  forward m U * A U

def Step (K L : Kernel d) : Prop :=
  ∃ (m : ℕ) (A : Op d → Frame d m), EqOn (gram A) K ∧ EqOn (gram (after A)) L

def Path (q : ℕ) (K L : Kernel d) : Prop :=
  ∃ f : ℕ → Kernel d, EqOn (f 0) K ∧ EqOn (f q) L ∧
    ∀ t : ℕ, t < q → Step (f t) (f (t+1))

def bar (U : Op d) : Op d := U.map star

def start (d : ℕ) : Kernel d :=
  fun U V => bar (Uᴴ * V)

def scalar (s : Op d → Op d → ℂ) : Kernel d :=
  fun U V => s U V • (1 : Op d)

def phase (z : Op d → ℂ) : Kernel d :=
  scalar fun U V => star (z U) * z V

def variableEnd {ι : Type} [Fintype ι] (e : Op d → ι → ℂ) : Kernel d :=
  scalar fun U V => ∑ i, star (e U i) * e V i

/-- One call on a possibly nonstandard finite memory type. -/
def call {ι : Type} (A : Op d → Matrix (ι × Fin d) (Fin d) ℂ) (U : Op d) :
    Matrix (ι × Fin d) (Fin d) ℂ :=
  Matrix.of fun ai j => ∑ k, U ai.2 k * A U (ai.1,k) j

theorem EqOn.refl (K : Kernel d) : EqOn K K := fun _ _ _ _ => rfl
theorem EqOn.symm {K L : Kernel d} (h : EqOn K L) : EqOn L K :=
  fun U V hu hv => (h U V hu hv).symm
theorem EqOn.trans {K L M : Kernel d} (h : EqOn K L) (g : EqOn L M) : EqOn K M :=
  fun U V hu hv => (h U V hu hv).trans (g U V hu hv)

theorem Step.congr {K L K' L' : Kernel d} (h : Step K L)
    (hk : EqOn K K') (hl : EqOn L L') : Step K' L' := by
  obtain ⟨m,A,ha,hb⟩ := h
  exact ⟨m,A,ha.trans hk,hb.trans hl⟩

end Transpose.Compiler
