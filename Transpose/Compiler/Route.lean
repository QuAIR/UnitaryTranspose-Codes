module

public import Transpose.Compiler.Clock

@[expose] public section

noncomputable section
set_option autoImplicit false
open Finset
namespace Transpose.Compiler
variable {d : ℕ} {lo hi t : ℤ} {K L : Kernel d} {I J O : ℤ → Kernel d}

theorem atTick_add (t : ℤ) (K L : Kernel d) :
    atTick t (K+L) = atTick t K + atTick t L := by
  funext u; by_cases h : u = t <;> simp [atTick,h]

@[simp] theorem atTick_zero (t : ℤ) :
    atTick t (0 : Kernel d) = 0 := by funext u; simp [atTick]

theorem Flow.zero : Flow d lo hi 0 0 := by
  exact ⟨0,0,fun _ => Step.zero,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Flow.idle (I : ℤ → Kernel d) : Flow d lo hi I I :=
  Flow.zero.change (by intro u; simp)

theorem Flow.single (h : Step K L) (ht : lo ≤ t) (hu : t < hi) :
    Flow d lo hi (atTick t K) (atTick (t+1) L) := by
  refine ⟨_,_,?_,fun u => rfl,?_,?_⟩
  · intro u
    simpa only [atTick,add_left_inj] using h.atTick t u
  · intro u hle
    exact ite_eq_right (by omega)
  · intro u hle
    exact ite_eq_right (by omega)

theorem Flow.sum {α : Type*} {f g : α → ℤ → Kernel d} (s : Finset α)
    (h : ∀ i ∈ s, Flow d lo hi (f i) (g i)) :
    Flow d lo hi (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Flow.zero
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Flow.chain (f : Flow d lo hi I J) (g : Flow d lo hi J O) :
    Flow d lo hi I O := by simpa using f.trans g

theorem Flow.cancel {I' O' : ℤ → Kernel d} (f : Flow d lo hi I O)
    (h : I - O = I' - O') : Flow d lo hi I' O' := f.change (congrFun h)

end Transpose.Compiler
