module

public import Transpose.Endpoints.Admissible
public import Transpose.Compiler.Parents
public import Transpose.Cells.Comparison
public import Transpose.Paths.RectanglePhase

@[expose] public section

/-! Compilation uses sufficient terminal conditions. In the other direction
a comparison is applied to the original circuit, including all its memory
multiplicities. No inverse compiler is assumed. -/

noncomputable section
set_option autoImplicit false
namespace Transpose.Paper
open Cells Schedule Finset
open scoped Classical

variable {d m q : ℕ} {W : Op d → Frame d m}

/-- Theorem 2 with physical output tests and one weight vector per time. -/
theorem compile {f : ℕ → Weights} (hd : 2 ≤ d) (run : Run d q f) :
    (Conditional d q (f q) → q ∈ channel d) ∧
    (∀ k : ℕ, 1 ≤ k → f q = atom (rect d k) k → q ∈ clean d) := by
  have hp : 0 < d := by omega
  rw [channel_eq hp, clean_eq hp]
  exact ⟨run.free_on_parents hd,fun _ hk he => run.reset hd hk he⟩

/-- Theorem 3 for reset circuits. A single rectangle works for every
comparison and for every choice of phase relative to a fixed unit vector. -/
theorem reset_comparison (hd : 2 ≤ d) (hw : Realizes d q m W) (he : Exact .reset W) :
    ∃ k : ℕ, 1 ≤ k ∧ q = (k-1)*d+1 ∧
      (∀ V, Dual d q V → V (rect d k) k ≤ V (seed d) 0) ∧
      ∀ (e : Fin m → ℂ), Normalized e → ∀ z : Op d → ℂ,
        (∀ U, Iso U → star (z U) * z U = 1) →
        (∀ U, Iso U → W U = target U (z U • e)) →
        ∀ U, Iso U → z U = U.det^(k-1) * z 1 := by
  obtain ⟨k,hk,hcount,_⟩ := hw.reset_det hd he
  have unique {j : ℕ} (hj : d*j+1 = d+q) : j = k :=
    Nat.eq_of_mul_eq_mul_left (show 0 < d by omega) (by omega)
  refine ⟨k,hk,?_,?_,?_⟩
  · rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm k d]
    have := Nat.le_mul_of_pos_right d hk
    omega
  · intro V hv
    obtain ⟨j,_,hj,_,hc⟩ := hv.reset hd ⟨m,W,hw,he⟩
    rwa [unique hj] at hc
  · intro e hn z hz ht
    obtain ⟨j,_,hj,hs⟩ := hw.reset_phase hd hn z hz ht
    rwa [unique hj] at hs

/-- Theorem 3 for a variable environment. The parent can depend on V.
The cutoff includes every legal mark, and illegal marks have zero mass. -/
theorem free_comparison (hd : 2 ≤ d) (hw : Realizes d q m W) (he : Exact .free W)
    (V : Potential) (hv : Dual d q V) :
    ∃ h, Level d q h ∧ (∀ i, Legal d h i → i ≤ q+1) ∧
      ∑ i ∈ (range (q+2)).filter (Legal d h), prob d h (q+1) i * V h i ≤ V (seed d) 0 := by
  obtain ⟨h,hl,hb⟩ := hv.free hd ⟨m,W,hw,he⟩
  refine ⟨h,hl,fun _ hi => hi.le hl.toValid hl.width,?_⟩
  rw [sum_filter]
  refine le_trans (le_of_eq ?_) hb
  unfold payout
  apply sum_congr rfl
  intro i hi
  by_cases hp : Legal d h i
  · simp [hp]
  rw [ite_eq_right hp,prob_zero hl.toValid hp (by have := mem_range.mp hi; omega),zero_mul]

end Transpose.Paper
