module

public import Transpose.Comparison.Robin.SigBranches

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig
open Finset

theorem pressure_bounds (n : ℕ) (r : Marks) (z : ℝ) :
    z - 4*((n:ℝ)+1) ≤ h n r z ∧ h n r z ≤ z := by
  have hp := sum_nonneg (s := range (n+1))
    (f := fun i => p (r i) z) fun i _ => (p_pos _ _).le
  have hq := sum_le_sum (s := range (n+1))
    (f := fun i => p (r i) z) (g := fun _ => (1:ℝ)) fun i _ => (p_lt _ _).le
  simp only [sum_const,nsmul_eq_mul,mul_one,card_range,Nat.cast_add,Nat.cast_one] at hq
  unfold h
  constructor <;> linarith

theorem shape (n : ℕ) (r : Marks) : Shape (h n r) where
  cont := h_cont n r
  maxfin := maxima_finite n r
  minfin := minima_finite n r
  left x := by
    refine ⟨x-4*((n:ℝ)+1)-1,by linarith [Nat.cast_nonneg (α := ℝ) n],?_⟩
    linarith only [(pressure_bounds n r x).1,
      (pressure_bounds n r (x-4*((n:ℝ)+1)-1)).2]
  right x := by
    refine ⟨x+4*((n:ℝ)+1)+1,by linarith [Nat.cast_nonneg (α := ℝ) n],?_⟩
    linarith only [(pressure_bounds n r x).2,
      (pressure_bounds n r (x+4*((n:ℝ)+1)+1)).1]

def Top (n : ℕ) (r : Marks) : Type := {x : ℝ // IsLocalMax (h n r) x}

instance (n : ℕ) (r : Marks) : Fintype (Top n r) := (maxima_finite n r).fintype

def hills (n : ℕ) (r : Marks) : Fit.Hills (Top n r) := (shape n r).hills

@[simp] theorem hills_h (n : ℕ) (r : Marks) : (hills n r).h = h n r := rfl

theorem hills_max (n : ℕ) (r : Marks) (i : Top n r) :
    IsLocalMax (h n r) ((hills n r).a i) := i.property

theorem hills_min (n : ℕ) (r : Marks) (i : Top n r) :
    IsLocalMin (h n r) ((hills n r).b i) := ((shape n r).lowest i).1

theorem has_hills (n : ℕ) (r : Marks) :
    ∃ I : Type, ∃ _ : Fintype I, ∃ d : Fit.Hills I, d.h = h n r :=
  ⟨Top n r,inferInstance,hills n r,rfl⟩

end Transpose.Robin.Sig
