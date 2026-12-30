module

public import Transpose.Comparison.Weak.Geo
public import Transpose.Comparison.Weak.Toll

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

variable {c : ℝ} (S : WeakSmooth c)

abbrev point (n i : ℕ) (r : Marks) := S.P n r i
abbrev coeff (n : ℕ) := S.C * N n ^ S.A

theorem coeff_ge (n : ℕ) : 1 ≤ coeff S n :=
  one_le_mul_of_one_le_of_one_le S.Cge (one_le_pow₀ (N_one _))

theorem point_nice (hi : i ≤ n) : Nice n (point S n i) where
  mono := fun _ _ h => S.mono _ _ hi h
  lip := by
    intro r s u h
    rw [one_mul]
    exact S.lip r s hi h

theorem edge_one (f : Marks → ℝ) (r : Marks) (i j : ℕ) (δ : ℝ) :
    edge f r i j δ = δ^2 * one δ i (jump δ j f) r := by
  by_cases hd : δ = 0
  · simp [hd,edge]
  unfold one jump avg edge
  rw [intervalIntegral.integral_div]
  field_simp

theorem one_jump_nonneg (h : Nice n f) (hd : 0 < δ) (i j : ℕ) (r : Marks) :
    0 ≤ one δ i (jump δ j f) r := by
  exact avg_lower hd ((h.jump hd j).cont r i)
    (fun z _ => div_nonneg (h.step _ _ hd.le).1 hd.le)

theorem square_one (hd : 0 < δ) (hd' : δ ≤ 1) (hi : i ≤ n) (hj : j ≤ n)
    (hij : i ≠ j) (r : Marks) :
    S.W n r i j - coeff S n * δ ≤
    √(one δ i (jump δ j (point S n i)) r * one δ j (jump δ i (point S n j)) r) := by
  have hh := S.square r hi hj hij hd hd'
  rw [edge_one,edge_one,mul_mul_mul_comm,Real.sqrt_mul (by positivity),
    Real.sqrt_mul_self (sq_nonneg _)] at hh
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hd)).mp hh

theorem smooth_square (hd : 0 < δ) (hd' : δ ≤ 1) (hi : i ≤ n) (hj : j ≤ n)
    (hij : i ≠ j) (r : Marks) :
    S.W n r i j - 2 * coeff S n * δ ≤
      √(slope n δ (point S n i) j r * slope n δ (point S n j) i r) := by
  have ha := point_nice S hi
  have hb := point_nice S hj
  rw [slope_pair ha hd hi hij,slope_pair hb hd hj hij.symm,List.erase_comm i j]
  have hl := ((ids_nd n).erase j).erase i
  refine (cube_gm ((ha.jump hd j).one hd i) ((hb.jump hd i).one hd j) hd hl ?_).2.2
  intro s hs
  refine ⟨one_jump_nonneg ha hd i j s,one_jump_nonneg hb hd j i s,?_⟩
  refine le_trans ?_ (square_one S hd hd' hi hj hij s)
  have ht : |S.W n r i j - S.W n s i j| ≤ coeff S n * δ :=
    S.regular _ _ hi hj (hs.near hd n).symm
  linarith only [(abs_le.mp ht).2]

end Transpose.Weak
