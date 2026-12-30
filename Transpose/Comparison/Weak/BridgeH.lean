module

public import Transpose.Comparison.Weak.Space
public import Transpose.Comparison.Robin.SigHills
public import Transpose.Comparison.Robin.Lipschitz

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Bridge
open Real MeasureTheory Filter Set Sig
open scoped Topology
variable {n i j : ℕ} {r s : Marks} {u v a b x y z δ : ℝ}

open Weak
open Fit.Hills (H_mono H_same move_H)

def H (n : ℕ) (r : Marks) := (hills n r).H
def D (n : ℕ) (r : Marks) (z : ℝ) := H n r z - z

theorem h_bounds (n : ℕ) (r : Marks) (x : ℝ) :
    x - 4*((n:ℝ)+1) ≤ h n r x ∧ h n r x ≤ x := by
  have hp := Finset.sum_nonneg (s := Finset.range (n+1))
    (f := fun k => p (r k) x) (fun k _ => (p_pos _ _).le)
  have hq := Finset.sum_le_sum (s := Finset.range (n+1))
    (f := fun k => p (r k) x) (g := fun _ => (1:ℝ)) (fun k _ => (p_lt _ _).le)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one] at hq
  rw [h]
  constructor <;> linarith

theorem H_both (n : ℕ) (r : Marks) (x : ℝ) :
    x - 4*((n:ℝ)+1) ≤ H n r x ∧ H n r x ≤ x :=
  (hills n r).H_bounds (fun y => (h_bounds n r y).1) (fun y => (h_bounds n r y).2) x

theorem D_bound (n : ℕ) (r : Marks) (x : ℝ) : |D n r x| ≤ 4*((n:ℝ)+1) := by
  rw [D,abs_le]
  constructor <;> linarith [H_both n r x]

theorem H_mono_z (n : ℕ) (r : Marks) : Monotone (H n r) := (hills n r).H_increasing

theorem H_shift_z (n : ℕ) (r : Marks) (he : x ≤ y) : H n r y - H n r x ≤ y - x := by
  apply (hills n r).H_shift _ he
  intro u v huv
  have hh := Finset.sum_le_sum (s := Finset.range (n+1))
    (f := fun k => p (r k) u) (g := fun k => p (r k) v)
    (fun k _ => (p_strict (r k)).monotone huv)
  rw [hills_h,h,h]
  linarith

theorem H_lip_z (n : ℕ) (r : Marks) : LipschitzWith 1 (H n r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
  rcases le_total x y with he|he
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr he),
      abs_of_nonneg (sub_nonneg.mpr (H_mono_z n r he))]
    exact H_shift_z n r he
  rw [abs_of_nonneg (sub_nonneg.mpr he),abs_of_nonneg (sub_nonneg.mpr (H_mono_z n r he))]
  exact H_shift_z n r he

theorem D_cont (n : ℕ) (r : Marks) : Continuous (D n r) :=
  (H_lip_z n r).continuous.sub continuous_id

theorem H_order (he : ∀ k ≤ n, r k ≤ s k) (z : ℝ) : H n r z ≤ H n s z := by
  refine H_mono (d := hills n r) (e := hills n s) ?_ z
  intro t
  rw [hills_h,hills_h,h,h]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun k hk => ?_
  have hh := he k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  unfold p
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem H_move (n : ℕ) (r : Marks) (u z : ℝ) :
    H n (fun k => r k + u) z = H n r (z-u) + u := by
  have hh : (hills n (fun k => r k + u)).h = ((hills n r).move (-u) u).h := by
    ext t
    change h n (fun k => r k+u) t = h n r (t + -u) + u
    have hp (k : ℕ) : p (r k+u) t = p (r k) (t + -u) := by
      rw [p,p,show r k+u-t = r k-(t + -u) by ring]
    simp only [h,hp]
    ring
  rw [H,H,H_same hh,move_H,sub_eq_add_neg]

theorem H_control (he : Near n r s u) (z : ℝ) : H n r z ≤ H n s z + u := by
  have h₀ : ∀ k ≤ n, r k ≤ s k + u := fun k hk => by linarith only [(abs_le.mp (he k hk)).2]
  have hh := H_order (s := fun k => s k+u) h₀ z
  rw [H_move] at hh
  exact hh.trans (add_le_add_left (H_mono_z n s (sub_le_self z he.nonneg)) _)

theorem D_lip (he : Near n r s u) (z : ℝ) : |D n r z - D n s z| ≤ u := by
  rw [D,D,abs_le]
  constructor <;> linarith only [H_control he z,H_control he.symm z]

theorem H_swap (r : Marks) (hi : i ≤ n) (hj : j ≤ n) :
    H n (r ∘ Equiv.swap i j) = H n r := by
  apply H_same
  rw [hills_h,hills_h]
  ext z
  rw [h,h]
  congr 2
  apply Finset.sum_equiv (Equiv.swap i j)
  · intro k
    simp only [Finset.mem_range,Equiv.swap_apply_def]
    split_ifs <;> omega
  exact fun _ _ => rfl

end Transpose.Robin.Bridge
