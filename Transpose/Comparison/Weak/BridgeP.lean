module

public import Transpose.Comparison.Weak.BridgeH
public import Transpose.Comparison.Weak.BridgeMass

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Bridge
open Real MeasureTheory Filter Set Sig
open scoped Topology
variable {n i j : ℕ} {r s : Marks} {u v a b x y z δ : ℝ}

open Weak

def P (n : ℕ) (r : Marks) (i : ℕ) := r i + ∫ z, q (r i) z * D n r z

theorem mul_D {f : ℝ → ℝ} (hf : Integrable f) (n : ℕ) (r : Marks) :
    Integrable (fun z => f z * D n r z) := by
  apply hf.mul_bdd (c := 4*((n:ℝ)+1)) (D_cont n r).aestronglyMeasurable
  exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact D_bound n r z

theorem q_add (a z t : ℝ) : q (a+t) (z+t) = q a z := by
  simp only [q,p,add_sub_add_right_eq_sub]

theorem q_move (a z : ℝ) : q a (z+a) = q 0 z := by
  simpa using q_add 0 z a

theorem P_bounds (n : ℕ) (r : Marks) (i : ℕ) :
    r i - 4*((n:ℝ)+1) ≤ P n r i ∧ P n r i ≤ r i := by
  have hl := integral_mono ((Pay.q_int (r i)).mul_const (-(4*((n:ℝ)+1))))
    (mul_D (Pay.q_int (r i)) n r)
    (fun z => mul_le_mul_of_nonneg_left (abs_le.mp (D_bound n r z)).1 (q_pos _ _).le)
  rw [integral_mul_const,q_mass,one_mul] at hl
  have hu : (∫ z, q (r i) z * D n r z) ≤ 0 :=
    integral_nonpos (fun z => mul_nonpos_of_nonneg_of_nonpos
      (q_pos _ _).le (sub_nonpos.mpr (H_both n r z).2))
  unfold P
  constructor <;> linarith

theorem centered_int (n : ℕ) (r : Marks) (a : ℝ) :
    Integrable (fun z => q 0 z * (H n r (z+a)-z)) := by
  have hi := (mul_D (Pay.q_int a) n r).comp_add_right a
  apply (((Pay.q_int 0).mul_const a).add hi).congr
  apply Eventually.of_forall
  intro z
  rw [Pi.add_apply,q_move,D]
  ring

theorem P_centered (n : ℕ) (r : Marks) (i : ℕ) :
    P n r i = ∫ z, q 0 z * (H n r (z+r i)-z) := by
  have hi := (mul_D (Pay.q_int (r i)) n r).comp_add_right (r i)
  have he : (fun z => q 0 z * (H n r (z+r i)-z)) =
      (fun z => q 0 z * r i + q (r i) (z+r i) * D n r (z+r i)) := by
    ext z
    rw [q_move,D]
    ring
  rw [he,integral_add ((Pay.q_int 0).mul_const (r i)) hi,
    integral_mul_const,q_mass,one_mul,integral_add_right_eq_self
      (fun z => q (r i) z * D n r z) (r i)]
  rfl

theorem P_order (hi : i ≤ n) (he : ∀ k ≤ n, r k ≤ s k) : P n r i ≤ P n s i := by
  rw [P_centered,P_centered]
  apply integral_mono (centered_int n r (r i)) (centered_int n s (s i))
  intro z
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    ((H_order he _).trans (H_mono_z n s (add_le_add_right (he i hi) _))) le_rfl) (q_pos _ _).le

theorem P_move (n : ℕ) (r : Marks) (i : ℕ) (u : ℝ) :
    P n (fun k => r k + u) i = P n r i + u := by
  rw [P,P,← integral_add_right_eq_self (fun z => q (r i + u) z * D n (fun k => r k+u) z) u]
  simp only [q_add,D,H_move,add_sub_cancel_right,add_sub_add_right_eq_sub]
  ring

theorem P_control (hi : i ≤ n) (he : Near n r s u) : P n r i ≤ P n s i + u := by
  rw [← P_move]
  exact P_order hi (fun k hk => by linarith only [(abs_le.mp (he k hk)).2])

theorem P_lip (hi : i ≤ n) (he : Near n r s u) : |P n r i-P n s i| ≤ u := by
  rw [abs_le]
  constructor <;> linarith only [P_control hi he,P_control hi he.symm]

theorem P_nice (hi : i ≤ n) : Nice n (fun r => P n r i) := by
  constructor
  · intro r s u he
    simpa only [one_mul] using P_lip hi he
  exact fun _ _ he => P_order hi he

theorem P_swap (r : Marks) (hi : i ≤ n) (hj : j ≤ n) :
    P n (r ∘ Equiv.swap i j) i = P n r j := by
  simp only [P,D,H_swap r hi hj,Function.comp_apply,Equiv.swap_apply_left]

end Transpose.Robin.Bridge
