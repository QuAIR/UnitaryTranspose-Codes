module

public import Transpose.Comparison.Weak.BridgeW
public import Transpose.Comparison.Weak.BridgeLog

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Bridge
open Real MeasureTheory Filter Set Sig
open scoped Topology
variable {n i j : ℕ} {r s : Marks} {u v a b x y z δ : ℝ}

open Weak

theorem T_bound (a b z : ℝ) : |Sig.T a b z/4| ≤ g a b z := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [T_abs a b z,g_pos a b z]

theorem T_lip (ha : |a-x| ≤ u) (hb : |b-y| ≤ u) (z : ℝ) :
    |Sig.T a b z/4 - Sig.T x y z/4| ≤ 2*u*(g a b z+g x y z) := by
  have hu := (abs_nonneg _).trans ha
  have hp : |p a z + p b z - 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [p_pos a z,p_pos b z,p_lt a z,p_lt b z]
  have hq : |p a z - p x z + (p b z-p y z)| ≤ u :=
    (abs_add_le _ _).trans (by linarith only [p_lip a x z,p_lip b y z,ha,hb])
  have he : Sig.T a b z/4 - Sig.T x y z/4 =
      ((g a b z-g x y z)*(p a z + p b z - 1) +
        g x y z * (p a z-p x z + (p b z-p y z))) / 2 := by
    rw [Sig.T,Sig.T]
    ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_iff₀ (by norm_num : (0:ℝ)<2) |>.mpr
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (g_pos x y z)]
  have h₁ := mul_le_mul (g_lip ha hb z) hp (abs_nonneg _)
    (by have hp₁ := g_pos a b z; have hp₂ := g_pos x y z; positivity)
  have h₂ := mul_le_mul_of_nonneg_left hq (g_pos x y z).le
  linarith only [h₁,h₂,mul_nonneg hu (g_pos a b z).le,mul_nonneg hu (g_pos x y z).le]

theorem w_lip (hi : i ≤ n) (hj : j ≤ n) (he : Near n r s u) (z : ℝ) :
    |wVal n r i j z - wVal n s i j z| ≤
      (16*((n:ℝ)+1)*u)*(g (r i) (r j) z + g (s i) (s j) z) := by
  let a := r i
  let b := r j
  let x := s i
  let y := s j
  have hp := g_pos a b z
  have hq := g_pos x y z
  have hu := he.nonneg
  have ha : |a-x| ≤ u := he i hi
  have hb : |b-y| ≤ u := he j hj
  have hh : wVal n r i j z - wVal n s i j z =
      g a b z - g x y z + (Sig.T a b z/4-Sig.T x y z/4)*D n r z +
        Sig.T x y z/4*(D n r z-D n s z) := by
    unfold wVal a b x y
    ring
  rw [hh]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul,abs_mul]
  have ht := mul_le_mul (T_lip ha hb z) (D_bound n r z) (abs_nonneg _) (by positivity)
  have hs := mul_le_mul (T_bound x y z) (D_lip he z) (abs_nonneg _) hq.le
  have hg := g_lip ha hb z
  change _ ≤ (16*((n:ℝ)+1)*u)*(g a b z+g x y z)
  have ht₁ : 0 ≤ (n:ℝ)*u*(g a b z+g x y z) := by positivity
  linarith only [ht,hs,hg,ht₁,mul_nonneg hu hp.le,mul_nonneg hu hq.le]

theorem W_lip (hi : i ≤ n) (hj : j ≤ n) (he : Near n r s u) :
    |W n r i j - W n s i j| ≤ 32*((n:ℝ)+1)*u := by
  let c := 16*((n:ℝ)+1)*u
  have hc : 0 ≤ c := by have := he.nonneg; unfold c; positivity
  have hi₁ := Pay.g_int (r i) (r j)
  have hi₂ := Pay.g_int (s i) (s j)
  have hi₃ := (w_int n r i j).sub (w_int n s i j)
  have hl := integral_mono hi₃.norm ((hi₁.add hi₂).const_mul c)
    (fun z => by simp only [Pi.sub_apply,Pi.add_apply,norm_eq_abs,c]; exact w_lip hi hj he z)
  rw [W,W,←integral_sub (w_int n r i j) (w_int n s i j),←norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply hl.trans
  simp only [Pi.add_apply,integral_const_mul,integral_add hi₁ hi₂]
  have ht := mul_le_mul_of_nonneg_left (add_le_add (g_mass (r i) (r j)) (g_mass (s i) (s j))) hc
  unfold c at *
  linarith only [ht]

end Transpose.Robin.Bridge
