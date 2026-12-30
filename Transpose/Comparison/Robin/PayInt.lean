module

public import Transpose.Comparison.Robin.PayArc
public import Transpose.Comparison.Robin.SigPressure

@[expose] public section

/-! Integrability on the real line. Only the unmodified functions have tails.
Every excursion correction is supported on a bounded interval. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Transpose.Robin.Pay
open MeasureTheory Real Filter Set
open Transpose.Robin.Sig
open scoped Topology
variable {I K : Type} [Fintype I] [Fintype K]
variable {n i j : ℕ} {r : Marks} {a b x y u z : ℝ}

theorem p_mirror (a z : ℝ) : p (-a) (-z) = 1-p a z := by
  unfold p
  rw [show (-a - -z)/2 = -((a-z)/2) by ring,exp_neg]
  field_simp
  ring

theorem q_mirror (a z : ℝ) : q (-a) (-z) = q a z := by
  unfold q
  rw [p_mirror]
  ring

theorem q_tail (a t : ℝ) : IntegrableOn (q a) (Ioi t) volume := by
  have hb : BddAbove (Set.range (p a)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨z,rfl⟩
    exact (p_lt a z).le
  exact integrableOn_Ioi_deriv_of_nonneg' (fun z _ => p_has a z) (fun z _ => (q_pos a z).le)
    (tendsto_atTop_ciSup (p_strict a).monotone hb)

theorem q_int (a : ℝ) : Integrable (q a) := by
  have hb := (q_tail (-a) (-1)).comp_neg
  rw [Set.neg_Ioi,neg_neg] at hb
  simp only [q_mirror] at hb
  have ht := hb.union (q_tail a 0)
  rwa [show Iio (1:ℝ) ∪ Ioi 0 = univ by
        ext t
        simp only [mem_union,mem_Iio,mem_Ioi,mem_univ,iff_true]
        by_cases h : t < 1
        · exact Or.inl h
        exact Or.inr (by linarith),
    integrableOn_univ] at ht

theorem g_dom (a b z : ℝ) : 2*g a b z ≤ q a z + q b z := by
  have h0 : g a b z^2 ≤ q a z * q b z := by
    rw [q_pair]
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [c_ge a b])
  by_contra! hl
  have hp : 0 < 2*g a b z+(q a z+q b z) :=
    add_pos (mul_pos (by norm_num) (g_pos _ _ _)) (add_pos (q_pos _ _) (q_pos _ _))
  linarith only [sq_nonneg (q a z-q b z),h0,mul_pos hp (sub_pos.mpr hl)]

theorem g_int (a b : ℝ) : Integrable (g a b) := by
  apply ((q_int a).add (q_int b)).mono' (g_cont a b).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  simp only [norm_eq_abs,abs_of_pos (g_pos a b z), Pi.add_apply]
  linarith only [g_dom a b z,g_pos a b z]

theorem T_int (a b : ℝ) : Integrable (Sig.T a b) := by
  apply ((g_int a b).const_mul 2).mono' (T_cont a b).aestronglyMeasurable
  exact Eventually.of_forall fun z => by simpa only [norm_eq_abs] using T_abs a b z

theorem int_mul_q {f : ℝ → ℝ} (hf : Integrable f) (a : ℝ) :
    Integrable (fun z => f z * q a z) := by
  apply hf.mul_bdd (c := 1/8) (q_cont a).aestronglyMeasurable
  exact Eventually.of_forall fun z => by rw [norm_eq_abs,abs_of_pos (q_pos a z)];exact q_le a z

theorem speed_int (a b : ℝ) : Integrable (speed a b) := by
  have h1 := int_mul_q ((q_int a).const_mul 4) b
  have h2 : Integrable (fun z => g a b z*baseSlope a b z) := by
    apply (g_int a b).mul_bdd (c := 1) (base_cont a b).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    rw [norm_eq_abs,abs_le,baseSlope]
    constructor <;> linarith [q_pos a z,q_pos b z,q_le a z,q_le b z]
  exact h1.sub h2

theorem speed_zero (a b : ℝ) : (∫ z : ℝ, speed a b z) = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable (T_has a b) (speed_int a b) (T_int a b)

theorem h_diff (n : ℕ) (r : Marks) : Differentiable ℝ (h n r) :=
  fun z => (h_has n r z).differentiableAt

theorem h_speed (n : ℕ) (r : Marks) : deriv (h n r) = Sig.slope n r :=
  funext fun z => (h_has n r z).deriv

theorem h_reg (n : ℕ) (r : Marks) : Continuous (deriv (h n r)) := by
  rw [h_speed]
  exact slope_cont n r

theorem excess_pos (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) (r : Marks) (z : ℝ) :
    0 ≤ excess (h n r) (r i) (r j) z := by
  have hsub : ({i,j} : Finset ℕ) ⊆ Finset.range (n+1) := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rw [Finset.mem_range]
    rcases ht with rfl | rfl <;> omega
  have he := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => q (r t) z) hsub
    (fun k _ _ => (q_pos _ _).le)
  rw [Finset.sum_insert (by simpa using hij),Finset.sum_singleton] at he
  rw [excess,h_speed,baseSlope,Sig.slope]
  linarith only [he]

theorem g_speed_int (a b : ℝ) (n : ℕ) (r : Marks) :
    Integrable (fun z => g a b z * deriv (h n r) z) := by
  have hf := integrable_finsetSum (Finset.range (n+1))
    (f := fun i z => g a b z*q (r i) z) (fun i _ => int_mul_q (g_int a b) (r i))
  apply ((g_int a b).sub (hf.const_mul 4)).congr
  apply Eventually.of_forall
  intro z
  simp only [Pi.sub_apply,h_speed,Sig.slope, ← Finset.mul_sum]
  ring

variable {H : ℝ → ℝ} {U : Family I} {V : Family K}

theorem weight_int {f : ℝ → ℝ} (h0 : Continuous H) (hf : Continuous f)
    (fi : Integrable f) (U : Family I) (V : Family K) :
    Integrable (fun z => f z * weight U V H z) := by
  have hu := integrable_finsetSum (Finset.univ : Finset I)
    (f := fun k z => U.γ k * (window (U.x k) (U.y k) z * (f z * (2+H (U.x k)-H z))))
    (fun k _ => (win_int (hf.mul (continuous_const.sub h0)) _ _).const_mul _)
  have hv := integrable_finsetSum (Finset.univ : Finset K)
    (f := fun k z => V.γ k * (window (V.x k) (V.y k) z * (f z * (2+H z-H (V.y k)))))
    (fun k _ => (win_int (hf.mul ((continuous_const.add h0).sub continuous_const)) _ _).const_mul _)
  apply ((fi.sub hu).sub hv).congr
  apply Eventually.of_forall
  intro z
  simp only [Pi.sub_apply,weight,coef,mul_sub,mul_one,Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  exact Finset.sum_congr rfl fun k _ => by ring

theorem gap_int (n : ℕ) (r : Marks) (U : Family I) (V : Family K) (a b : ℝ) :
    Integrable (fun z => g a b z * weight U V (h n r) z * deriv (h n r) z) := by
  apply (weight_int (h_cont n r) ((g_cont a b).mul (h_reg n r)) (g_speed_int a b n r) U V).congr
  exact Eventually.of_forall fun z => by simp only [Pi.mul_apply];ring

theorem response_int {u : I → ℝ} {v : K → ℝ} (h0 : Continuous H) (hu : Choice U u) (hv : Choice V v) (a b : ℝ) :
    Integrable (fun z => q a z * response U V H b u v z) := by
  have hi := weight_int h0 ((q_cont a).mul (q_cont b)) (int_mul_q (q_int a) b) U V
  have ht := integrable_finsetSum (Finset.univ : Finset I)
    (f := fun k z => q b (U.x k)*(q a z * topFactor U H u k z))
    (fun k _ => (tf_int hu (q_cont a) k).const_mul _)
  have hb := integrable_finsetSum (Finset.univ : Finset K)
    (f := fun k z => q b (V.y k)*(q a z * botFactor V H v k z))
    (fun k _ => (bf_int hv (q_cont a) k).const_mul _)
  apply (((hi.add ht).add hb).const_mul 4).congr
  apply Eventually.of_forall
  intro z
  simp only [Pi.mul_apply,Pi.add_apply,response,mul_add]
  have ht' : q a z * (∑ k, q b (U.x k)*topFactor U H u k z) =
      ∑ k, q b (U.x k)*(q a z * topFactor U H u k z) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hb' : q a z * (∑ k, q b (V.y k)*botFactor V H v k z) =
      ∑ k, q b (V.y k)*(q a z * botFactor V H v k z) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [mul_left_comm (q a z) 4, mul_left_comm (q a z) 4, ht',hb']
  ring

end Transpose.Robin.Pay
