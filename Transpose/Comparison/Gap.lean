module

public import Transpose.Comparison.Average
public import Transpose.Comparison.Weak.Gap

@[expose] public section

/-! Cancel the score gap at a tie before estimating the averaging error.
This gives the factor 6δ without dividing by K or by the separation. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paper
open Real Weak Robin.Bridge
variable {n i j : ℕ} {r s : Marks} {a b u v t δ : ℝ} {f g : Marks → ℝ}

/-- A quadratic truncation of the exponential suffices for t ≤ K t. -/
theorem le_kernel (ht : 0 ≤ t) : t ≤ K t := by
  have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ t/2 by linarith) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at hs
  have ha : 1+t/2+t^2/8 ≤ exp (t/2) := by linarith only [hs]
  have hb : 1-t/2+t^2/8 ≤ exp (t/2)-t := by linarith only [ha]
  have hc : 0 ≤ 1-t/2+t^2/8 := by linarith only [sq_nonneg (t-2)]
  have he : exp (t/2) * exp (-(t/2)) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  rw [K,le_sub_comm]
  apply (mul_le_mul_iff_right₀ (exp_pos (t/2))).mp
  rw [he]
  refine le_trans ?_ (mul_le_mul ha hb hc (exp_pos _).le)
  linarith only [sq_nonneg (t^2)]

private theorem kernel_error (hd : 0 < δ) (hu : δ ≤ 1) (ht : 0 ≤ t) (hv : |v| ≤ δ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (he : |a-b| ≤ (5/2)*t) :
    |K (v+t)*a - K v*b| ≤ K t*(a+6*δ) := by
  rw [show K (v+t)*a-K v*b = (K (v+t)-K v)*a+K v*(a-b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg ha,abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (K_delta hd.le hu hv ht) ha)
    (mul_le_mul (K_small hd.le hu hv) he (abs_nonneg _) (by positivity))).trans ?_
  have hk := K_nonneg ht
  linarith only [mul_le_mul_of_nonneg_left (le_kernel ht) hd.le,
    mul_le_mul_of_nonneg_left ha' (mul_nonneg hd.le hk)]

theorem tied_error (hd : 0 < δ) (hu : δ ≤ 1) (hi : i ≤ n) (hj : j ≤ n)
    (hij : i ≠ j) (ht : 0 ≤ r j-r i) (hs : Box r δ (ids n) s) :
    |(scoreAt n j s - scoreAt n i s) -
      (scoreAt n j (shift s j (-(r j-r i))) - scoreAt n i (shift s j (-(r j-r i))))| ≤
        K (r j-r i)*(gapAt n i j s + 6*δ) := by
  let t := r j-r i
  let z := shift s j (-t)
  let v := s j-s i-t
  have hh : z j-z i = v := by simp [z,shift,hij,v]; ring
  change |(P n s j-P n s i)-(P n z j-P n z i)| ≤ _
  rw [W_gap,W_gap,hh]
  have hv : |v| ≤ δ := hs.gap (ids_mem.mpr hi) (ids_mem.mpr hj)
  have hz : Near n s z t := by
    simpa only [z,abs_of_nonneg (show 0 ≤ t from ht),shift_zero,sub_neg_eq_add,zero_add]
      using near_shift n s j 0 (-t)
  rw [show K (s j-s i) = K (v+t) by simp [v]]
  exact kernel_error hd hu ht hv (W_unit n s i j).1 (W_unit n s i j).2 (W_uniform hi hj hz)

private theorem cube_abs_le (hf : Lip n a f) (hg : Lip n b g)
    (hd : 0 < δ) (h : ∀ s, Box r δ (ids n) s → |f s| ≤ g s) :
    |cube δ (ids n) f r| ≤ cube δ (ids n) g r := by
  refine abs_le.mpr ⟨?_,cube_mono_box hf hg hd (ids_nd n)
    (fun s hs => (abs_le.mp (h s hs)).2)⟩
  have hs := cube_mono_box ((lip_const n 0).sub hf) hg hd (ids_nd n) (r := r)
    (fun s hs => by simpa only [zero_sub] using neg_le.mp (abs_le.mp (h s hs)).1)
  rw [cube_sub (lip_const n 0) hf hd,cube_const hd,zero_sub] at hs
  exact neg_le.mp hs

private theorem cube_abs_linear (hf : Lip n a f) (hg : Lip n b g)
    (hd : 0 < δ) (h : ∀ s, Box r δ (ids n) s → |f s| ≤ t*(g s+u)) :
    |cube δ (ids n) f r| ≤ t*(cube δ (ids n) g r+u) := by
  have hk := hg.sub (lip_const n (-u))
  have hl : Lip n (|t| * (b+0)) (fun s => t*(g s- -u)) := by
    intro x y c he
    rw [← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk he) (abs_nonneg _)
  have he := cube_abs_le hf hl hd (r := r) (fun s hs => by
    simpa only [sub_neg_eq_add] using h s hs)
  rw [cube_mul,cube_sub hg (lip_const n (-u)) hd,cube_const hd,sub_neg_eq_add] at he
  exact he

/-- Average the pointwise comparison against the same shifts at a tie,
then use the exact bound on the averaged normalized gap. -/
theorem averaged_error (hd : 0 < δ) (hu : δ ≤ 1) (hi : i ≤ n) (hj : j ≤ n)
    (hij : i ≠ j) (ht : 0 ≤ r j-r i) :
    |mean n δ (scoreAt n j) r - mean n δ (scoreAt n i) r| ≤ K (r j-r i) *
      (√(slope n δ (scoreAt n i) j r * slope n δ (scoreAt n j) i r)+6*δ) := by
  have ha := (P_nice hi).lip
  have hb := (P_nice hj).lip
  let t := r j-r i
  have he : shift r j (-t) i = shift r j (-t) j := by simp [shift,hij,t]
  have hv := mean_tie ha hd hi hj (fun s => P_swap s hi hj) he
  have hh := cube_abs_linear ((hb.sub ha).sub ((hb.sub ha).move j (-t)))
    (gap_lipschitz hi hj) hd (r := r) (t := K t) (u := 6*δ)
    (fun _ hs => tied_error hd hu hi hj hij ht hs)
  rw [cube_sub (hb.sub ha) ((hb.sub ha).move j (-t)) hd,
    ← cube_move δ (ids n) (fun s => P n s j - P n s i),
    cube_sub hb ha hd,cube_sub hb ha hd] at hh
  unfold mean at hv
  rw [hv,sub_self,sub_zero] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (K_nonneg ht))
  exact add_le_add_left (cube_comparison_gap r hi hj hij hd) _

end Transpose.Paper
