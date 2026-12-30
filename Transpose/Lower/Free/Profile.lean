module

public import Transpose.Lower.Free.Basic

@[expose] public section

/-! Endpoint estimates for a fractional-linear coordinate on truncated
content. The comparisons may be established on real coordinates first,
without fixing the constants for the two endpoint inequalities. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells.LowFree
variable {d q A B : ℕ} {C η R L W x : ℝ}

theorem log_squeeze (hx : 0 < x) (hR : 0 < R) (hW : R ≤ W) :
    min (Real.log x) (Real.log R) - 1 ≤ Real.log (min x W / (1 + min x W / R)) := by
  have hw := hR.trans_le hW
  have hy := lt_min hx hw
  have ht : min x R / 2 ≤ min x W / (1 + min x W / R) := by
    rw [le_div_iff₀ (by positivity : 0 < 1 + min x W / R)]
    have h₀ := min_le_min_left x hW
    have hz := mul_le_mul_of_nonneg_right (min_le_right x R)
      (div_pos hy hR).le
    rw [mul_div_cancel₀ _ hR.ne'] at hz
    linarith
  have hu := Real.log_le_log (by positivity) ht
  rw [Real.log_div (lt_min hx hR).ne' (by norm_num : (2:ℝ) ≠ 0)] at hu
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  rcases le_total x R with h|h
  · rw [min_eq_left h] at hu
    linarith [min_le_left (Real.log x) (Real.log R)]
  rw [min_eq_right h] at hu
  linarith [min_le_right (Real.log x) (Real.log R)]

theorem cap_le_M (_hd : 0 < d) (hl : 2 ≤ Real.log d) (hB : 1 ≤ B) :
    cap d B ≤ M d := by
  unfold cap M
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by linarith)
  simpa using pow_le_pow_right₀ (by linarith : 1 ≤ Real.log d) hB

def profile (d A B : ℕ) (h : Columns) (i : ℕ) : ℝ :=
  let y := min ((d:ℝ)+pad d A+ct h i) (M d)
  Real.log (y / (1 + y / cap d B))

theorem profile_lower (hd : 0 < d) (hl : 2 ≤ Real.log d) (hB : 1 ≤ B)
    {h : Columns} (v : Valid d h) (i : ℕ) :
    min (Real.log ((d:ℝ)+pad d A+ct h i)) (Real.log (cap d B)) - 1 ≤ profile d A B h i :=
  log_squeeze (content_pos v i (pad_pos hl A)) (cap_pos hd hl B) (cap_le_M hd hl hB)

theorem profile_seed (hd : 0 < d) (hl : 2 ≤ Real.log d) (A B : ℕ) :
    profile d A B (seed d) 0 ≤ Real.log (pad d A) + 1 := by
  have he : (d:ℝ) + pad d A + ct (seed d) 0 = pad d A + 1 := by
    simp only [ct,seed,ite_true,Nat.cast_zero,Nat.cast_sub (show 1 ≤ d by omega),Nat.cast_one]
    ring
  have hp := pad_pos hl A
  have hr := cap_pos hd hl B
  have hm := M_pos hd hl
  have hp₁ : 1 ≤ pad d A := one_le_pow₀ (by linarith)
  let y := min (pad d A + 1) (M d)
  have hy : 0 < y := by unfold y; positivity
  have hy₁ : y / (1 + y / cap d B) ≤ pad d A * 2 := by
    refine (div_le_self hy.le (by linarith [(div_pos hy hr)])).trans ?_
    linarith [show y ≤ pad d A + 1 from min_le_left _ _]
  unfold profile
  rw [he]
  have hz := Real.log_le_log (by positivity) hy₁
  rw [Real.log_mul hp.ne' (by norm_num : (2:ℝ) ≠ 0)] at hz
  exact hz.trans (add_le_add_right
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)] : Real.log 2 ≤ 1) _)

theorem Bridge.of_profile (hd : 0 < d) (hl : 2 ≤ Real.log d) (hB : 1 ≤ B)
    {V : Potential} (hV : Dual d q V)
    (h0 : V (seed d) 0 ≤ profile d A B (seed d) 0 + C + η * Real.log d)
    (ht : ∀ {h i}, Level d q h → Legal d h i →
      profile d A B h i - (4+η)*((count d q:ℝ)+1) - C - η * Real.log d ≤ V h i) :
    Bridge d q A B (C+1) η := by
  refine ⟨V,hV,by linarith [profile_seed hd hl A B],?_⟩
  intro h i v hi
  linarith [ht v hi, profile_lower (A := A) hd hl hB v.toValid i]

end Transpose.Cells.LowFree
