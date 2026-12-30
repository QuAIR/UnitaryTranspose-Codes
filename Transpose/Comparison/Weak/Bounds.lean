module

public import Transpose.Comparison.Weak.Mix

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

variable {c w ε : ℝ} (S : WeakSmooth c)

theorem mixed_high (hi : i ≤ n) (hw : 0 < w) (hu : w ≤ 1) (r : Marks) :
    mixed S n w i r ≤ r i := by
  have ha : point S n i r ≤ r i := S.high _ hi
  unfold mixed blend
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left (guard_high n i r) hw.le]

theorem mixed_low (hc : 0 ≤ c) (hi : i ≤ n) (hw : 0 < w) (hu : w ≤ 1)
    (r : Marks) :
    r i - c*N n - 3*w*N n*width n ≤ mixed S n w i r := by
  have ha : r i-c*N n ≤ point S n i r := S.low _ hi
  have hn := N_pos n
  unfold mixed blend
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left (guard_low n i r) hw.le,show 0 ≤ w*c*N n by positivity]

theorem smoothed_low (hc : 0 ≤ c) (hi : i ≤ n) (hd : 0 < δ) (hw : 0 < w)
    (hu : w ≤ 1) (hp : 3*w*N n*width n+δ ≤ ε*N n) (r : Marks) :
    r i - (c+ε)*N n ≤ mean n δ (mixed S n w i) r - δ := by
  apply le_sub_iff_add_le.mpr
  apply cube_lower (mixed_nice S hi hw hu).lip hd (ids_nd n)
  intro s hs
  have hv := hs i
  simp [ids_mem,hi] at hv
  linarith only [hv.1,mixed_low S hc hi hw hu s,hp]

theorem smoothed_high (hi : i ≤ n) (hd : 0 < δ) (hw : 0 < w)
    (hu : w ≤ 1) (r : Marks) : mean n δ (mixed S n w i) r - δ ≤ r i := by
  apply sub_le_iff_le_add.mpr
  apply cube_upper (mixed_nice S hi hw hu).lip hd (ids_nd n)
  intro s hs
  have hv := hs i
  simp [ids_mem,hi] at hv
  exact (mixed_high S hi hw hu s).trans hv.2

theorem smoothed_drop (h : Nice n f) (hd : 0 < δ) (hj : j ≤ n)
    (ht : ∀ k ≤ n, k ≠ j → r k = s k) (hle : s j ≤ r j) :
    0 ≤ mean n δ f r - mean n δ f s ∧
    mean n δ f r - mean n δ f s ≤ r j - s j ∧
    |mean n δ f r - mean n δ f s - slope n δ f j r * (r j - s j)| ≤
      2/δ*(r j - s j)^2 := by
  have hh := h.mean hd
  have he : ∀ k ≤ n, shift r j (-(r j - s j)) k = s k := by
    intro k hk
    by_cases hkj : k = j
    · subst k
      simp [shift]
    simp [shift,hkj,ht k hk hkj]
  have hp := sub_nonneg.mpr hle
  refine ⟨sub_nonneg.mpr (hh.mono (fun k hk => ?_)),?_,?_⟩
  · by_cases hkj : k = j
    · rwa [hkj]
    exact (ht k hk hkj).ge
  · have hs : Near n r s (r j-s j) := by
      intro k hk
      by_cases hkj : k = j
      · simp [hkj,abs_of_nonneg hp]
      simpa only [ht k hk hkj,sub_self,abs_zero] using hp
    simpa only [one_mul] using (abs_le.mp (hh.lip hs)).2
  have hs : mean n δ f (shift r j (-(r j - s j))) = mean n δ f s := by
    exact le_antisymm (hh.mono (fun k hk => (he k hk).le))
      (hh.mono (fun k hk => (he k hk).ge))
  rw [← hs]
  exact mean_drop h hd r hj hp

end Transpose.Weak
