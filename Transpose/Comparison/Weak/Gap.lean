module

public import Transpose.Comparison.Weak.K
public import Transpose.Comparison.Weak.Swap
public import Transpose.Comparison.Weak.Edge

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

variable {c : ℝ} (S : WeakSmooth c)

theorem Box.gap {l : List ℕ} (h : Box r δ l s) (hi : i ∈ l) (hj : j ∈ l) :
    |s j - s i - (r j - r i)| ≤ δ := by
  have ha := h i
  have hb := h j
  simp [hi,hj] at ha hb
  rw [abs_le]
  constructor <;> linarith

theorem point_delta (hd : 0 < δ) (hd' : δ ≤ 1) (hi : i ≤ n) (hj : j ≤ n)
    (ht : 0 ≤ r j-r i) (hs : Box r δ (ids n) s) :
    |(point S n j s - point S n i s) -
     (point S n j (shift s j (-(r j-r i))) - point S n i (shift s j (-(r j-r i))))| ≤
       K (r j-r i)*(S.W n r i j + 7*coeff S n*δ) := by
  by_cases he : i = j
  · subst j
    simp [K]
  let t := r j-r i
  let v := shift s j (-t)
  let x := s j-s i-t
  have hh : v j - v i = x := by simp [v,shift,he,x]; ring
  change |(S.P n s j-S.P n s i)-(S.P n v j-S.P n v i)| ≤ _
  rw [S.gap _ hi hj,S.gap _ hi hj,hh]
  have hx : |x| ≤ δ := hs.gap (ids_mem.mpr hi) (ids_mem.mpr hj)
  have hdv : Near n s v t := by
    simpa only [v,abs_of_nonneg ht,abs_of_nonneg (show 0 ≤ t from ht),
      shift_zero,sub_neg_eq_add,zero_add] using near_shift n s j 0 (-t)
  have he' : K (s j-s i) = K (x+t) := by simp [x]
  rw [he']
  exact K_product hd.le hd' ht hx (S.unit _ hi hj).1 (S.unit _ hi hj).2
    (coeff_ge S n) (S.regular _ _ hi hj (hs.near hd _)) (S.regular _ _ hi hj hdv)

theorem point_gap (hd : 0 < δ) (hd' : δ ≤ 1) (hi : i ≤ n) (hj : j ≤ n)
    (ht : 0 ≤ r j-r i) :
    |mean n δ (point S n j) r - mean n δ (point S n i) r| ≤
      K (r j-r i)*(S.W n r i j + 7*coeff S n*δ) := by
  have ha := (point_nice S hi).lip
  have hb := (point_nice S hj).lip
  let t := r j-r i
  have he : shift r j (-t) i = shift r j (-t) j := by
    by_cases hij : i=j
    · rw [hij]
    simp [shift,hij,t]
  have hv := mean_tie ha hd hi hj (fun s => S.swap s hi hj) he
  have hh := cube_abs ((hb.sub ha).sub ((hb.sub ha).move j (-t))) hd (ids_nd n)
    (fun _ hs => point_delta S hd hd' hi hj ht hs)
  rw [cube_sub (hb.sub ha) ((hb.sub ha).move j (-t)) hd,
    ← cube_move δ (ids n) (fun s => point S n j s - point S n i s),
    cube_sub hb ha hd,cube_sub hb ha hd] at hh
  unfold mean at hv ⊢
  rw [hv,sub_self,sub_zero] at hh
  exact hh

theorem point_error (hd : 0 < δ) (hd' : δ ≤ 1) (hi : i ≤ n) (hj : j ≤ n)
    (hij : i ≠ j) (ht : 0 ≤ r j-r i) :
    |mean n δ (point S n j) r - mean n δ (point S n i) r| ≤ K (r j-r i) *
      (√(slope n δ (point S n i) j r * slope n δ (point S n j) i r)+9*coeff S n*δ) := by
  refine (point_gap S hd hd' hi hj ht).trans ?_
  exact mul_le_mul_of_nonneg_left
    (by linarith only [smooth_square S hd hd' hi hj hij r]) (K_nonneg ht)

end Transpose.Weak
