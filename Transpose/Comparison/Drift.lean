module

public import Transpose.Comparison.Plane
public import Transpose.Comparison.Weak.Bounds
public import Transpose.Comparison.Weak.Swap

@[expose] public section

/-! A common linear drift, normalized by the number of marks.

The radius of the log-odds cube only enters the price estimate. All
increment and regularity statements below hold on the whole space. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paper
open Weak Robin.Bridge
variable {n i j : ℕ} {r s : Marks} {θ : ℝ}

def faceScale (θ : ℝ) := θ^2 / 64
def drift (θ : ℝ) := θ^2 / 10
def normalizer (θ : ℝ) (n : ℕ) := 1 + N n * drift θ
def supportSum (θ : ℝ) (n : ℕ) (r : Marks) :=
  ∑ k ∈ Finset.range (n+1), (r k - 4/θ)

/-- Regularized scores, defined globally. -/
def score (θ : ℝ) (n : ℕ) (r : Marks) (i : ℕ) :=
  (mean n (faceScale θ) (scoreAt n i) r - faceScale θ + drift θ * supportSum θ n r) /
    normalizer θ n

/-- The coordinate response is an opposite-face difference plus the common slope. -/
def response (θ : ℝ) (n : ℕ) (r : Marks) (i j : ℕ) :=
  (slope n (faceScale θ) (scoreAt n i) j r + drift θ) / normalizer θ n

theorem faceScale_pos (h : 0 < θ) : 0 < faceScale θ := by unfold faceScale; positivity

theorem faceScale_le_one (h : 0 < θ) (hu : θ ≤ 1) : faceScale θ ≤ 1 := by
  unfold faceScale
  linarith only [pow_le_one₀ h.le hu (n := 2)]

theorem faceScale_bound (h : 0 < θ) : 2 / faceScale θ = 128 / θ^2 := by
  unfold faceScale
  field_simp
  ring

theorem drift_nonneg (θ : ℝ) : 0 ≤ drift θ := by unfold drift; positivity

theorem drift_margin (θ : ℝ) : 6 * faceScale θ ≤ drift θ := by
  unfold faceScale drift
  linarith only [sq_nonneg θ]

theorem normalizer_bound (θ : ℝ) (n : ℕ) : 1 + drift θ ≤ normalizer θ n :=
  add_le_add_right (le_mul_of_one_le_left (drift_nonneg θ) (N_one n)) _

theorem normalizer_one (θ : ℝ) (n : ℕ) : 1 ≤ normalizer θ n :=
  (le_add_of_nonneg_right (drift_nonneg θ)).trans (normalizer_bound θ n)

theorem normalizer_pos (θ : ℝ) (n : ℕ) : 0 < normalizer θ n :=
  zero_lt_one.trans_le (normalizer_one θ n)

private theorem support_bounds (hi : i ≤ n) (hr : ∀ k ≤ n, |r k| ≤ 2/θ) :
    0 ≤ N n * r i - supportSum θ n r ∧
      N n * r i - supportSum θ n r ≤ N n * (8/θ) := by
  have hb (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
      0 ≤ r i-(r k-4/θ) ∧ r i-(r k-4/θ) ≤ 8/θ := by
    have ha := abs_le.mp (hr i hi)
    have hc := abs_le.mp (hr k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    simp only [div_eq_mul_inv] at ha hc ⊢
    constructor <;> linarith only [ha.1,ha.2,hc.1,hc.2]
  have hl := Finset.sum_nonneg (s := Finset.range (n+1)) (fun k hk => (hb k hk).1)
  have hu := Finset.sum_le_sum (s := Finset.range (n+1)) (fun k hk => (hb k hk).2)
  simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,N,supportSum] using And.intro hl hu

theorem support_difference (θ : ℝ) (hj : j ≤ n)
    (he : ∀ k ≤ n, k ≠ j → r k = s k) :
    supportSum θ n r - supportSum θ n s = r j-s j := by
  rw [supportSum,supportSum,← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem j
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
  · exact sub_sub_sub_cancel_right _ _ _
  intro k hk hkj
  rw [he k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hkj,sub_self]

theorem averaged_price (h : 0 < θ) (hi : i ≤ n) (r : Marks) :
    r i - 4*N n ≤ mean n (faceScale θ) (scoreAt n i) r ∧
    mean n (faceScale θ) (scoreAt n i) r ≤ r i + faceScale θ := by
  have hf := (P_nice hi).lip
  constructor
  · apply cube_lower hf (faceScale_pos h) (ids_nd n)
    intro s hs
    have hb := hs i
    simp [ids_mem,hi] at hb
    exact (sub_le_sub hb.1 le_rfl).trans (P_bounds n s i).1
  apply cube_upper hf (faceScale_pos h) (ids_nd n)
  intro s hs
  have hb := hs i
  simp [ids_mem,hi] at hb
  exact (P_bounds n s i).2.trans hb.2

private theorem price_budget (h : 0 < θ) (hu : θ ≤ 1) (n : ℕ) :
    faceScale θ + drift θ * (N n * (8/θ)) ≤ θ * N n := by
  have he : drift θ * (N n * (8/θ)) = 4/5 * θ * N n := by
    unfold drift
    field_simp
    ring
  rw [he,faceScale]
  linarith only [mul_le_mul_of_nonneg_left hu h.le,
    mul_le_mul_of_nonneg_left (N_one n) h.le,h]

theorem score_price (h : 0 < θ) (hu : θ ≤ 1) (hi : i ≤ n)
    (hr : ∀ k ≤ n, |r k| ≤ 2/θ) :
    r i - (4+θ)*N n ≤ score θ n r i ∧ score θ n r i ≤ r i := by
  obtain ⟨ha,hb⟩ := averaged_price h hi r
  obtain ⟨hl,hk⟩ := support_bounds hi hr
  have hp := normalizer_pos θ n
  rw [score,le_div_iff₀ hp,div_le_iff₀ hp,normalizer]
  constructor
  · linarith only [ha,mul_le_mul_of_nonneg_left hk (drift_nonneg θ),price_budget h hu n,
      mul_nonneg (show 0 ≤ 4+θ by positivity)
        (mul_nonneg (sq_nonneg (N n)) (drift_nonneg θ))]
  linarith only [hb,mul_nonneg (drift_nonneg θ) hl]

theorem response_unit (h : 0 < θ) (hi : i ≤ n) (r : Marks) (j : ℕ) :
    0 ≤ response θ n r i j ∧ response θ n r i j ≤ 1 := by
  have hx := (P_nice hi).slope_unit (faceScale_pos h) j r
  have hp := normalizer_pos θ n
  exact ⟨div_nonneg (add_nonneg hx.1 (drift_nonneg θ)) hp.le,
    (div_le_one hp).mpr ((add_le_add_left hx.2 _).trans (normalizer_bound θ n))⟩

theorem response_change (h : 0 < θ) (hi : i ≤ n) (hj : j ≤ n) (r : Marks) :
    |response θ n r i j - response θ n r j i| ≤ 128/θ^2 * |r j-r i| := by
  have hx := slope_change (P_nice hi) (faceScale_pos h) hi hj
    (g := scoreAt n j) (fun s => P_swap s hi hj) r
  rw [response,response,← sub_div,add_sub_add_right_eq_sub,abs_div,
    abs_of_pos (normalizer_pos θ n),← faceScale_bound h]
  exact (div_le_self (abs_nonneg _) (normalizer_one θ n)).trans hx

theorem score_drop (h : 0 < θ) (hi : i ≤ n) (hj : j ≤ n)
    (he : ∀ k ≤ n, k ≠ j → r k = s k) (hle : s j ≤ r j) :
    0 ≤ score θ n r i - score θ n s i ∧
      score θ n r i - score θ n s i ≤ r j - s j ∧
      |score θ n r i - score θ n s i - response θ n r i j * (r j - s j)| ≤
        128/θ^2 * (r j - s j)^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := smoothed_drop (P_nice hi) (faceScale_pos h) hj he hle
  have hp := normalizer_pos θ n
  have hx := sub_nonneg.mpr hle
  rw [score,score,← sub_div,add_sub_add_comm,sub_sub_sub_cancel_right,
    ← mul_sub,support_difference θ hj he]
  refine ⟨div_nonneg (add_nonneg h₁ (mul_nonneg (drift_nonneg θ) hx)) hp.le,?_,?_⟩
  · rw [div_le_iff₀ hp]
    linarith only [h₂,mul_le_mul_of_nonneg_left (normalizer_bound θ n) hx]
  rw [response,div_mul_eq_mul_div,← sub_div,add_mul,add_sub_add_right_eq_sub,
    abs_div,abs_of_pos hp,← faceScale_bound h]
  exact (div_le_self (abs_nonneg _) (normalizer_one θ n)).trans h₃

open MeasureTheory

/-- Opposite faces give the actual partial derivative of the cube average. -/
theorem mean_partial {δ : ℝ} {f : Marks → ℝ} (hf : Nice n f) (hd : 0 < δ)
    (r : Marks) (hj : j ≤ n) :
    HasDerivAt (fun t : ℝ => mean n δ f (shift r j t)) (slope n δ f j r) 0 := by
  let g := cube δ ((ids n).erase j) f
  let G := fun x => g (shift r j x)
  let I := fun x : ℝ => ∫ z in (0:ℝ)..x, G z
  have hc : Continuous G := (hf.lip.cube hd _).cont r j
  have hi (x y : ℝ) := hc.intervalIntegrable (μ := volume) x y
  have hdI (x : ℝ) : HasDerivAt I (G x) x :=
    intervalIntegral.integral_hasDerivAt_right (hi 0 x)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : (fun t : ℝ => mean n δ f (shift r j t)) =
      fun t => (I (t+δ)-I t)/δ := by
    rw [mean_one hf.lip hd hj]
    ext t
    change (∫ z in (0:ℝ)..δ, g (shift (shift r j t) j z))/δ = _
    have hx : (fun z => g (shift (shift r j t) j z)) = fun z => G (z+t) := by
      ext z
      simp only [G,shift_shift,add_comm t]
    rw [hx,intervalIntegral.integral_comp_add_right,zero_add,add_comm δ t]
    exact congrArg (fun x : ℝ => x/δ)
      (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (t+δ))))
  rw [he]
  have hv := (hdI (0+δ)).comp 0 ((hasDerivAt_id' (0:ℝ)).add_const δ)
  simpa only [Function.comp_def,zero_add,mul_one,G,shift_zero,Weak.slope,Weak.jump,g] using!
    (hv.sub (hdI 0)).div_const δ

/-- J is the coordinate derivative of the explicit witness. -/
theorem score_partial (h : 0 < θ) (r : Marks) (hi : i ≤ n) (hj : j ≤ n) :
    HasDerivAt (fun t : ℝ => score θ n (shift r j t) i) (response θ n r i j) 0 := by
  have hs : (fun t : ℝ => supportSum θ n (shift r j t)) =
      fun t => supportSum θ n r + t := by
    ext t
    have he := support_difference θ hj (r := shift r j t) (s := r)
      (fun k _ hk => by simp [shift,hk])
    rw [show shift r j t j = r j + t by simp [shift]] at he
    linarith only [he]
  have hl : HasDerivAt (fun t : ℝ => supportSum θ n (shift r j t)) 1 0 := by
    rw [hs]
    exact (hasDerivAt_id' (0:ℝ)).const_add _
  have hm := mean_partial (P_nice hi) (faceScale_pos h) r hj
  simpa only [score,response,scoreAt,mul_one] using!
    (((hm.sub_const (faceScale θ)).add (hl.const_mul (drift θ))).div_const (normalizer θ n))

/-- The dimension-free bound applies to arbitrary simultaneous changes
of coordinates as well as to transpositions. -/
theorem response_lipschitz (h : 0 < θ) (hi : i ≤ n) (j : ℕ) :
    Lip n (128/θ^2) (fun s => response θ n s i j) := by
  intro r s u he
  change |response θ n r i j - response θ n s i j| ≤ _
  rw [response,response,← sub_div,add_sub_add_right_eq_sub,abs_div,
    abs_of_pos (normalizer_pos θ n),← faceScale_bound h]
  exact (div_le_self (abs_nonneg _) (normalizer_one θ n)).trans
    ((P_nice hi).slope (faceScale_pos h) j he)

end Transpose.Paper
