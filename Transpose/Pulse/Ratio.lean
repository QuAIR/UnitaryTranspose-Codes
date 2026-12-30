module

public import Transpose.Pulse.Basic

@[expose] public section

/-! A finite list of ratios. Index L represents time zero. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Pulse

/-- All quantities used in the subsequent perturbation bound. -/
structure Ramp (L J : ℕ) (r : ℝ) (w : ℕ → ℝ) : Prop where
  length : 4 ≤ (L:ℝ)
  defining : ((L:ℝ) + 2) * r = L
  pos : 0 < r
  lt_one : r < 1
  power : 1/16 ≤ r^L
  lower : ∀ i, r ≤ w i
  upper : ∀ i, r * w i ≤ 1
  bounded : ∀ i, w i ≤ 2
  mono : Monotone w
  head : ∀ i, i ≤ L → w i = r
  tail : ∀ i, L + J ≤ i → r * w i = 1
  slow : ∀ i j, i ≤ j → j ≤ i + L →
    (L:ℝ) * (w j - w i) ≤ (1 / (L:ℝ) + ((L:ℝ) * (w j - 1))^2) / 268435456

private def chart (n x : ℝ) := n*x / (1 + n*|x|)

private theorem chart_range {n : ℝ} (hn : 0 < n) (x : ℝ) :
    -1 < chart n x ∧ chart n x < 1 := by
  have hd : 0 < 1 + n*|x| := by positivity
  unfold chart
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor
  · nlinarith [neg_le_abs x]
  · nlinarith [le_abs_self x]

private theorem chart_step {n x y : ℝ} (hn : 0 < n) (hxy : x ≤ y) :
    n*(y-x) ≤ (chart n y - chart n x) * ((1 + n*|x|) * (1 + n*|y|)) := by
  have hx : 0 < 1 + n*|x| := by positivity
  have hy : 0 < 1 + n*|y| := by positivity
  have h : 0 ≤ y*|x| - x*|y| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (h.trans hxy)]
      nlinarith
    rcases le_total y 0 with k | k
    · rw [abs_of_nonpos h, abs_of_nonpos k]
      nlinarith
    · rw [abs_of_nonpos h, abs_of_nonneg k]
      nlinarith
  unfold chart
  field_simp
  nlinarith only [mul_nonneg hn.le h]

private theorem chart_mono {n : ℝ} (hn : 0 < n) : StrictMono (chart n) := by
  intro x y hxy
  have h := chart_step hn hxy.le
  have hp := (mul_pos hn (sub_pos.mpr hxy)).trans_le h
  exact sub_pos.mp (pos_of_mul_pos_left hp (by positivity))

private def unchart (n t : ℝ) := t / (n*(1-|t|))

private theorem chart_unchart {n t : ℝ} (hn : 0 < n) (ht : |t| < 1) :
    chart n (unchart n t) = t := by
  have hu : 0 < 1 - |t| := sub_pos.mpr ht
  have hv : 0 < n*(1-|t|) := by positivity
  unfold chart unchart
  rw [abs_div, abs_of_pos hv]
  field_simp
  ring

private def clipped (n r s : ℝ) := min (chart n 2) (max (chart n (-2*r)) s)

private theorem clipped_spec {n r : ℝ} (hn : 0 < n) (hr : 0 < r) (s : ℝ) :
    chart n (-2*r) ≤ clipped n r s ∧ clipped n r s ≤ chart n 2 := by
  exact ⟨le_min ((chart_mono hn).monotone (by linarith)) (le_max_left _ _), min_le_left _ _⟩

private theorem clipped_diff {n r s t : ℝ} (hst : s ≤ t) :
    clipped n r t - clipped n r s ≤ t - s := by
  unfold clipped
  generalize chart n 2 = a
  generalize chart n (-2*r) = b
  have h : max b t - max b s ≤ t-s := by
    rcases le_total t b with hb | hb
    · rw [max_eq_left hb, max_eq_left (hst.trans hb)]
      linarith
    · rw [max_eq_right hb]
      linarith [le_max_right b s]
  rcases le_total a (max b s) with ha | ha
  · rw [min_eq_left ha]
    linarith [min_le_left a (max b t)]
  · rw [min_eq_right ha]
    linarith [min_le_right a (max b t)]

private theorem chart_bound {n L x y : ℝ} (hn : 0 < n) (hL : n^2 = L)
    (hx : -2 ≤ x) (hxy : x ≤ y) :
    (1+n*|x|)*(1+n*|y|) ≤ 2+2*L*(y^2+4*(y-x)) := by
  have hs : x^2 ≤ y^2 + 4*(y-x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x+y+4 by linarith)]
  have hp : (1+n*|x|)*(1+n*|y|) ≤ 2+n^2*|x|^2+n^2*|y|^2 := by
    nlinarith only [sq_nonneg (n*|x| - n*|y|), sq_nonneg (1-n*|x|), sq_nonneg (1-n*|y|)]
  rw [sq_abs, sq_abs, hL] at hp
  have hl : 0 ≤ L := by rw [← hL]; positivity
  nlinarith [mul_nonneg hl (sub_nonneg.mpr hxy)]

private theorem slow_bound {n L M x y : ℝ} (hn : 0 < n) (hL : n^2 = L)
    (hm : 0 < M) (hM : M*n = 1073741824*L^2) (hx : -2 ≤ x) (hxy : x ≤ y)
    (hd : chart n y - chart n x ≤ L / M) :
    y - x ≤ (1/L+y^2)/268435456 := by
  have hl : 0 < L := by rw [← hL]; positivity
  have h := (chart_step hn hxy).trans (mul_le_mul_of_nonneg_right hd (by positivity))
  have h' := h.trans (mul_le_mul_of_nonneg_left (chart_bound hn hL hx hxy) (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ hm] at h'
  have h₁ : 1073741824*L^2*(y-x) ≤ L * (2+2*L*(y^2+4*(y-x))) := by
    rw [← hM]
    linarith
  have h₂ : 1073741824*L*(y-x) ≤ 2+2*L*(y^2+4*(y-x)) := by
    apply le_of_mul_le_mul_left _ hl
    linarith
  field_simp
  linarith [mul_nonneg hl.le (sub_nonneg.mpr hxy)]

/-- A rational lower bound for the power of the radius, by two uses of Bernoulli. -/
theorem radius_power {L : ℕ} (hL : 4 ≤ (L:ℝ)) {r : ℝ}
    (hdef : ((L:ℝ)+2)*r = L) : 1/16 ≤ r^L := by
  have hl : 0 < (L:ℝ) := by linarith
  let t := 1 / (2 * (L:ℝ))
  have ht : 0 < t := by unfold t; positivity
  have htl : (L:ℝ)*t = 1/2 := by unfold t; field_simp
  have hu : t ≤ 1 := by nlinarith
  have h₁ : 1 + 4*t ≤ (1+t)^4 := by
    simpa using one_add_mul_le_pow (show -2 ≤ t by linarith) 4
  have h₂ : 1/2 ≤ (1-t)^L := by
    have h := one_add_mul_le_pow (show -2 ≤ -t by linarith) L
    rw [← sub_eq_add_neg] at h
    linarith
  have h₃ : (1-t)^4 * (1+4*t) ≤ 1 := by
    calc
      _ ≤ (1-t)^4 * (1+t)^4 := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = ((1-t)*(1+t))^4 := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  have h₄ : (1-t)^4 ≤ r := by
    apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ)+2 by positivity)
    rw [hdef, show (L:ℝ)+2 = (L:ℝ)*(1+4*t) by linarith]
    linarith [mul_le_mul_of_nonneg_left h₃ hl.le]
  calc
    _ = (1/2:ℝ)^4 := by norm_num
    _ ≤ ((1-t)^L)^4 := pow_le_pow_left₀ (by norm_num) h₂ _
    _ = ((1-t)^4)^L := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ r^L := pow_le_pow_left₀ (by positivity) h₄ _

/-- Solving the clipped scalar equation gives a nondecreasing list with
the prescribed head, tail, and bound over every window of size L. -/
theorem ramp_exists {n L M : ℕ} (hn : 2 ≤ n) (hL : L = n^2)
    (hM : M = 1073741824*n^3) {r : ℝ} (hdef : ((L:ℝ)+2)*r = L) :
    ∃ w : ℕ → ℝ, Ramp L (2*M) r w := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hL' : (n:ℝ)^2 = L := by exact_mod_cast hL.symm
  have hl : 4 ≤ (L:ℝ) := by nlinarith
  have hl0 : 0 < (L:ℝ) := by linarith
  have hm : 0 < (M:ℝ) := by rw [hM]; positivity
  have hM' : (M:ℝ)*n = 1073741824*(L:ℝ)^2 := by rw [hM, hL]; push_cast; ring
  have hr : 0 < r := pos_of_mul_pos_right (hdef.symm ▸ hl0 : 0 < ((L:ℝ)+2)*r)
    (by positivity)
  have hr1 : r < 1 := by nlinarith
  let s := fun i : ℕ => ((i:ℝ)-L-M)/M
  let x := fun i : ℕ => unchart n (clipped n r (s i))
  have hx (i : ℕ) : chart n (x i) = clipped n r (s i) := by
    apply chart_unchart hn0
    have h := clipped_spec hn0 hr (s i)
    exact abs_lt.mpr ⟨(chart_range hn0 _).1.trans_le h.1,
      h.2.trans_lt (chart_range hn0 _).2⟩
  have hlow (i : ℕ) : -2*r ≤ x i := by
    rw [← (chart_mono hn0).le_iff_le, hx]
    exact (clipped_spec hn0 hr _).1
  have hupp (i : ℕ) : x i ≤ 2 := by
    rw [← (chart_mono hn0).le_iff_le, hx]
    exact (clipped_spec hn0 hr _).2
  have hsm : Monotone s := by
    intro i j hij
    have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
    exact div_le_div_of_nonneg_right (by linarith) hm.le
  have hxm : Monotone x := by
    intro i j hij
    rw [← (chart_mono hn0).le_iff_le, hx, hx]
    exact min_le_min le_rfl (max_le_max le_rfl (hsm hij))
  let w := fun i : ℕ => 1 + x i / L
  have wx (i : ℕ) : (L:ℝ) * (w i - 1) = x i := by unfold w; field_simp; ring
  have whead (i : ℕ) (hi : i ≤ L) : w i = r := by
    have his : s i ≤ -1 := by
      have h' : (i:ℝ) ≤ L := by exact_mod_cast hi
      exact (div_le_iff₀ hm).mpr (by linarith)
    have hleft : x i = -2*r := by
      apply (chart_mono hn0).injective
      rw [hx]
      exact le_antisymm (min_le_of_right_le (max_le le_rfl
        (his.trans (chart_range hn0 _).1.le))) (clipped_spec hn0 hr _).1
    apply mul_left_cancel₀ hl0.ne'
    linarith [wx i]
  have wtail (i : ℕ) (hi : L+2*M ≤ i) : r * w i = 1 := by
    have his : 1 ≤ s i := by
      have h' : (L:ℝ)+2*M ≤ i := by exact_mod_cast hi
      exact (le_div_iff₀ hm).mpr (by linarith)
    have hright : x i = 2 := by
      apply (chart_mono hn0).injective
      rw [hx]
      exact le_antisymm (clipped_spec hn0 hr _).2 (le_min le_rfl
        (le_max_of_le_right ((chart_range hn0 _).2.le.trans his)))
    apply mul_left_cancel₀ hl0.ne'
    linarith [congrArg (fun z : ℝ => r*z) ((wx i).trans hright)]
  refine ⟨w, hl, hdef, hr, hr1, radius_power hl hdef, ?_, ?_, ?_, ?_, whead, wtail, ?_⟩
  · intro i
    apply le_of_mul_le_mul_left _ hl0
    linarith [wx i, hlow i]
  · intro i
    apply le_of_mul_le_mul_left _ hl0
    linarith [mul_le_mul_of_nonneg_left ((wx i).le.trans (hupp i)) hr.le]
  · intro i
    apply le_of_mul_le_mul_left _ hl0
    linarith [wx i, hupp i]
  · intro i j h
    apply le_of_mul_le_mul_left _ hl0
    linarith [wx i, wx j, hxm h]
  · intro i j hij hji
    have h : (j:ℝ) ≤ i + (L:ℝ) := by exact_mod_cast hji
    have hchart : chart n (x j) - chart n (x i) ≤ (L:ℝ)/M := by
      rw [hx, hx]
      apply (clipped_diff (n := n) (r := r) (hsm hij)).trans
      unfold s
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hm.le
    rw [wx j]
    have he := slow_bound hn0 hL' hm hM' (show -2 ≤ x i by linarith [hlow i]) (hxm hij) hchart
    linarith [wx i, wx j]

end Transpose.Pulse
