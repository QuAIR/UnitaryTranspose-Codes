module

public import Transpose.Comparison.UniformGap
public import Transpose.Comparison.Weak.Bridge
public import Transpose.Comparison.Weak.Edge
public import Transpose.Comparison.Robin.PayFamilySlices

public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

/-! A common full-measure subset of each coordinate plane.

The exceptional set is chosen before any excursion witness. It simultaneously
ensures both directional estimates and differentiability on the two lines.
The lower rates used in the excursion argument are thus the ordinary
partial derivatives on exactly the set where we apply the product bound. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paper
open Real MeasureTheory Filter Set Weak Robin.Bridge
variable {n i j : ℕ} {δ : ℝ}

abbrev scoreAt (n i : ℕ) (r : Marks) := P n r i
abbrev gapAt (n i j : ℕ) (r : Marks) := W n r i j

theorem gap_lipschitz (hi : i ≤ n) (hj : j ≤ n) :
    Lip n (5/2) (gapAt n i j) := fun _ _ _ h => W_uniform hi hj h

open scoped Topology

private theorem axis_measurable {f : Marks → ℝ} (hf : Nice n f) (r : Marks) (i j : ℕ) :
    MeasurableSet {z : ℝ × ℝ | DifferentiableAt ℝ (axis f r i j z.1) z.2} :=
  measurableSet_of_differentiableAt_with_param ℝ (f := axis f r i j) (hf.lip.cont₂ r i j)

private theorem axis_differentiable {f : Marks → ℝ} (hf : Nice n f) (r : Marks) (i j : ℕ) :
    ∀ᵐ z ∂(volume : Measure ℝ).prod (volume : Measure ℝ),
      DifferentiableAt ℝ (axis f r i j z.1) z.2 := by
  rw [Measure.ae_prod_iff_ae_ae (axis_measurable hf r i j)]
  exact Eventually.of_forall fun x => (hf.axis_mono r i j x).ae_differentiableAt

/-- Two compatibility conditions for the profile and two differentiability
conditions for the scores. Neither depends on the chosen excursion points. -/
def planeSet (n : ℕ) (r : Marks) (i j : ℕ) : Set (ℝ × ℝ) :=
  {z | Robin.Sig.GoodVariation n (Robin.Sig.plane r i j z) i ∧
    Robin.Sig.GoodVariation n (Robin.Sig.plane r i j z) j ∧
    DifferentiableAt ℝ (axis (scoreAt n i) r i j z.1) z.2 ∧
    DifferentiableAt ℝ (axis (scoreAt n j) r j i z.2) z.1}

theorem planeSet_measurable (r : Marks) (hi : i ≤ n) (hj : j ≤ n) :
    MeasurableSet (planeSet n r i j) :=
  (Robin.Sig.good_plane_measurable n r i j i).inter
    ((Robin.Sig.good_plane_measurable n r i j j).inter
      ((axis_measurable (P_nice hi) r i j).inter
        ((axis_measurable (P_nice hj) r j i).preimage measurable_swap)))

theorem planeSet_ae (r : Marks) (hi : i ≤ n) (hj : j ≤ n) :
    ∀ᵐ z ∂(volume : Measure ℝ).prod (volume : Measure ℝ), z ∈ planeSet n r i j := by
  have hv := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (Robin.Sig.good_plane n r j i hi)
  have hd := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (axis_differentiable (P_nice hj) r j i)
  filter_upwards [hv,Robin.Sig.good_plane n r i j hj,axis_differentiable (P_nice hi) r i j,hd]
    with z h₁ h₂ h₃ h₄
  rw [Robin.Sig.plane_swap] at h₁
  exact ⟨h₁,h₂,h₃,h₄⟩

/-- Both Dini bounds, for all admissible choices of excursion points. -/
theorem directional_on_plane {r : Marks} {z : ℝ × ℝ} (hi : i ≤ n) (hj : j ≤ n)
    (hz : z ∈ planeSet n r i j) : At H n (shift (shift r i z.1) j z.2) i j :=
  Robin.Sig.pay_at hi hj hz.1 hz.2.1

/-- The excursion witnesses are chosen before the null set in the spatial
variable. Both families include the endpoints of the closed intervals. -/
def DirectionalEstimate (n : ℕ) (r : Marks) (j : ℕ) : Prop :=
  let d := Robin.Sig.hills n r
  ∀ u v, Robin.Pay.Choice d.upperFamily u → Robin.Pay.Choice d.lowerFamily v →
    ∀ᵐ z : ℝ, Robin.Pay.response d.upperFamily d.lowerFamily d.h (r j) u v z ≤
      liminf (fun t => (H n (shift r j t) z - H n r z)/t) (𝓝[>] (0:ℝ))

theorem directional_liminf {r : Marks} (hj : j ≤ n) (hg : Robin.Sig.GoodVariation n r j) :
    DirectionalEstimate n r j := by
  intro u v hu hv
  filter_upwards [Robin.Sig.pay_dini hj hg u v hu hv] with z hz
  let Q := fun t => (H n (shift r j t) z - H n r z)/t
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ Q t ∧ Q t ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    refine ⟨div_nonneg (sub_nonneg.mpr (H_order ?_ _)) hp.le,
      (div_le_one hp).mpr ?_⟩
    · intro k _
      simp only [shift,le_add_iff_nonneg_right]
      split <;> simp [hp.le]
    linarith only [H_control (shift_bound n r j hp.le le_rfl) z]
  have hl := isBoundedUnder_of_eventually_ge (hh.mono (fun _ h => h.1))
  have hu' := isBoundedUnder_of_eventually_le (hh.mono (fun _ h => h.2))
  exact (le_liminf_iff' hu'.isCoboundedUnder_ge hl).mpr hz

/-- Proposition 16 on a common full-measure set for both directions. -/
theorem directional_estimate (r : Marks) (hi : i ≤ n) (hj : j ≤ n) :
    ∀ᵐ z ∂(volume : Measure ℝ).prod (volume : Measure ℝ),
      DirectionalEstimate n (shift (shift r i z.1) j z.2) i ∧
      DirectionalEstimate n (shift (shift r i z.1) j z.2) j :=
  (planeSet_ae r hi hj).mono fun _ hz =>
    ⟨directional_liminf hi hz.1,directional_liminf hj hz.2.1⟩

theorem directional_estimate_iterated (r : Marks) (hi : i ≤ n) (hj : j ≤ n) :
    ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, DirectionalEstimate n (shift (shift r i x) j y) i ∧
      DirectionalEstimate n (shift (shift r i x) j y) j :=
  Measure.ae_ae_of_ae_prod (directional_estimate r hi hj)

theorem plane_eq_rate {f : Marks → ℝ} {r : Marks} {z : ℝ × ℝ}
    (hz : DifferentiableAt ℝ (axis f r i j z.1) z.2) :
    plane f r i j z = rate f r i j z := by
  have ht : Tendsto (fun k => quotient (axis f r i j z.1) k z.2)
      atTop (𝓝 (rate f r i j z)) :=
    hz.hasDerivAt.tendsto_slope_zero_right.comp inc_lim
  simpa only [quotient,axis,plane,speed,diff,shift_shift,div_eq_inv_mul]
    using ht.liminf_eq

/-- Squaring the excursion comparison gives the product bound for the
sequential lower rates at each point of the common set. -/
theorem weak_cross_on {r : Marks} {z : ℝ × ℝ} (hi : i ≤ n) (hj : j ≤ n)
    (hij : i ≠ j) (hz : z ∈ planeSet n r i j) :
    let s := shift (shift r i z.1) j z.2
    gapAt n i j s ^ 2 ≤ speed (scoreAt n i) j s * speed (scoreAt n j) i s := by
  let s := shift (shift r i z.1) j z.2
  have ht := local_comparison hi hj hij (directional_on_plane hi hj hz)
  have ha := (speed_bounds (P_nice hi) s j).1
  have hb := (speed_bounds (P_nice hj) s i).1
  have he := pow_le_pow_left₀ (W_unit n s i j).1 ht 2
  rw [Real.sq_sqrt (mul_nonneg ha hb)] at he
  exact he

/-- Theorem 18 with the lower rates at steps 1/(m+1) used in the paper. -/
theorem weak_cross_liminf (r : Marks) (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) :
    ∀ᵐ z ∂(volume : Measure ℝ).prod (volume : Measure ℝ),
      let s := shift (shift r i z.1) j z.2
      gapAt n i j s ^ 2 ≤ speed (scoreAt n i) j s * speed (scoreAt n j) i s :=
  (planeSet_ae r hi hj).mono fun _ hz => weak_cross_on hi hj hij hz

/-- The same inequality with ordinary partial derivatives, ready to integrate. -/
theorem weak_cross (r : Marks) (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) :
    ∀ᵐ z ∂(volume : Measure ℝ).prod (volume : Measure ℝ),
      gapAt n i j (shift (shift r i z.1) j z.2)^2 ≤
        rate (scoreAt n i) r i j z * rate (scoreAt n j) r j i z.swap := by
  filter_upwards [planeSet_ae r hi hj,weak_cross_liminf r hi hj hij] with z hz ht
  have hi' := plane_eq_rate (f := scoreAt n i) (r := r) (i := i) (j := j) (z := z) hz.2.2.1
  have hj' := plane_eq_rate (f := scoreAt n j) (r := r) (i := j) (j := i)
    (z := z.swap) hz.2.2.2
  rw [← hi',← hj']
  simp only [plane,Prod.fst_swap,Prod.snd_swap,shift_comm r j i]
  exact ht

/-- Absolute continuity on each line gives equality with the face integral. -/
theorem rate_edge_eq {f : Marks → ℝ} (hf : Nice n f) (r : Marks) (i j : ℕ)
    (hd : 0 < δ) : (∫ z, rate f r i j z ∂area δ) = edge f r i j δ := by
  rw [integral_prod _ (hf.rate_int r i j δ),edge,intervalIntegral.integral_of_le hd.le]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have hc : AbsolutelyContinuousOnInterval (axis f r i j x) 0 δ :=
    (hf.axis_lip r i j x).lipschitzOnWith.absolutelyContinuousOnInterval
  simpa only [rate,axis,shift_zero,intervalIntegral.integral_of_le hd.le,side] using
    hc.integral_deriv_eq_sub

end Transpose.Paper
