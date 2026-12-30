module

public import Transpose.Comparison.Weak.Derivative
public import Transpose.Comparison.Robin.SigPressure

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Bridge
open Real MeasureTheory Filter Set Sig
open scoped Topology
variable {n i j : ℕ} {r s : Marks} {u v a b x y z δ : ℝ}

/-- A sequential lower bound in a form convenient for one-sided differences. -/
def LowerSeq (a : ℝ) (F : ℕ → ℝ) :=
  ∀ c < a, ∀ᶠ m in atTop, c ≤ F m

theorem min_lim {F : ℕ → ℝ} (h : LowerSeq a F) :
    Tendsto (fun k => min (F k) a) atTop (𝓝 a) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨d,hd,hd'⟩ := exists_between hc
    exact (h d hd').mono fun k hk => lt_min (hd.trans_le hk) hc
  exact fun c hc => Eventually.of_forall fun k => (min_le_right _ _).trans_lt hc

theorem min_norm (hb : 0 ≤ b) : ‖min b a‖ ≤ ‖a‖ := by
  rcases le_total a b with h|h
  · exact le_of_eq (congrArg _ (min_eq_right h))
  rw [min_eq_left h,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hb,abs_of_nonneg (hb.trans h)]
  exact h

theorem fatou {μ : Measure ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) (hF : ∀ m, Integrable (F m) μ)
    (h₀ : ∀ m z, 0 ≤ F m z) (hd : ∀ᵐ z ∂μ, LowerSeq (f z) (fun m => F m z)) :
    LowerSeq (∫ z, f z ∂μ) (fun m => ∫ z, F m z ∂μ) := by
  have ht : Tendsto (fun m => ∫ z, min (F m z) (f z) ∂μ) atTop (𝓝 (∫ z, f z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
    · exact fun m => ((hF m).inf hf).aestronglyMeasurable
    · exact hf.norm
    · exact fun m => Eventually.of_forall fun z => min_norm (h₀ m z)
    exact hd.mono fun z hz => min_lim hz
  intro c hc
  filter_upwards [ht.eventually (lt_mem_nhds hc)] with m hm
  exact (le_trans (le_of_lt hm) (integral_mono ((hF m).inf hf) (hF m) (fun z => min_le_left _ _)))

theorem seq_nonneg {F : ℕ → ℝ} (hb : ∀ m, 0 ≤ F m) :
    IsBoundedUnder (· ≥ ·) atTop F := isBoundedUnder_of_eventually_ge (Eventually.of_forall hb)

theorem seq_one {F : ℕ → ℝ} (hb : ∀ m, F m ≤ 1) :
    IsBoundedUnder (· ≤ ·) atTop F := isBoundedUnder_of_eventually_le (Eventually.of_forall hb)

theorem lower_bound {F : ℕ → ℝ} (hl : ∀ m, 0 ≤ F m) (hu : ∀ m, F m ≤ 1) :
    0 ≤ liminf F atTop ∧ liminf F atTop ≤ 1 := by
  refine ⟨le_liminf_of_le (seq_one hu).isCoboundedUnder_ge (Eventually.of_forall hl),
    liminf_le_of_frequently_le (Eventually.of_forall hu).frequently (seq_nonneg hl)⟩

theorem LowerSeq.liminf {F : ℕ → ℝ} (h : LowerSeq a F)
    (hl : ∀ m, 0 ≤ F m) (hu : ∀ m, F m ≤ 1) : a ≤ liminf F atTop :=
  (le_liminf_iff' (seq_one hu).isCoboundedUnder_ge (seq_nonneg hl)).mpr h

theorem LowerSeq.le {F : ℕ → ℝ} (h : LowerSeq a F) (ht : Tendsto F atTop (𝓝 b)) : a ≤ b := by
  by_contra! hx
  obtain ⟨c,hc,hc'⟩ := exists_between hx
  obtain ⟨m,hm,hm'⟩ := ((h c hc').and (ht.eventually (gt_mem_nhds hc))).exists
  exact not_lt_of_ge hm hm'

end Transpose.Robin.Bridge
