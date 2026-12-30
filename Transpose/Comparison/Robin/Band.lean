module

public import Transpose.Comparison.Robin.Green

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
open MeasureTheory
variable {I : Type} [Fintype I] (d : Hills I)
variable (x : ℝ) (F G : I → Line)

def cap := (d.bound_top (d.h x)).choose

theorem lane_add (t : ℝ) : d.lane (F+G) x t = d.lane F x t + d.lane G x t := by
  unfold lane
  cases d.latest x t <;> simp [atL]
  ring

theorem lane_smul (c t : ℝ) : d.lane (c • F) x t = c*d.lane F x t := by
  unfold lane
  cases d.latest x t <;> simp [atL]
  ring

def band : (I → Line) →ₗ[ℝ] ℝ where
  toFun f := ∫ t in d.h x..d.cap x, d.lane f x t
  map_add' f g := by
    simp only [funext (d.lane_add x f g)]
    exact intervalIntegral.integral_add (d.lane_int f x _ _) (d.lane_int g x _ _)
  map_smul' c f := by
    simp only [funext (d.lane_smul x f c),intervalIntegral.integral_const_mul]
    rfl

theorem band_sum : d.band x F = ∑ i ∈ d.Z x, ∫ t in d.h x..d.top i, d.packet F i t := by
  have hb := (d.bound_top (d.h x)).choose_spec
  exact d.lane_val F x _ _ hb.1 hb.2

theorem band_eq (N : ℝ) (ha : d.h x ≤ N) (hb : ∀ i, d.top i ≤ N) :
    d.band x F = ∫ t in d.h x..N, d.lane F x t := by
  rw [band_sum,d.lane_val F x _ _ ha hb,Z]

theorem lane_pos (hp : d.Positive F) {t : ℝ} (ht : d.h x ≤ t) : 0 ≤ d.lane F x t := by
  unfold lane
  cases he : d.latest x t with
  | none => exact le_rfl
  | some i =>
    rw [read_some]
    exact hp i t (by unfold lo;linarith [d.latest_bottom he ht])
      (by unfold hi;linarith [(d.latest_some.mp he).2.1])

theorem band_floor (hp : d.Positive F) {a b : ℝ} (hx : d.h x ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, d.lane F x t) ≤ d.band x F := by
  obtain ⟨N,h1,h2⟩ := d.bound_top b
  rw [d.band_eq x F N ((hx.trans hab).trans h1) h2,
    ←intervalIntegral.integral_add_adjacent_intervals
      (d.lane_int F x (d.h x) a) (d.lane_int F x a N),
    ←intervalIntegral.integral_add_adjacent_intervals
      (d.lane_int F x a b) (d.lane_int F x b N)]
  exact le_add_of_nonneg_of_le (intervalIntegral.integral_nonneg hx
    (fun _ ht => d.lane_pos x F hp ht.1))
    (le_add_of_nonneg_right (intervalIntegral.integral_nonneg h1
      (fun _ ht => d.lane_pos x F hp ((hx.trans hab).trans ht.1))))

theorem band_nonneg (hp : d.Positive F) : 0 ≤ d.band x F := by
  simpa using d.band_floor x F hp le_rfl le_rfl

def gain : (I → Line) →ₗ[ℝ] ℝ := d.band x + (d.rev.band (-x)).comp flip
theorem gain_def : d.gain x F = d.band x F + d.rev.band (-x) (flip F) := rfl

theorem gain_rev : d.gain x (flip F) = d.rev.gain (-x) F := by
  rw [gain_def,gain_def,flip_flip,rev_rev,neg_neg,add_comm]

theorem gain_nonneg (hp : d.Positive F) : 0 ≤ d.gain x F :=
  add_nonneg (d.band_nonneg x F hp) (d.rev.band_nonneg _ _ (d.positive_flip F hp))

end Transpose.Robin.Fit.Hills
