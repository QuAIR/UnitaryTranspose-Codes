module

public import Transpose.Comparison.Robin.PayFamilyData

@[expose] public section

/-! Excursion intervals for a finite pressure profile. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Transpose.Robin.Fit.Hills
open MeasureTheory Real Filter Set
open scoped Topology Classical
variable {I : Type} [Fintype I] (d : Hills I) {i : I} {x y z : ℝ}

def Clean (z : ℝ) := ∀ i, z ≠ d.a i ∧ z ≠ d.upperStop i
def Interior (z : ℝ) := d.Clean z ∧ d.rev.Clean (-z)

theorem interior_ae : ∀ᵐ z : ℝ, d.Interior z := by
  have hs (f : I → ℝ) : ∀ᵐ z : ℝ, ∀ i, z ≠ f i := by
    have hr : ∀ᵐ z : ℝ, z ∉ Set.range f := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using (Set.finite_range f).measure_zero (μ := volume)
    exact hr.mono fun z hz i h => hz ⟨i,h.symm⟩
  filter_upwards [hs d.a,hs d.upperStop,hs (fun i => -d.rev.a i),hs (fun i => -d.rev.upperStop i)]
    with z h₁ h₂ h₃ h₄
  refine ⟨fun i => ⟨h₁ i,h₂ i⟩,fun i => ⟨?_,?_⟩⟩
  · exact fun h => h₃ i (by rw [← h,neg_neg])
  · exact fun h => h₄ i (by rw [← h,neg_neg])

theorem z_stable (hd : d.Ascend) (hz : d.Clean z) : ∀ᶠ y in 𝓝 z, d.Z y = d.Z z := by
  have h1 : ∀ᶠ y in 𝓝 z, ∀ i, (d.a i < y ↔ d.a i < z) ∧
      (y ≤ d.upperStop i ↔ z ≤ d.upperStop i) := by
    apply eventually_all.mpr
    intro i
    apply Eventually.and
    · rcases lt_or_gt_of_ne (hz i).1 with hl|hr
      · filter_upwards [Iio_mem_nhds hl] with y hy
        simp [hl.not_gt,show ¬ d.a i < y from not_lt_of_ge (le_of_lt hy)]
      · filter_upwards [Ioi_mem_nhds hr] with y hy
        simp [hr,show d.a i < y from hy]
    · rcases lt_or_gt_of_ne (hz i).2 with hl|hr
      · filter_upwards [Iio_mem_nhds hl] with y hy
        simp [hl.le,show y ≤ d.upperStop i from le_of_lt hy]
      · filter_upwards [Ioi_mem_nhds hr] with y hy
        simp [hr.not_ge,show ¬ y ≤ d.upperStop i from not_le_of_gt hy]
  filter_upwards [h1] with y hy
  ext i
  rw [d.Z_iff hd,d.Z_iff hd,Set.mem_Ioc,Set.mem_Ioc,(hy i).1,(hy i).2]

theorem z_open (hd : d.Ascend) (hz : d.Clean z) (i : I) :
    i ∈ d.Z z ↔ z ∈ Ioo (d.a i) (d.upperStop i) := by
  rw [d.Z_iff hd,mem_Ioc,mem_Ioo,le_iff_lt_or_eq,or_iff_left (hz i).2]

theorem top_coef (hd : d.Ascend) (hz : d.Clean z) (i : I) :
    Pay.coef d.upperFamily i z = if i ∈ d.Z z then d.γ i else 0 := by
  simp only [d.z_open hd hz]
  simp [Pay.coef,Pay.window,upperFamily,mul_ite]

theorem bot_coef (hd : d.rev.Ascend) (hz : d.rev.Clean (-z)) (i : I) :
    Pay.coef d.lowerFamily i z = if i ∈ d.rev.Z (-z) then d.rev.γ i else 0 := by
  simp only [d.rev.z_open hd hz]
  have he : -z ∈ Ioo (d.rev.a i) (d.rev.upperStop i) ↔
      z ∈ Ioo (-d.rev.upperStop i) (d.b i) := by
    change -d.b i < -z ∧ -z < d.rev.upperStop i ↔ -d.rev.upperStop i < z ∧ z < d.b i
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  simp only [he]
  simp [Pay.coef,Pay.window,lowerFamily,mul_ite]

theorem upper_sum (hd : d.Ascend) (hz : d.Clean z) (f : I → ℝ) :
    (∑ i, Pay.coef d.upperFamily i z * f i) = ∑ i ∈ d.Z z, d.γ i * f i := by
  have hu : d.Z z = Finset.univ.filter (fun i => i ∈ d.Z z) := by ext i; simp
  rw [hu,Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by rw [d.top_coef hd hz,ite_mul,zero_mul]

theorem lower_sum (hd : d.rev.Ascend) (hz : d.rev.Clean (-z)) (f : I → ℝ) :
    (∑ i, Pay.coef d.lowerFamily i z * f i) = ∑ i ∈ d.rev.Z (-z), d.rev.γ i * f i := by
  have hu : d.rev.Z (-z) = Finset.univ.filter (fun i => i ∈ d.rev.Z (-z)) := by ext i; simp
  rw [hu,Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by rw [d.bot_coef hd hz,ite_mul,zero_mul]

theorem pay_slope (hd : d.Ascend) (hr : d.rev.Ascend) (hz : d.Interior z) :
    Pay.slope d.upperFamily d.lowerFamily z = d.drift z := by
  have hu := d.upper_sum hd hz.1 (fun _ => 1)
  have hl := d.lower_sum hr hz.2 (fun _ => 1)
  simp only [mul_one] at hu hl
  rw [Pay.slope,drift,hu,hl]

theorem pay_weight (hd : d.Ascend) (hr : d.rev.Ascend) (hz : d.Interior z) :
    Pay.weight d.upperFamily d.lowerFamily d.h z = d.w z := by
  rw [Pay.weight,d.upper_sum hd hz.1,d.lower_sum hr hz.2,w,U_eq,U_eq]
  congr 1
  · apply congrArg (fun u : ℝ => 1 - u)
    apply Finset.sum_congr rfl
    intro i _
    change d.γ i * (2+d.top i-d.h z) = d.γ i * (d.hi i - d.h z)
    rw [hi,add_comm 2]
  · have hu : d.rev.Z (-z) = d.rev.chain (-z) (-d.h z) := by rw [Z,rv]
    rw [hu]
    apply Finset.sum_congr rfl
    intro i _
    change d.rev.γ i * (2+d.h z-d.bot i) = d.rev.γ i * (d.rev.hi i - -d.h z)
    rw [hi,rev_top]
    ring

theorem pay_w (hd : d.Ascend) (hr : d.rev.Ascend) :
    ∀ᵐ z : ℝ, 2 * |Pay.slope d.upperFamily d.lowerFamily z| ≤
      Pay.weight d.upperFamily d.lowerFamily d.h z := by
  filter_upwards [d.interior_ae] with z hz
  rw [d.pay_weight hd hr hz,d.pay_slope hd hr hz]
  exact d.w_bound z

end Transpose.Robin.Fit.Hills
