module

public import Transpose.Comparison.Robin.PayFamilyBonus
public import Transpose.Comparison.Robin.Direction
public import Transpose.Comparison.Robin.SigTent
public import Transpose.Comparison.Robin.SigGeneric
public import Transpose.Comparison.Weak.BridgeData

@[expose] public section

/-! From a good variation in one parameter to the right-derivative bound. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Transpose.Robin.Sig
open MeasureTheory Real Filter Set Fit.Hills
open scoped Topology
variable {n i j : ℕ} {r : Marks}

theorem pay_away {I : Type} [Fintype I] (d : Fit.Hills I) :
    ∀ᵐ z : ℝ, d.Away z ∧ d.rev.Away (-z) := by
  have ht (f : I → ℝ) : ∀ᵐ z : ℝ, ∀ i, d.h z ≠ f i := by
    apply ae_all_iff.mpr
    intro i
    exact (d.level_finite (f i)).countable.ae_notMem volume
  filter_upwards [ht d.top,ht d.bot] with z hz hv
  refine ⟨hz,fun i => ?_⟩
  rw [rv,rev_top,ne_eq,neg_inj]
  exact hv i

theorem pay_dini (hj : j ≤ n) (hgood : GoodVariation n r j) :
    Bridge.Dini (fun k s => (hills k s).H) n r j
      (hills n r).upperFamily (hills n r).lowerFamily := by
  let d := hills n r
  have hd := hills_ascend n r
  have hr := hills_descend n r
  let f := fun y => 4*q (r j) y
  have hi : d.Ties f := by
    intro k l he
    exact congrArg (fun t : ℝ => 4*t)
      (hgood.max _ _ (hills_max n r k) (hills_max n r l) he)
  have hk : d.rev.Ties (refl f) := by
    intro k l he
    rw [rev_top,rev_top,neg_inj] at he
    change -(4*q (r j) (- -d.b k)) = -(4*q (r j) (- -d.b l))
    rw [neg_neg,neg_neg]
    exact congrArg (fun t : ℝ => -(4*t))
      (hgood.min _ _ (hills_min n r k) (hills_min n r l) he)
  intro u v hu hv
  filter_upwards [d.interior_ae,pay_away d] with z hz hza
  intro c hc
  change c < Pay.response d.upperFamily d.lowerFamily d.h (r j) u v z at hc
  rw [d.pay_response hd hr hz] at hc
  refine lower_right (F := fun t => h n (Weak.shift r j t))
    (G := fun t => (hills n (Weak.shift r j t)).H z) hi hk hza.1 hza.2
    (d.upper_inside hd hu) (d.lower_inside hr hv) ?_ ?_ ?_ hc
  · exact fun y => mul_nonneg (by norm_num) (q_pos _ _).le
  · intro l _ hl
    apply adequate n r j hj
    exact fun y => mul_lt_of_lt_one_left
      (mul_pos (by norm_num) (q_pos _ _)) hl
  · intro t e he
    exact H_mono (d := e) (e := hills n (Weak.shift r j t)) he z

theorem pay_at (hi : i ≤ n) (hj : j ≤ n)
    (hgi : GoodVariation n r i) (hgj : GoodVariation n r j) :
    Bridge.At (fun k s => (hills k s).H) n r i j := by
  let d := hills n r
  have hd := hills_ascend n r
  have hr := hills_descend n r
  exact ⟨Top n r,Top n r,inferInstance,inferInstance,d.upperFamily,d.lowerFamily,
    d.upperFamily_ok hd,d.lowerFamily_ok hr,d.pay_w hd hr,d.pay_deriv hd hr (hills_diff n r),
    pay_dini hi hgi,pay_dini hj hgj⟩

theorem pay_slices : Bridge.Slices (fun n r => (hills n r).H) := by
  intro n i j hi hj hij r
  apply (good_pair n r i j hi hj hij).mono
  intro x hx
  exact hx.mono fun _ h => pay_at hi hj h.1 h.2

end Transpose.Robin.Sig
