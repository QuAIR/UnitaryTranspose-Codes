module

public import Transpose.Comparison.Robin.Sig
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig
open Real Finset Filter Set
open scoped Topology

def slope (n : ℕ) (r : Marks) (z : ℝ) :=
  1 - 4 * ∑ i ∈ Finset.range (n+1), q (r i) z

def curve (n : ℕ) (r : Marks) (z : ℝ) :=
  -2 * ∑ i ∈ Finset.range (n+1), q (r i) z * (1-2*p (r i) z)

theorem h_has (n : ℕ) (r : Marks) (z : ℝ) :
    HasDerivAt (h n r) (slope n r z) z := by
  have hd := HasDerivAt.fun_sum (u := Finset.range (n+1)) (A := fun i => p (r i))
    (A' := fun i => q (r i) z) fun i _ => p_has (r i) z
  exact (hasDerivAt_id' _).sub (hd.const_mul 4)

theorem slope_has (n : ℕ) (r : Marks) (z : ℝ) :
    HasDerivAt (slope n r) (curve n r z) z := by
  have hd := HasDerivAt.fun_sum (u := Finset.range (n+1)) (A := fun i => q (r i))
    (A' := fun i => q (r i) z * (1-2*p (r i) z)/2) fun i _ => q_has (r i) z
  convert (hd.const_mul 4).const_sub 1 using 1
  · rfl
  rw [curve, ← Finset.sum_div]
  ring

theorem h_cont (n : ℕ) (r : Marks) : Continuous (h n r) :=
  continuous_iff_continuousAt.mpr fun z => (h_has n r z).continuousAt

theorem slope_cont (n : ℕ) (r : Marks) : Continuous (slope n r) :=
  continuous_iff_continuousAt.mpr fun z => (slope_has n r z).continuousAt

theorem slope_zero {n : ℕ} {r : Marks} {x : ℝ} (hx : IsLocalMax (h n r) x) :
    slope n r x = 0 :=
  (h_has n r x).deriv.symm.trans hx.deriv_eq_zero

theorem curve_cont (n : ℕ) (r : Marks) : Continuous (curve n r) := by
  unfold curve
  apply Continuous.mul continuous_const
  apply continuous_finsetSum (f := fun i z => q (r i) z * (1-2*p (r i) z)) (Finset.range (n+1))
  intro i _
  exact (q_cont (r i)).mul (continuous_const.sub (continuous_const.mul (p_cont (r i))))

theorem curve_nonpos {n : ℕ} {r : Marks} {x : ℝ} (hx : IsLocalMax (h n r) x) :
    curve n r x ≤ 0 := by
  by_contra! hpos
  have hl : ∀ᶠ y in 𝓝 x, 0 < curve n r y ∧ h n r y ≤ h n r x :=
    ((curve_cont n r).continuousAt.eventually (Ioi_mem_nhds hpos)).and hx
  obtain ⟨u,xu,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (show {y | 0 < curve n r y ∧ h n r y ≤ h n r x} ∈ 𝓝[>] x from
      mem_nhdsWithin_of_mem_nhds hl)
  obtain ⟨y,xy,yu⟩ := exists_between (show x < u from xu)
  have hy : h n r y ≤ h n r x := (hu ⟨xy,yu⟩).2
  obtain ⟨z,⟨xz,zy⟩,he⟩ := exists_hasDerivAt_eq_slope (h n r) (slope n r) xy
    (h_cont _ _).continuousOn fun t _ => h_has _ _ t
  obtain ⟨w,⟨xw,wz⟩,hf⟩ := exists_hasDerivAt_eq_slope (slope n r) (curve n r) xz
    (slope_cont _ _).continuousOn fun t _ => slope_has _ _ t
  have hw : 0 < curve n r w := (hu ⟨xw,wz.trans (zy.trans yu)⟩).1
  rw [hf,slope_zero hx,sub_zero,he] at hw
  exact (not_le.mpr hw) (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sub_nonneg.mpr xy.le))
    (sub_nonneg.mpr xz.le))

end Transpose.Robin.Sig
