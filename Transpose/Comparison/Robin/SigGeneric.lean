module

public import Transpose.Comparison.Robin.SigBorel

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig
open MeasureTheory Set Filter Finset Box

def plane (r : Marks) (i j : ℕ) (v : Pair) := Weak.shift (Weak.shift r i v.1) j v.2

theorem plane_cont (r : Marks) (i j k : ℕ) :
    Continuous (fun v => plane r i j v k) := by
  unfold plane Weak.shift
  split_ifs <;> fun_prop

theorem plane_h (n : ℕ) (r : Marks) (i j : ℕ) :
    Continuous (Function.uncurry (fun v => h n (plane r i j v))) := by
  apply Continuous.sub continuous_snd
  apply Continuous.mul continuous_const
  apply continuous_finsetSum (f := fun k (v : Pair × ℝ) => p (plane r i j v.1 k) v.2)
    (Finset.range (n+1))
  intro k _
  convert (p_cont 0).comp (continuous_snd.sub ((plane_cont r i j k).comp continuous_fst))
    using 1
  ext v
  change p (plane r i j v.1 k) v.2 = p 0 (v.2-plane r i j v.1 k)
  rw [p,p,show 0-(v.2-plane r i j v.1 k) = plane r i j v.1 k-v.2 by ring]

theorem plane_q (r : Marks) (i j k : ℕ) :
    Continuous (Function.uncurry (fun v => q (plane r i j v k))) := by
  convert (q_cont 0).comp (continuous_snd.sub ((plane_cont r i j k).comp continuous_fst))
    using 1
  ext v
  change q (plane r i j v.1 k) v.2 = q 0 (v.2-plane r i j v.1 k)
  rw [q,q,p,p,show 0-(v.2-plane r i j v.1 k) = plane r i j v.1 k-v.2 by ring]

theorem good_plane_measurable (n : ℕ) (r : Marks) (i j k : ℕ) :
    MeasurableSet {v : Pair | GoodVariation n (plane r i j v) k} := by
  let f := fun v => h n (plane r i j v)
  let d := fun v => q (plane r i j v k)
  have e : {v : Pair | GoodVariation n (plane r i j v) k} =
      {v | upper f d v} ∩ {v | upper (fun u z => -f u z) d v} := by
    ext v
    constructor
    · intro a
      refine ⟨a.max,?_⟩
      intro x y hx hy he
      exact a.min x y (by simpa [f] using hx.neg) (by simpa [f] using hy.neg) (neg_injective he)
    intro a
    refine ⟨a.1,?_⟩
    intro x y hx hy he
    exact a.2 x y hx.neg hy.neg (congrArg Neg.neg he)
  rw [e]
  exact (upper_measurable f d (plane_h n r i j) (plane_q r i j k)).inter
    (upper_measurable (fun u z => -f u z) d (plane_h n r i j).neg (plane_q r i j k))

theorem good_plane (n : ℕ) (r : Marks) (i j : ℕ) (hj : j ≤ n) :
    ∀ᵐ v ∂(volume : Measure ℝ).prod (volume : Measure ℝ),
      GoodVariation n (plane r i j v) j := by
  rw [Measure.ae_prod_iff_ae_ae (good_plane_measurable n r i j j)]
  exact Eventually.of_forall fun x => good_ae n (Weak.shift r i x) j hj

theorem plane_swap (r : Marks) (i j : ℕ) (v : Pair) :
    plane r j i (Prod.swap v) = plane r i j v := by
  ext k
  simp only [plane,Weak.shift,Prod.fst_swap,Prod.snd_swap]
  ring

theorem good_pair (n : ℕ) (r : Marks) (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n)
    (_hij : i ≠ j) : ∀ᵐ x : ℝ, ∀ᵐ y : ℝ,
    GoodVariation n (Weak.shift (Weak.shift r i x) j y) i ∧
    GoodVariation n (Weak.shift (Weak.shift r i x) j y) j := by
  have gi := Measure.measurePreserving_swap.quasiMeasurePreserving.ae (good_plane n r j i hi)
  have pair : ∀ᵐ v ∂(volume : Measure ℝ).prod (volume : Measure ℝ),
      GoodVariation n (plane r i j v) i ∧ GoodVariation n (plane r i j v) j := by
    filter_upwards [gi, good_plane n r i j hj] with v hv hv'
    rw [plane_swap] at hv
    exact ⟨hv,hv'⟩
  exact Measure.ae_ae_of_ae_prod pair

end Transpose.Robin.Sig
