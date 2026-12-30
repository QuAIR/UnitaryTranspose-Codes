module

public import Transpose.Comparison.Robin.SigBox
public import Transpose.Comparison.Weak.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig
open MeasureTheory Finset Real

theorem Box.max_ae (f d : ℝ → ℝ → ℝ)
    (D : ∀ t x, HasDerivAt (fun v => f v x) (d t x) t)
    (hc : Continuous (Function.uncurry d)) :
    ∀ᵐ t : ℝ, ∀ x y, IsLocalMax (f t) x → IsLocalMax (f t) y →
      f t x = f t y → d t x = d t y := by
  filter_upwards [(Box.countable f d D).ae_notMem volume] with t ht
  intro x y hx hy he
  exact le_antisymm
    (not_lt.mp (fun h => ht (Box.covers f d hc hy hx he.symm h)))
    (not_lt.mp (fun h => ht (Box.covers f d hc hx hy he h)))

theorem q_param_cont (a : ℝ) : Continuous (fun v : ℝ × ℝ => q (a + v.1) v.2) := by
  convert (q_cont a).comp (continuous_snd.sub continuous_fst) using 1
  ext v
  change q (a+v.1) v.2 = q a (v.2-v.1)
  rw [q,q,p,p,show a+v.1-v.2 = a-(v.2-v.1) by ring]

theorem pressure_param (n : ℕ) (r : Marks) (j : ℕ) (hj : j ≤ n) (z t : ℝ) :
    HasDerivAt (fun u => h n (Weak.shift r j u) z) (4*q (r j+t) z) t := by
  have P : HasDerivAt (fun u => p (r j+u) z) (-q (r j+t) z) t := by
    convert (p_has (r j) (z-t)).comp t ((hasDerivAt_id' t).const_sub z) using 1
    · ext u
      change p (r j+u) z = p (r j) (z-u)
      rw [p,p,show r j+u-z = r j-(z-u) by ring]
    rw [q,q,p,p,show r j+t-z = r j-(z-t) by ring]
    ring
  let I := (Finset.range (n+1)).erase j
  let y := ∑ i ∈ I, p (r i) z
  convert ((P.const_add y).const_mul 4).const_sub z using 1
  · ext u
    have e : (∑ i ∈ I, p (Weak.shift r j u i) z) = y := by
      refine sum_congr rfl ?_
      intro i hi
      simp [Weak.shift,(mem_erase.mp hi).1]
    rw [h,← sum_erase_add _ _ (show j ∈ Finset.range (n+1) by simp [hj]),e]
    simp [Weak.shift]
  ring

structure GoodVariation (n : ℕ) (r : Marks) (j : ℕ) : Prop where
  max : ∀ x y, IsLocalMax (h n r) x → IsLocalMax (h n r) y →
    h n r x = h n r y → q (r j) x = q (r j) y
  min : ∀ x y, IsLocalMin (h n r) x → IsLocalMin (h n r) y →
    h n r x = h n r y → q (r j) x = q (r j) y

theorem good_ae (n : ℕ) (r : Marks) (j : ℕ) (hj : j ≤ n) :
    ∀ᵐ u : ℝ, GoodVariation n (Weak.shift r j u) j := by
  let f := fun u => h n (Weak.shift r j u)
  let d := fun (u z : ℝ) => 4*q (r j+u) z
  have D (t x : ℝ) : HasDerivAt (fun v => f v x) (d t x) t :=
    pressure_param n r j hj x t
  have hc : Continuous (Function.uncurry d) := continuous_const.mul (q_param_cont (r j))
  filter_upwards [Box.max_ae f d D hc, Box.max_ae (fun t z => -f t z)
    (fun t z => -d t z) (fun t x => (D t x).neg) hc.neg] with u hu hv
  constructor
  · intro x y hx hy he
    have h0 := hu x y hx hy he
    simp only [d] at h0
    rw [show Weak.shift r j u j = r j+u by simp [Weak.shift]]
    linarith only [h0]
  intro x y hx hy he
  have h0 := hv x y hx.neg hy.neg (congrArg Neg.neg he)
  simp only [d] at h0
  rw [show Weak.shift r j u j = r j+u by simp [Weak.shift]]
  linarith only [h0]

end Transpose.Robin.Sig
