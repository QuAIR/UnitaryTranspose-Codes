module

public import Transpose.Comparison.Smooth

@[expose] public section

/-! Definition 12 and Theorem 13 in finite coordinates. The circuit API
indexes nonempty lists by their last index. Restricting the same witnesses
to Fin N also covers the empty list, where the conditions are vacuous. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paper
variable {N : ℕ} {R κ θ : ℝ}

/-- Membership in the closed cube of radius R. -/
def InCube (R : ℝ) (r : Fin N → ℝ) : Prop := ∀ k, |r k| ≤ R

/-- Subtract t in one coordinate. -/
def decrease (r : Fin N → ℝ) (j : Fin N) (t : ℝ) : Fin N → ℝ :=
  fun k => r k - if k = j then t else 0

/-- The finite-step conditions of Definition 12 at a fixed dimension. -/
structure ComparisonOn (N : ℕ) (R κ D : ℝ)
    (F : (Fin N → ℝ) → Fin N → ℝ) (J : (Fin N → ℝ) → Fin N → Fin N → ℝ) : Prop where
  price : ∀ r, InCube R r → ∀ i, r i - κ*N ≤ F r i ∧ F r i ≤ r i
  unit : ∀ r, InCube R r → ∀ i j, 0 ≤ J r i j ∧ J r i j ≤ 1
  cross : ∀ r, InCube R r → ∀ i j,
    (F r j - F r i)^2 ≤ Weak.K (r j - r i)^2 * (J r i j * J r j i)
  change : ∀ r, InCube R r → ∀ i j, |J r i j - J r j i| ≤ D * |r j - r i|
  drop : ∀ r, InCube R r → ∀ i j t, 0 ≤ t → InCube R (decrease r j t) →
    0 ≤ F r i - F (decrease r j t) i ∧ F r i - F (decrease r j t) i ≤ t ∧
    |F r i - F (decrease r j t) i - J r i j * t| ≤ D*t^2

/-- Pad a finite coordinate vector by zeros after its last index. -/
def extendMarks (r : Fin N → ℝ) : Marks :=
  fun k => if h : k < N then r ⟨k,h⟩ else 0

private theorem extend_apply (r : Fin N → ℝ) (k : Fin N) : extendMarks r k = r k := by
  simp [extendMarks]

private theorem index_le (i : Fin N) : (i : ℕ) ≤ N-1 := by omega

/-- Restrict the last-index representation to genuine finite vectors. -/
theorem comparison_restrict (S : CubeSmooth κ R) (ha : S.A = 0) (N : ℕ) :
    ComparisonOn N R κ S.C
      (fun r i => S.P (N-1) (extendMarks r) i)
      (fun r i j => S.J (N-1) (extendMarks r) i j) where
  price r hr i := by
    have hN : 1 ≤ N := Nat.zero_lt_of_lt i.isLt
    have hb : ∀ k ≤ N-1, |extendMarks r k| ≤ R := by
      intro k hk
      have h : k < N := by omega
      simpa only [extendMarks,dite_eq_left h] using hr ⟨k,h⟩
    have hs : ((N-1:ℕ):ℝ)+1 = (N:ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hN
    have hp := And.intro (S.low _ (index_le i) hb) (S.high _ (index_le i) hb)
    simpa only [extend_apply,hs] using hp
  unit r _ i j := S.unit _ (index_le i) (index_le j)
  cross r _ i j := by
    rw [Weak.K_sq]
    simpa only [extend_apply] using S.cross (extendMarks r) (index_le i) (index_le j)
  change r _ i j := by
    simpa only [extend_apply,ha,pow_zero,mul_one] using
      S.change (extendMarks r) (index_le i) (index_le j)
  drop r _ i j t ht _ := by
    have he : ∀ k ≤ N-1, k ≠ (j : ℕ) →
        extendMarks r k = extendMarks (decrease r j t) k := by
      intro k hk hkj
      have h : k < N := by omega
      have hv : (⟨k,h⟩ : Fin N) ≠ j := fun he => hkj (congrArg Fin.val he)
      simp [extendMarks,h,decrease,hv]
    have hj : extendMarks (decrease r j t) j = r j - t := by
      simp [extend_apply,decrease]
    have hl : extendMarks (decrease r j t) j ≤ extendMarks r j := by
      rw [hj,extend_apply]
      exact sub_le_self _ ht
    have hd := S.drop _ _ (index_le i) (index_le j) he hl
    simpa only [hj,extend_apply,sub_sub_cancel,ha,pow_zero,mul_one] using hd

/-- Theorem 13 for arbitrary N, with the prescribed dimension-free constant. -/
theorem comparison_for_size (h : 0 < θ) (hu : θ ≤ 1) (N : ℕ) :
    ∃ F J, ComparisonOn N (2/θ) (4+θ) (128/θ^2) F J := by
  obtain ⟨S,ha,hc⟩ := cube_comparison h hu
  rw [← hc]
  exact ⟨_,_,comparison_restrict S ha N⟩

end Transpose.Paper
