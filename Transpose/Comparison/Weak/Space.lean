module

public import Transpose.Comparison.Weak.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

def Lip (n : ℕ) (a : ℝ) (f : Marks → ℝ) : Prop :=
  ∀ ⦃r s : Marks⦄ ⦃u : ℝ⦄, Near n r s u → |f r - f s| ≤ a*u

structure Nice (n : ℕ) (f : Marks → ℝ) : Prop where
  lip : Lip n 1 f
  mono : ∀ ⦃r s : Marks⦄, (∀ k ≤ n, r k ≤ s k) → f r ≤ f s

theorem Near.nonneg (h : Near n r s u) : 0 ≤ u :=
  (abs_nonneg _).trans (h 0 (Nat.zero_le _))

theorem Near.symm (h : Near n r s u) : Near n s r u := by
  intro k hk
  rw [abs_sub_comm]
  exact h k hk

theorem Near.trans (h : Near n r s u) {t : Marks} (k : Near n s t v) :
    Near n r t (u+v) := by
  intro i hi
  exact (abs_sub_le _ (s i) _).trans (add_le_add (h i hi) (k i hi))

theorem Near.move (h : Near n r s u) (j : ℕ) (a : ℝ) :
    Near n (shift r j a) (shift s j a) u := by
  intro i hi
  simpa only [shift,add_sub_add_right_eq_sub] using h i hi

theorem shift_shift (r : Marks) (i : ℕ) (x y : ℝ) :
    shift (shift r i x) i y = shift r i (x+y) := by
  ext k
  by_cases h : k = i <;> simp [shift,h,add_assoc]

@[simp] theorem shift_zero (r : Marks) (i : ℕ) : shift r i 0 = r := by
  ext k
  simp [shift]

theorem shift_comm (r : Marks) (i j : ℕ) (x y : ℝ) :
    shift (shift r i x) j y = shift (shift r j y) i x := by
  ext k
  exact add_right_comm _ _ _

theorem near_shift (n : ℕ) (r : Marks) (i : ℕ) (x y : ℝ) :
    Near n (shift r i x) (shift r i y) |x-y| := by
  intro k _
  by_cases h : k = i <;> simp [shift,h]

theorem shift_bound (n : ℕ) (r : Marks) (i : ℕ) (hx : 0 ≤ a) (hu : a ≤ u) :
    Near n (shift r i a) r u := by
  have h := near_shift n r i a 0
  rw [shift_zero,sub_zero,abs_of_nonneg hx] at h
  exact fun k hk => (h k hk).trans hu

theorem near_swap (n : ℕ) (r : Marks) (i j : ℕ) :
    Near n (r ∘ Equiv.swap i j) r |r j-r i| := by
  intro k _
  simp only [Function.comp_apply,Equiv.swap_apply_def]
  split_ifs with h k' <;> subst_vars <;> simp [abs_sub_comm]

theorem shift_swap (r : Marks) (i j k : ℕ) (x : ℝ) :
    (shift r k x) ∘ Equiv.swap i j =
    shift (r ∘ Equiv.swap i j) (Equiv.swap i j k) x := by
  ext l
  have he : Equiv.swap i j l = k ↔ l = Equiv.swap i j k := by
    rw [← (Equiv.swap i j).injective.eq_iff,Equiv.swap_apply_self]
  simp [shift,he]

theorem Lip.cont (h : Lip n a f) (r : Marks) (j : ℕ) :
    Continuous (fun z => f (shift r j z)) := by
  refine (LipschitzWith.of_dist_le_mul (K := a.toNNReal) ?_).continuous
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  exact (h (near_shift n r j x y)).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal a) (abs_nonneg _))

theorem Lip.cont₂ (h : Lip n a f) (r : Marks) (i j : ℕ) :
    Continuous (fun z : ℝ × ℝ => f (shift (shift r i z.1) j z.2)) := by
  refine (LipschitzWith.of_dist_le_mul (K := (2*a.toNNReal)) ?_).continuous
  intro x y
  rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have he := ((near_shift n r i x.1 y.1).move j x.2).trans
    (near_shift n (shift r i y.1) j x.2 y.2)
  refine (h he).trans ?_
  push_cast
  have hu := Real.le_coe_toNNReal (r := a)
  have ht := add_le_add (le_max_left |x.1-y.1| |x.2-y.2|)
    (le_max_right |x.1-y.1| |x.2-y.2|)
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ |x.1-y.1|+|x.2-y.2|)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (a.toNNReal:ℝ))]

theorem Lip.sub (h : Lip n a f) (k : Lip n b g) :
    Lip n (a+b) (fun r => f r - g r) := by
  intro r s u t
  dsimp only
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h t) (k t))

theorem Lip.move (h : Lip n a f) (j : ℕ) (x : ℝ) :
    Lip n a (fun r => f (shift r j x)) :=
  fun _ _ _ k => h (k.move j x)

theorem Nice.step (h : Nice n f) (r : Marks) (j : ℕ) (hu : 0 ≤ u) :
    0 ≤ f (shift r j u) - f r ∧ f (shift r j u) - f r ≤ u := by
  refine ⟨sub_nonneg.mpr (h.mono (fun k _ => ?_)), ?_⟩
  · simp only [shift,le_add_iff_nonneg_right]
    split <;> simp [hu]
  · simpa only [one_mul] using (abs_le.mp (h.lip (shift_bound n r j hu le_rfl))).2

end Transpose.Weak
