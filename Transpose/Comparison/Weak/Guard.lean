module

public import Transpose.Comparison.Weak.Toll

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

open Finset

def cost (n : ℕ) (r : Marks) (a : ℝ) : ℝ :=
  a + ∑ k ∈ range (n+1), fee n (r k-a) - N n * width n

def guardVal (n : ℕ) (i : ℕ) (r : Marks) : ℝ :=
  sInf (cost n r '' Set.Ici (r i))

theorem cost_bounds (n : ℕ) (r : Marks) (a : ℝ) :
    a-3*N n*width n ≤ cost n r a ∧ cost n r a ≤ a := by
  have hl := sum_le_sum (s := range (n+1)) (fun k _ => fee_low n (r k-a))
  have hu := sum_le_sum (s := range (n+1)) (fun k _ => fee_high n (r k-a))
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hl hu
  unfold cost N
  constructor <;> linarith

theorem guard_lower {x : ℝ} (h : ∀ a, r i ≤ a → x ≤ cost n r a) :
    x ≤ guardVal n i r := by
  refine le_csInf ⟨cost n r (r i),r i,Set.self_mem_Ici,rfl⟩ ?_
  rintro _ ⟨a,ha,rfl⟩
  exact h _ ha

theorem guard_low (n i : ℕ) (r : Marks) :
    r i - 3*N n*width n ≤ guardVal n i r := by
  apply guard_lower
  exact fun a ha => (sub_le_sub_right ha _).trans (cost_bounds _ _ _).1

theorem guard_le (n : ℕ) (h : r i ≤ a) : guardVal n i r ≤ cost n r a := by
  refine csInf_le ?_ ⟨a,h,rfl⟩
  refine ⟨r i - 3*N n*width n, ?_⟩
  rintro _ ⟨b,hb,rfl⟩
  exact (sub_le_sub_right (show r i ≤ b from hb) _).trans (cost_bounds _ _ _).1

theorem guard_high (n i : ℕ) (r : Marks) : guardVal n i r ≤ r i :=
  (guard_le n le_rfl).trans (cost_bounds _ _ _).2

theorem cost_raise (h : ∀ k ≤ n, r k ≤ s k + u) (x : ℝ) :
    cost n r (x+u) ≤ cost n s x + u := by
  have hh := sum_le_sum (s := range (n+1)) (fun k hk =>
    fee_mono n (show r k-(x+u) ≤ s k-x by
      linarith only [h k (Nat.le_of_lt_succ (mem_range.mp hk))]))
  unfold cost
  linarith only [hh]

theorem guard_raise (hi : i ≤ n) (h : ∀ k ≤ n, r k ≤ s k + u) :
    guardVal n i r ≤ guardVal n i s + u := by
  rw [← sub_le_iff_le_add]
  apply guard_lower
  intro a ha
  rw [sub_le_iff_le_add]
  exact (guard_le n ((h i hi).trans (add_le_add_left ha u))).trans (cost_raise h a)

theorem guard_nice (hi : i ≤ n) : Nice n (guardVal n i) where
  mono := by
    intro r s h
    simpa using guard_raise (r := r) (s := s) (u := 0) hi (by simpa)
  lip := by
    intro r s u h
    have he : ∀ k ≤ n, r k ≤ s k + u := by
      intro k hk
      linarith [(abs_le.mp (h k hk)).2]
    have hf : ∀ k ≤ n, s k ≤ r k + u := by
      intro k hk
      linarith [(abs_le.mp (h k hk)).1]
    rw [one_mul,abs_sub_le_iff]
    constructor <;> linarith only [guard_raise hi he,guard_raise hi hf]

theorem guard_order (n : ℕ) (h : r i ≤ r j) :
    0 ≤ guardVal n j r - guardVal n i r ∧
      guardVal n j r - guardVal n i r ≤ r j-r i := by
  constructor
  · exact sub_nonneg.mpr (guard_lower (fun _ ha => guard_le n (h.trans ha)))
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  apply guard_lower
  intro a ha
  rw [sub_le_iff_le_add]
  exact (guard_le n (by linarith : r j ≤ a+(r j-r i))).trans
    (cost_raise (by intro k _; linarith) a)

theorem guard_same (hj : j ≤ n) (h : r i ≤ r j)
    (ht : r j-r i ≤ width n) : guardVal n i r = guardVal n j r := by
  refine le_antisymm (sub_nonneg.mp (guard_order n h).1) ?_
  apply guard_lower
  intro a ha
  rcases le_or_gt (r j) a with hl|hl
  · exact guard_le n hl
  refine (guard_le (i := j) (r := r) n le_rfl).trans ?_
  have hh := fee_jump n (sub_nonpos.mpr (le_refl (r j))) (sub_pos.mpr hl)

  have hm := single_le_sum (s := range (n+1))
    (f := fun k => fee n (r k-a)-fee n (r k-r j))
    (fun k _ => sub_nonneg.mpr (fee_mono n (by linarith)))
    (mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [sum_sub_distrib] at hm
  unfold cost
  linarith only [hm,hh,ht,ha]

theorem swap_bound (hi : i ≤ n) (hj : j ≤ n) {k : ℕ} (hk : k ≤ n) :
    Equiv.swap i j k ≤ n := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

theorem guard_swap (hi : i ≤ n) (hj : j ≤ n) (r : Marks) :
    guardVal n i (r ∘ Equiv.swap i j) = guardVal n j r := by
  have he : cost n (r ∘ Equiv.swap i j) = cost n r := by
    ext x
    unfold cost
    congr 2
    exact sum_bij (fun k _ => Equiv.swap i j k)
      (fun k hk => mem_range.mpr (Nat.lt_succ_of_le
        (swap_bound hi hj (Nat.le_of_lt_succ (mem_range.mp hk)))))
      (fun _ _ _ _ he => (Equiv.swap i j).injective he)
      (fun k hk => ⟨Equiv.swap i j k, mem_range.mpr (Nat.lt_succ_of_le
        (swap_bound hi hj (Nat.le_of_lt_succ (mem_range.mp hk)))),Equiv.swap_apply_self _ _ _⟩)
      (fun _ _ => rfl)
  simp [guardVal,he]

end Transpose.Weak
