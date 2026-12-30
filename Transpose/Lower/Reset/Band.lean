module

public import Transpose.Cells.Dual

@[expose] public section

/-! A reset comparison need only be designed on diagrams with an empty
column k.  In a two-mark step whose larger mark is k we still test the
one-step continuation into the overflow region.  It can subsequently
be replaced by a common lower value, preserving the determinant test. -/
noncomputable section
set_option autoImplicit false
namespace Transpose
open Cells Finset

theorem Cells.PairBound.lower_left {g x y u v w : ℝ} (h : PairBound g x y u v)
    (hg : 1 ≤ g) (hw : w ≤ u) : PairBound g x y w v := by
  have h₁ : 0 ≤ g^2-1 := by nlinarith
  have h₂ : 0 ≤ (g^2*(x-u)+(y-x)) * (g^2*(y-v)+(x-y)) := by
    nlinarith only [mul_le_mul_of_nonneg_left h.det (sq_nonneg g),
      mul_nonneg h₁ (sq_nonneg (x-y))]
  have h₃ : 0 ≤ g^2*(y-v)+(x-y) := by
    by_contra! hn
    have hp : 0 < g^2*(x-u)+(y-x) := by
      linarith only [hn,mul_le_mul_of_nonneg_left h.tr (sq_nonneg g)]
    exact (mul_neg_of_pos_of_neg hp hn).not_ge h₂
  refine ⟨by linarith only [h.tr,hw],?_⟩
  linarith only [h.det,mul_nonneg (sub_nonneg.mpr hw) h₃]

namespace LowReset

variable {d q k : ℕ} {V : Potential}

structure Band (d q k : ℕ) (V : Potential) : Prop where
  vertical : ∀ {m h i}, m < q → Level d m h → h k = 0 → i < k →
    Legal d h i → Legal d (grow h i) i → V (grow h i) i ≤ V h i
  horizontal : ∀ {m h i}, m < q → Level d m h → h k = 0 → i < k →
    Legal d h i → h i = h (i+1) → V (grow h i) (i+1) ≤ V h i
  pair : ∀ {m h i j}, m < q → Level d m h → h k = 0 →
    i < j → Legal d h i → Legal d h j →
    PairBound (gap h i j) (V h i) (V h j) (V (grow h j) i) (V (grow h i) j)

private theorem exists_floor (d k : ℕ) (V : Potential) :
    ∃ b : ℝ, ∀ h, Valid d h → h (k+1) = 0 → ∀ i, i ≤ k → b ≤ V h i := by
  let C := (Fin (k+1) → Fin (d+1)) × Fin (k+1)
  let read : C → ℝ := fun t =>
    V (fun j => if hj : j < k+1 then (t.1 ⟨j,hj⟩).val else 0) t.2.val
  obtain ⟨b,hb⟩ := (Set.finite_range read).bddBelow
  refine ⟨b,?_⟩
  intro h v hz i hi
  let t : C := (fun j => ⟨h j, Nat.lt_succ_of_le (v.le j)⟩,⟨i,Nat.lt_succ_of_le hi⟩)
  apply hb
  refine ⟨t,?_⟩
  dsimp [read,t]
  congr 1
  funext j
  split
  · rfl
  · next hj => exact (v.zero hz (Nat.le_of_not_lt hj)).symm

theorem Band.extend (h : Band d q k V) :
    ∃ W : Potential, Dual d q W ∧ ∀ a, a k = 0 → W a = V a := by
  obtain ⟨b,hb⟩ := exists_floor d k V
  let W : Potential := fun a i => if a k = 0 then V a i else b
  refine ⟨W,?_,fun a ha => by funext i; simp [W,ha]⟩
  have ho {a : Columns} (ha : a k ≠ 0) (i : ℕ) : grow a i k ≠ 0 := by
    by_cases he : k = i
    · subst i; simp
    rw [grow_ne _ he]
    exact ha
  have hmin {a : Columns} {i : ℕ} (v : Valid d a) (ha : a k = 0)
      (hi : Legal d a i) : b ≤ V a i :=
    hb a v (v.zero ha (Nat.le_succ k)) i (hi.le v ha)
  constructor
  · intro m a i hm l hi hg
    by_cases ha : a k = 0
    · rcases (hi.le l.toValid ha).eq_or_lt with he|he
      · subst i; simpa [W,ha] using hmin l.toValid ha hi
      simpa [W,grow_ne _ he.ne',ha] using h.vertical hm l ha he hi hg
    simp [W,ha,ho ha i]
  · intro m a i hm l hi hg
    by_cases ha : a k = 0
    · rcases (hi.le l.toValid ha).eq_or_lt with he|he
      · subst i; simpa [W,ha] using hmin l.toValid ha hi
      simpa [W,grow_ne _ he.ne',ha] using h.horizontal hm l ha he hi hg
    simp [W,ha,ho ha i]
  · intro m a i j hm l hij hi hj
    by_cases ha : a k = 0
    · have hk := hj.le l.toValid ha
      have hik := hij.trans_le hk
      have hp := h.pair hm l ha hij hi hj
      rcases hk.eq_or_lt with he|he
      · subst j
        have hv := l.toValid.next hj
        have hz : grow a k (k+1) = 0 := by
          rw [grow_ne _ (by omega : k+1 ≠ k)]
          exact l.toValid.zero ha (Nat.le_succ _)
        have hp' := hp.lower_left (l.toValid.gap hj hij).le (hb _ hv hz i hik.le)
        simpa [W,grow_ne _ hik.ne',ha] using hp'
      simpa [W,grow_ne _ hik.ne',grow_ne _ he.ne',ha] using hp
    simp [W,ha,ho ha i,ho ha j]
    exact ⟨le_rfl,by simp⟩

end LowReset
end Transpose
