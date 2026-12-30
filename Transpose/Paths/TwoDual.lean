module

public import Transpose.Paths.TwoCell
public import Transpose.Paths.Eval.BlockDual

@[expose] public section

/-! Local trace and determinant tests imply the desired inequality for
an arbitrary readout. Impossible pairs carry zero weight. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Sector
open Matrix Finset Cells Eval
variable {d q m i j : ℕ} {T : Theory d} (p : Sector T)
variable (V : Potential) (σ : JointMat T →ₗ[ℝ] ℝ)

def inVal (i j : ℕ) := V p.h i * σ (p.two i j)
def outVal (i j : ℕ) := V (grow p.h i) j *
  σ (swap T.ι (Fin d) * p.two i j * swap T.ι (Fin d))

theorem both_zero (h : p.two i j = 0) : p.outVal V σ i j = p.inVal V σ i j := by
  simp [inVal,outVal,h]

theorem mono (hp : Centered T p.P) (hs : Positive₂ T σ)
    (l : Level d q p.h) (hq : q < m) (dual : Dual d m V)
    (hi : Legal d p.h i) (hj : ¬ Legal d p.h j ∨ i = j) :
    p.outVal V σ i j ≤ p.inVal V σ i j := by
  by_cases he : Legal d (grow p.h i) j
  · have hpos := hs.proj (p.two_proj i j) (p.two_ok hp i j)
    rw [outVal,inVal]
    rcases hi.classify he with h|⟨rfl,h⟩|hl
    · subst j
      rw [p.two_solo (i := i) (j := i) (by rw [ct_grow,sub_right_comm,sub_self]; norm_num)]
      exact mul_le_mul_of_nonneg_right (dual.vertical hq l hi he) hpos
    · rw [p.two_solo (i := i) (j := i+1) (by
        rw [ct_ne _ (by omega : i+1 ≠ i),ct,ct,← h,Nat.cast_succ,
          sub_sub_sub_cancel_right,add_sub_cancel_left,inv_one,one_pow])]
      exact mul_le_mul_of_nonneg_right (dual.horizontal hq l hi h) hpos
    · rcases hj with hn|h
      · exact (hn hl).elim
      · subst j
        rw [p.two_solo (i := i) (j := i) (by rw [ct_grow,sub_right_comm,sub_self]; norm_num)]
        exact mul_le_mul_of_nonneg_right (dual.vertical hq l hi he) hpos
  exact (p.both_zero V σ (p.two_zero' hi he)).le

theorem pair_le (hp : Centered T p.P) (hs : Positive₂ T σ)
    (l : Level d q p.h) (hq : q < m) (dual : Dual d m V) (h : i ≤ j) :
    p.outVal V σ i j + p.outVal V σ j i ≤ p.inVal V σ i j + p.inVal V σ j i := by
  by_cases hi : Legal d p.h i
  · by_cases hj : Legal d p.h j
    · rcases h.eq_or_lt with he|hl
      · subst j
        have ht := p.mono V σ hp hs l hq dual hi (Or.inr rfl)
        exact add_le_add ht ht
      have hb := dual.pair hq l hl hi hj
      rw [add_comm (p.outVal V σ i j)]
      exact hs.dual (p.two_proj i j) (p.two_proj j i) (p.two_orth hl.ne)
        (p.two_ok hp i j) (p.two_ok hp j i) (p.two_relation hl.ne)
        (p.v.gap hj hl) (sub_nonneg.mpr hb.tr) hb.det
    exact add_le_add (p.mono V σ hp hs l hq dual hi (.inl hj))
      (p.both_zero V σ (p.two_zero hj i)).le
  have e := (p.both_zero V σ (p.two_zero hi j)).le
  by_cases hj : Legal d p.h j
  · exact add_le_add e (p.mono V σ hp hs l hq dual hj (.inl hi))
  exact add_le_add e (p.both_zero V σ (p.two_zero hj i)).le

theorem sum_pairs (hp : Centered T p.P) (hs : Positive₂ T σ)
    (l : Level d q p.h) (hq : q < m) (dual : Dual d m V) (I : Finset ℕ) :
    ∑ i ∈ I, ∑ j ∈ I, p.outVal V σ i j ≤ ∑ i ∈ I, ∑ j ∈ I, p.inVal V σ i j := by
  have hh : ∀ i j, p.outVal V σ i j + p.outVal V σ j i ≤ p.inVal V σ i j + p.inVal V σ j i := by
    intro i j
    rcases le_total i j with h|h
    · exact p.pair_le V σ hp hs l hq dual h
    rw [add_comm,add_comm (p.inVal V σ i j)]
    exact p.pair_le V σ hp hs l hq dual h
  have h := sum_le_sum (s := I) fun i _ => sum_le_sum (s := I) (fun j _ => hh i j)
  simp only [sum_add_distrib] at h
  conv at h =>
    lhs; rhs; rw [sum_comm]
  conv at h =>
    rhs; rhs; rw [sum_comm]
  linarith only [h]

end Transpose.Paths.Sector
