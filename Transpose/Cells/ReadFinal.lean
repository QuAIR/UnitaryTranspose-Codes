module

public import Transpose.Paths.ReadTransfer
public import Transpose.Freeze.Prob

@[expose] public section

/-! The free readout is an ordinary convex combination of diagram
payouts. A reset readout with one supported eigenvalue forces every
positive diagram to be the same rectangle. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells
open Finset
variable {d q k : ℕ} {h : Columns}

theorem Level.only (l : Level d q h) (hd : 2 ≤ d)
    (hw : ∀ i, Legal d h i → ct h i = k) : 1 ≤ k ∧ h = rect d k := by
  let N := Nat.find l.finite
  have he : h N = 0 := Nat.find_spec l.finite
  have hp (i : ℕ) (hi : i < N) : h i ≠ 0 := Nat.find_min l.finite hi
  have hn : 1 ≤ N := by
    by_contra! hh
    rw [show N=0 by omega] at he
    have := l.base
    omega
  have hl : Legal d h N := ⟨by omega, Or.inr (by have := hp (N-1) (by omega); omega)⟩
  have hx : N = k := by
    have hm := hw N hl
    rw [ct,he,Nat.cast_zero,sub_zero] at hm
    exact_mod_cast hm
  rw [← hx]
  refine ⟨hn,?_⟩
  have ht (i : ℕ) (hi : i < N) : h i = d := by
    induction i with
    | zero =>
      by_contra hne
      have h₀ : Legal d h 0 := ⟨lt_of_le_of_ne l.atMost hne, Or.inl rfl⟩
      exact (l.toValid.ct_mono hi).ne ((hw _ h₀).trans (hw _ hl).symm)
    | succ i ih =>
      by_contra hne
      have hh := lt_of_le_of_ne (l.toValid.le _) hne
      have h₀ : Legal d h (i+1) := ⟨hh,Or.inr (by
        rw [Nat.add_sub_cancel,ih (by omega)]; exact hh)⟩
      exact (l.toValid.ct_mono hi).ne ((hw _ h₀).trans (hw _ hl).symm)
  funext i
  by_cases hi : i < N
  · simp [rect,hi,ht i hi]
  simp [rect,hi,l.toValid.zero he (le_of_not_gt hi)]

theorem payout_single (l : Level d q h) (hd : 2 ≤ d) (V : Potential)
    (hw : ∀ i, Legal d h i → ct h i = k) : payout V d q h = V (rect d k) k := by
  have e := (l.only hd hw).2
  have ht : ct h k = k := by simp [ct,e,rect]
  have hs := prob_sum (d := d) (by omega) l.sorted l.width
  rw [payout]
  conv_rhs => rw [← one_mul (V _ _),← hs,Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  by_cases hl : Legal d h i
  · have he : i = k := l.toValid.ct_mono.injective ((hw _ hl).trans ht.symm)
    rw [he,e]
  rw [prob_zero l.toValid hl (Nat.le_of_lt_succ (mem_range.mp hi)),zero_mul,zero_mul]

end Transpose.Cells

namespace Transpose.Paths
open Matrix Finset Cells Eval
variable {d q k : ℕ} {T : Theory d} {ρ : Readout T}

theorem Sector.sole {p : Sector T} (hp : Centered T p.P)
    (μ : Sq T.ι →ₗ[ℝ] ℝ) (hμ : 0 < μ p.P)
    (he : ∀ P, Compatible T (Fin d) P → ρ P = μ (last P))
    (hs : Supported T ρ k) (i : ℕ) (hi : Legal d p.h i) : ct p.h i = k := by
  obtain ⟨r,hr,h⟩ := p.cell_pos hi
  have hn : 0 < ρ (p.cell i) := by
    rw [he _ (p.centered_cell hp i),h,map_smul,smul_eq_mul]
    exact mul_pos hr hμ
  have ht := hs (p.cell i)
  have ha : T.A * p.cell i = ct p.h i • p.cell i := p.val_act _
  rw [ha,map_smul,smul_eq_mul] at ht
  exact mul_right_cancel₀ hn.ne' ht

theorem Resolution.terminal (hd : 2 ≤ d) (D : Resolution T q) (hc : D.central)
    (hf : Free T ρ) (V : Potential) (hv : D.value ρ V ≤ V (seed d) 0 * d) :
    ∃ h, Level d q h ∧ payout V d q h ≤ V (seed d) 0 ∧
      ∀ k : ℕ, Supported T ρ k → ∀ i, Legal d h i → ct h i = k := by
  obtain ⟨μ,h₁,hpos,he⟩ := hf
  have hn (i : D.J) : 0 ≤ μ (D.part i).P := by
    have hh := hpos _ (hc i)
    rwa [(D.part i).proj.adj,(D.part i).proj.idempotent] at hh
  have hm : ∑ i, μ (D.part i).P = 1 := by rw [← map_sum,D.total,h₁]
  have hx : ∃ i, 0 < μ (D.part i).P := by
    by_contra! h
    have hu := sum_nonpos (s := univ) (fun i _ => h i)
    linarith
  have hc' : ∃ i, 0 < μ (D.part i).P ∧ payout V d q (D.part i).h ≤ V (seed d) 0 := by
    by_contra! h
    have ht : V (seed d) 0 * d < D.value ρ V := by
      have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
      have heq : V (seed d) 0 * d = ∑ i, (d:ℝ)*μ (D.part i).P*V (seed d) 0 := by
        rw [← Finset.sum_mul,← Finset.mul_sum,hm,mul_one,mul_comm]
      rw [heq,Resolution.value]
      apply sum_lt_sum
      · intro i _
        rw [Sector.value_final (hc i) (D.level i) V μ he]
        rcases (hn i).eq_or_lt with hz|hp
        · simp [← hz]
        exact (mul_lt_mul_of_pos_left (h i hp) (mul_pos hd' hp)).le
      obtain ⟨i,hi⟩ := hx
      refine ⟨i,mem_univ i,?_⟩
      rw [Sector.value_final (hc i) (D.level i) V μ he]
      exact mul_lt_mul_of_pos_left (h i hi) (mul_pos hd' hi)
    exact hv.not_gt ht
  obtain ⟨i,hi,hv'⟩ := hc'
  exact ⟨_,D.level i,hv',fun _ hs => Sector.sole (hc i) μ hi he hs⟩

end Transpose.Paths
