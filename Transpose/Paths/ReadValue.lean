module

public import Transpose.Paths.ResolutionMerge
public import Transpose.Cells.Dual

@[expose] public section

/-! A linear evaluation of a real diagram potential. The time and
width parameters are explicit so there are only finite sums. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset Cells Eval
open scoped Classical
variable {d q : ℕ} {T : Theory d}

namespace Sector

def value (p : Sector T) (q : ℕ) (ρ : Readout T) (V : Potential) : ℝ :=
  ∑ i ∈ range (q+2), V p.h i * ρ (p.cell i)

theorem value_choices (p : Sector T) (q : ℕ) (ρ : Readout T) (V : Potential) :
    p.value q ρ V = ∑ i ∈ choices d q p.h, V p.h i * ρ (p.cell i) := by
  symm
  rw [value,choices]
  refine sum_subset (filter_subset _ _) ?_
  intro i hi hn
  rw [p.cell_zero (fun h => hn (mem_filter.mpr ⟨hi,h⟩)),map_zero,mul_zero]

theorem centered_cell (p : Sector T) (hp : Centered T p.P) (i : ℕ) :
    Compatible T (Fin d) (p.cell i) := by
  intro X hx
  rw [cell,atVal,← Matrix.mul_assoc, ← up_mul,hp X hx, up_mul,Matrix.mul_assoc,
    T.natural_p hx,← Matrix.mul_assoc]

theorem value_final {p : Sector T} {ρ : Readout T} (hp : Centered T p.P)
    (l : Level d q p.h) (V : Potential) (μ : Sq T.ι →ₗ[ℝ] ℝ)
    (he : ∀ P, Compatible T (Fin d) P → ρ P = μ (last P)) :
    p.value q ρ V = d * μ p.P * payout V d q p.h := by
  rw [value,payout,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ q+1 := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [he _ (p.centered_cell hp i), p.cell_trace l.width hi',map_smul,smul_eq_mul]
  ring

theorem value_initial (hd : 2 ≤ d) {ρ : Readout (Theory.start d)}
    (hρ : Good _ ρ) (hs : Supported _ ρ (1-d)) (V : Potential) :
    (origin hd).value 0 ρ V = V (seed d) 0 * d := by
  let p := origin hd
  have hz : ρ (p.cell 1) = 0 := by
    have h := hs (p.cell 1)
    rw [cell,p.val_act,map_smul,smul_eq_mul,← sub_eq_zero,← sub_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by
      have ht : ct p.h 1 = 1 := by change ct (seed d) 1 = 1; simp [ct,seed]
      have hp : (0:ℝ) < d := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hd)
      linarith)
  have h₁ : ρ (p.cell 0) = d := by
    have h := congrArg ρ (p.exhaustion (w := 1) (by change seed d 1 = 0; simp [seed]))
    change ρ (∑ i ∈ range 2, p.cell i) = ρ (up (Fin d) 1) at h
    rw [up_one, hρ.mass, sum_range_succ,sum_range_one,map_add,hz,add_zero] at h
    exact h
  change p.value 0 ρ V = _
  rw [value,show 0+2 = 1+1 by rfl,sum_range_succ,sum_range_one,hz,h₁,mul_zero,add_zero]
  rfl

end Sector

namespace Resolution
variable (D : Resolution T q)
def value (ρ : Readout T) (V : Potential) := ∑ j, (D.part j).value q ρ V

theorem combined_cell (h : ↥D.names) (i : ℕ) :
    (D.combined h).cell i = ∑ j ∈ D.fiber h, (D.part j).cell i := by
  change up (Fin d) (D.aggregate h) * T.sp.p (ct h i) = _
  rw [aggregate,up_sum,Matrix.sum_mul]
  exact sum_congr rfl fun j hj => by rw [Sector.cell,Sector.atVal,D.mem_fiber.mp hj]

theorem combined_value (ρ : Readout T) (V : Potential) (h : ↥D.names) :
    (D.combined h).value q ρ V = ∑ j ∈ D.fiber h, (D.part j).value q ρ V := by
  unfold Sector.value
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [D.combined_cell, map_sum,Finset.mul_sum]
  exact sum_congr rfl fun j hj => by rw [D.mem_fiber.mp hj]; rfl

theorem merge_value (ρ : Readout T) (V : Potential) :
    D.merge.value ρ V = D.value ρ V := by
  change ∑ h : ↥D.names, (D.combined h).value q ρ V = _
  simp_rw [D.combined_value]
  exact D.fiber_sum _

end Resolution
end Transpose.Paths
