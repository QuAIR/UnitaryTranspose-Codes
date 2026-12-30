module

public import Transpose.Paths.TwoDual

@[expose] public section

/-! Aggregate an arbitrary forward query by its prior diagram. The
centrality condition is used on the source of this transition only. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset Cells Eval
variable {d q m : ℕ} {T : Theory d} {ρ : Readout T} {ρ' : Readout T.next}
  {σ : JointMat T →ₗ[ℝ] ℝ} {V : Potential}

namespace Sector

theorem sum_in (p : Sector T) (l : Level d q p.h)
    (h : ∀ P, σ (up (Fin d) P) = ρ P) :
    ∑ i ∈ range (q+3), ∑ j ∈ range (q+3), p.inVal V σ i j = p.value q ρ V := by
  simp only [inVal,← Finset.mul_sum,← map_sum,p.two_total l,h]
  rw [value,sum_range_succ]
  have hi : ¬ Legal d p.h (q+2) := by
    intro hi
    have := hi.le p.v l.width
    omega
  rw [p.cell_zero hi,map_zero,mul_zero,add_zero]

theorem sum_row (p : Sector T) (q i : ℕ) (hi : Legal d p.h i)
    (h : ∀ Q : JointMat T, ρ' Q = σ (swap T.ι (Fin d)*Q*swap T.ι (Fin d))) :
    ∑ j ∈ range (q+3), p.outVal V σ i j = (p.child hi).value (q+1) ρ' V := by
  refine sum_congr rfl fun j _ => ?_
  rw [outVal,← h]
  rfl

end Sector
namespace Resolution
variable (D : Resolution T q)

theorem sum_out (k : D.J)
    (h : ∀ Q : JointMat T, ρ' Q = σ (swap T.ι (Fin d)*Q*swap T.ι (Fin d))) :
    ∑ i : ↥(D.kids k), (D.descendant ⟨k,i⟩).value (q+1) ρ' V =
      ∑ i ∈ range (q+3), ∑ j ∈ range (q+3), (D.part k).outVal V σ i j := by
  let F := fun i => ∑ j ∈ range (q+3), (D.part k).outVal V σ i j
  trans ∑ i ∈ D.kids k, F i
  · rw [sum_subtype (D.kids k) (p := fun i => i ∈ D.kids k) (fun _ => Iff.rfl)]
    refine sum_congr rfl fun i _ => ?_
    exact ((D.part k).sum_row q i ((D.level k).choices_iff.mp i.property) h).symm
  · have hs : D.kids k ⊆ range (q+3) := by
      intro i hi
      have ht := ((D.level k).choices_iff.mp hi).le (D.part k).v (D.level k).width
      exact mem_range.mpr (by omega)
    refine sum_subset hs ?_
    intro i _ hi
    have he : ¬ Legal d (D.part k).h i := fun hl => hi ((D.level k).choices_iff.mpr hl)
    exact sum_eq_zero fun j _ => by simp [Sector.outVal,(D.part k).two_zero he]

theorem transfer (hc : D.central) (tr : Transfer T ρ ρ')
    (hq : q < m) (dual : Dual d m V) :
    D.extend.value ρ' V ≤ D.value ρ V := by
  obtain ⟨σ,hs,hh,he⟩ := tr
  change ∑ x : D.Kid, (D.descendant x).value (q+1) ρ' V ≤ _
  rw [Fintype.sum_sigma,value]
  refine sum_le_sum fun k _ => ?_
  rw [D.sum_out k he,← (D.part k).sum_in (D.level k) hh]
  exact (D.part k).sum_pairs _ _ (hc k) hs (D.level k) hq dual _

end Resolution

theorem Eval.Reach.compare (hd : 2 ≤ d) (reach : Reach d q T ρ)
    (hm : q ≤ m) (dual : Dual d m V) :
    ∃ D : Resolution T q, D.central ∧ D.value ρ V ≤ V (seed d) 0 * d := by
  induction reach with
  | initial h h' =>
    refine ⟨Resolution.initial hd, Resolution.initial_central hd,?_⟩
    change ∑ _ : Unit, (Sector.origin hd).value 0 _ V ≤ _
    rw [Fintype.sum_unique]
    exact (Sector.value_initial hd h h' V).le
  | next _ tr _ ih =>
    obtain ⟨D,hc,hv⟩ := ih (by omega)
    exact ⟨D.extend.merge,D.extend.merge_central,
      (D.extend.merge_value _ _).le.trans ((D.transfer hc tr hm dual).trans hv)⟩

end Transpose.Paths
