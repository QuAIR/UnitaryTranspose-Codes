module

public import Transpose.Paths.Sector
public import Transpose.Paths.Route.End

@[expose] public section

/-! Exhaustion of every possible next spectral value by a legal cell.
An arbitrary nonempty diagram has a variable-environment terminal. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Sector
open Matrix Finset Cells Compiler
variable {d i j w N : ℕ} {T : Theory d} (p : Sector T)

theorem val_absorb (a : ℝ) : up (Fin d) p.P * p.atVal a = p.atVal a := by
  rw [atVal,← Matrix.mul_assoc,p.proj.up_proj.idempotent]

theorem val_orth {a b : ℝ} (hab : a ≠ b) : p.atVal a * p.atVal b = 0 := by
  rw [atVal,atVal,Matrix.mul_assoc,← Matrix.mul_assoc (T.sp.p a),← T.natural_p p.inv a,
    Matrix.mul_assoc _ (T.sp.p a),T.sp.orth hab, Matrix.mul_zero, Matrix.mul_zero]

theorem cell_orth (h : i ≠ j) : p.cell i * p.cell j = 0 :=
  p.val_orth (p.v.ct_mono.injective.ne h)

theorem val_act (a : ℝ) : T.A * p.atVal a = a • p.atVal a := by
  rw [atVal,← Matrix.mul_assoc,← T.natural p.inv,Matrix.mul_assoc,T.sp.act,Matrix.mul_smul]

theorem exhaustion (hw : p.h w = 0) :
    ∑ i ∈ range (w+1), p.cell i = up (Fin d) p.P := by
  have ha (a : ℝ) :
      (∑ i ∈ range (w+1), p.cell i) * T.sp.p a = p.atVal a := by
    rw [Matrix.sum_mul]
    by_cases hz : ∃ i ≤ w, a = ct p.h i
    · obtain ⟨i,hi,rfl⟩ := hz
      rw [sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi))]
      · rw [cell,atVal, Matrix.mul_assoc,(T.sp.proj _).idempotent]
      · intro j _ hji
        rw [cell,atVal,Matrix.mul_assoc,T.sp.orth (p.v.ct_mono.injective.ne hji),Matrix.mul_zero]
    · push Not at hz
      rw [p.val_zero hw a hz]
      exact sum_eq_zero fun i hi => by
        rw [cell,atVal,Matrix.mul_assoc,T.sp.orth
          (hz i (Nat.le_of_lt_succ (mem_range.mp hi))).symm,Matrix.mul_zero]
  calc
    _ = (∑ i ∈ range (w+1), p.cell i) * ∑ a ∈ T.sp.support, T.sp.p a := by
      rw [T.sp.total,Matrix.mul_one]
    _ = up (Fin d) p.P * ∑ a ∈ T.sp.support, T.sp.p a := by
      rw [Matrix.mul_sum,Matrix.mul_sum]
      exact sum_congr rfl fun a _ => ha a
    _ = _ := by rw [T.sp.total,Matrix.mul_one]

def mark (i : ℕ) := edge T.R (p.cell i)

theorem free (hw : p.h w = 0) :
    ∃ n : ℕ, ∃ e : Op d → Fin n → ℂ, (∀ U, Iso U → Normalized (e U)) ∧
      EqOn (∑ i ∈ range (w+1), prob d p.h w i • p.mark i) (variableEnd e) :=
  route_free (r := prob d p.h w) (lt_of_lt_of_le (by decide) p.dim)
    (fun _ hu => T.unit hu) p.proj p.nz (fun i _ => p.cell_proj i)
    (fun _ hi => p.cell_trace hw (Nat.le_of_lt_succ (mem_range.mp hi))) (p.exhaustion hw)

theorem full (e : p.h = rect d N) : p.cell N = up (Fin d) p.P := by
  have hw : p.h N = 0 := by simp [e,rect]
  have h := p.exhaustion hw
  rw [sum_eq_single_of_mem N (mem_range.mpr (Nat.lt_succ_self _))] at h
  · exact h
  · intro i hi hn
    apply p.cell_zero
    intro hl
    have hi' : i < N := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) hn
    have hx := hl.1
    simp [e,rect,hi'] at hx

theorem full_act (e : p.h = rect d N) :
    T.A * up (Fin d) p.P = (N:ℝ) • up (Fin d) p.P := by
  have hx : ct p.h N = (N:ℝ) := by simp [e,rect,ct]
  rw [← p.full e,← hx]
  exact p.val_act _

end Transpose.Paths.Sector
