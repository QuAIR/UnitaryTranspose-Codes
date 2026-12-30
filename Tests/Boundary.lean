import Results

/-! Small checks at points where a change of convention alters the statement. -/
noncomputable section
set_option autoImplicit false
open Transpose Matrix
namespace BoundaryTests

/-- A cyclic permutation with a phase on just one leg. -/
def device : Op 3 := !![0, 1, 0; 0, 0, Complex.I; 1, 0, 0]

theorem unitary : Iso device := by
  unfold Iso
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [device,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,
      Matrix.one_apply,Complex.I_mul_I]

/-- Coefficient matrix of an unnormalized entangled vector. A complex
relative phase and a change in support distinguish all three actions. -/
example :
    let ψ : Op 3 := 1
    (deviceᵀ * ψ) 2 1 = Complex.I ∧
    (deviceᴴ * ψ) 2 1 = -Complex.I ∧
    (Compiler.bar device * ψ) 2 1 = 0 := by
  norm_num [device,Compiler.bar,Matrix.conjTranspose_apply]

/-- Testing the off-diagonal matrix unit catches changes invisible on
the three computational-basis output distributions. -/
example :
    let X : Op 3 := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
    (deviceᵀ * X * Compiler.bar device) 2 1 = Complex.I ∧
    (deviceᴴ * X * device) 2 1 = -Complex.I := by
  norm_num [device,Compiler.bar,Matrix.conjTranspose_apply,Matrix.mul_apply,Fin.sum_univ_succ]

example : 0 ∉ Paper.channel 3 := Paper.no_zero (by decide)

/-- A real separation of admissible sets. This uses a constructed
five-query circuit and a dummy call, without assuming an optimal cost. -/
example : Feasible .free 2 6 ∧ ¬ Feasible .reset 2 6 := by
  refine ⟨Execution.free_pad (by decide) (q := 5) (by decide)
    (feasible_all (d := 2) (by decide) .free),fun h => ?_⟩
  obtain ⟨k,hk⟩ := Cells.reset_count (by decide) h
  omega

example : Cells.Legal 3 (Cells.seed 3) 0 ∧ Cells.Legal 3 (Cells.seed 3) 1 ∧
    Cells.gap (Cells.seed 3) 0 1 = 3 := by
  norm_num [Cells.seed,Cells.Legal,Cells.gap,Cells.ct]

example : ¬ Cells.Legal 3 (Cells.rect 3 2) 1 ∧
    Cells.Legal 3 (Cells.rect 3 2) 2 ∧ ¬ Cells.Legal 3 (Cells.rect 3 2) 3 ∧
    Cells.prob 3 (Cells.rect 3 2) 3 2 = 1 := by
  norm_num [Cells.Legal,Cells.rect,Cells.prob,Cells.ct,Finset.prod_range_succ]

/-- The smaller corner of the two-path rotation is attained for d = 2. -/
example : Cells.gap (Cells.seed 2) 0 1 = 2 ∧
    (Cells.cosine 2 * 1 - (1/(2:ℝ))*Real.sqrt 3)^2 = 0 := by
  constructor
  · norm_num [Cells.seed,Cells.ct,Cells.gap]
  have h : Cells.cosine 2 = Real.sqrt 3 / 2 := by
    unfold Cells.cosine
    rw [show 1 - (1/(2:ℝ))^2 = 3/4 by norm_num, Real.sqrt_div (by norm_num)]
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [h]
  ring

example : Freeze.Fits 8000 0 ∧ Freeze.shortCost 0 = 7000 := by
  unfold Freeze.Fits
  decide
example : Freeze.Fits 12000 1 ∧ ¬ Freeze.Fits 12000 0 := by
  unfold Freeze.Fits
  decide

example (d : ℕ) (h : Cells.Columns) (i j : ℕ)
    (hi : Cells.LowFree.M d ≤ d + Lower.margin d + Cells.ct h i)
    (hj : Cells.LowFree.M d ≤ d + Lower.margin d + Cells.ct h j) :
    Lower.position d h i = Lower.position d h j ∧
    Lower.velocity d h i = Lower.velocity d h j := by
  simp [Lower.position,Lower.velocity,Lower.clippedCoord,min_eq_right hi,min_eq_right hj]

/-- A repeated coordinate on the boundary of the cube. -/
example : ∃ F J, Paper.ComparisonOn 2 2 5 128 F J ∧
    F (fun _ => 2) 0 = F (fun _ => 2) 1 := by
  have h : ∃ F J, Paper.ComparisonOn 2 2 5 128 F J := by
    simpa [show (4:ℝ)+1 = 5 by norm_num] using Paper.comparison_for_size (θ := 1) (by norm_num) le_rfl 2
  obtain ⟨F,J,h⟩ := h
  refine ⟨F,J,h,?_⟩
  have hc := h.cross (fun _ => 2) (by intro k; norm_num) 1 0
  norm_num [Weak.K] at hc
  nlinarith [sq_nonneg (F (fun _ => 2) 0 - F (fun _ => 2) 1)]

example : ∃ F J, Paper.ComparisonOn 0 2 5 128 F J := by
  simpa [show (4:ℝ)+1 = 5 by norm_num] using Paper.comparison_for_size (θ := 1) (by norm_num) le_rfl 0

/-- Both lower bounds include the lower threshold. -/
example (d : ℕ) (hd : 2 ≤ d) (h : 100 ≤ Real.log d) :
    (d:ℝ)*(1/2*Real.log d-2*Real.log (Real.log d)-14) ≤ (queries .reset d:ℝ) ∧
    (d:ℝ)*(1/4*Real.log d-7/4*Real.log (Real.log d)-22) ≤ (queries .free d:ℝ) :=
  lower_explicit d hd h

/-- The first allowed upper bracket uses the same two minima. -/
example {d : ℕ} (hd : 2 ≤ d) (hl : (1000000:ℝ)^3 ≤ Real.log d)
    (hu : Real.log d < (1000001:ℝ)^3) :
    (queries .free d:ℝ) ≤ 1/4*scale d + 50000000002*d*1000000 := by
  have h := estimates_at hd (n := 1000000) le_rfl (by norm_num at hl ⊢; exact hl)
    (by norm_num at hu ⊢; exact hu)
  exact_mod_cast h.2.2

end BoundaryTests
