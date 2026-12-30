module

public import Transpose.Model.Mixed
public import Transpose.Model.Special
public import Transpose.Execution.Network
public import Transpose.Endpoints.Optimum

@[expose] public section

/-!
Physical forms of the admissible sets. Neither the ordinary nor the special
unitary tests require the memory to have any prescribed dimension. The tests
quantify over a single device-independent choice of circuit.
-/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paper
open Matrix Compiler
open scoped Kronecker

/-- A fixed basis vector in the output memory, up to a scalar phase. -/
def clean (d : ℕ) : Set ℕ :=
  {q | ∃ (m : ℕ) (hm : 0 < m) (W : Op d → Frame d m),
    Realizes d q m W ∧ ∀ U : Op d, Iso U →
      ∃ z : ℂ, star z * z = 1 ∧ W U = target U (z • basisEnv ⟨0,hm⟩)}

/-- The reduced channel agrees on every input matrix, for every unitary. -/
def channel (d : ℕ) : Set ℕ :=
  {q | ∃ (m : ℕ) (W : Op d → Frame d m), Realizes d q m W ∧
    ∀ U : Op d, Iso U → ∀ X, data (W U) X = Uᵀ * X * Compiler.bar U}

/-- The same zero-register test restricted to special unitaries. -/
def cleanSU (d : ℕ) : Set ℕ :=
  {q | ∃ (m : ℕ) (hm : 0 < m) (W : Op d → Frame d m),
    Realizes d q m W ∧ ∀ U : Op d, Iso U → U.det = 1 →
      ∃ z : ℂ, star z * z = 1 ∧ W U = target U (z • basisEnv ⟨0,hm⟩)}

/-- The same output channel test restricted to special unitaries. -/
def channelSU (d : ℕ) : Set ℕ :=
  {q | ∃ (m : ℕ) (W : Op d → Frame d m), Realizes d q m W ∧
    ∀ U : Op d, Iso U → U.det = 1 → ∀ X, data (W U) X = Uᵀ * X * bar U}

theorem clean_eq {d : ℕ} (hd : 0 < d) :
    clean d = {q | Feasible .reset d q} :=
  Set.ext fun _ => (feasible_reset_iff hd).symm

theorem channel_eq {d : ℕ} (hd : 0 < d) :
    channel d = {q | Feasible .free d q} :=
  Set.ext fun _ => (feasible_free_iff hd).symm

/-- Restricting the promise leaves each set of feasible counts unchanged. -/
theorem special {d : ℕ} (hd : 2 ≤ d) (rule : EndRule) :
    {q | ∃ (m : ℕ) (W : Op d → Frame d m), Realizes d q m W ∧ ExactSU rule W} =
    {q | Feasible rule d q} := by
  have hp : 0 < d := by omega
  ext q
  constructor
  · rintro ⟨m,W,hw,h⟩
    exact ⟨m,W,hw,(exact_special_iff hp hw rule).mp h⟩
  · rintro ⟨m,W,hw,h⟩
    exact ⟨m,W,hw,(exact_special_iff hp hw rule).mpr h⟩

theorem cleanSU_eq {d : ℕ} (hd : 2 ≤ d) : cleanSU d = clean d := by
  have hp : 0 < d := by omega
  apply Set.Subset.antisymm
  · rw [clean_eq hp,← special hd]
    rintro q ⟨m,hm,W,hw,he⟩
    exact ⟨m,W,hw,basisEnv ⟨0,hm⟩,norm_basisEnv _,he⟩
  · rintro q ⟨m,hm,W,hw,he⟩
    exact ⟨m,hm,W,hw,fun U hu _ => he U hu⟩

theorem channelSU_eq {d : ℕ} (hd : 2 ≤ d) : channelSU d = channel d := by
  have hp : 0 < d := by omega
  apply Set.Subset.antisymm
  · rw [channel_eq hp,← special hd]
    rintro q ⟨m,W,hw,he⟩
    refine ⟨m,W,hw,?_⟩
    intro U hu hdet
    exact choi_target ⟨0,memory_nonempty hp hw⟩ (data_iff.mp (he U hu hdet))
  · rintro q ⟨m,W,hw,he⟩
    exact ⟨m,W,hw,fun U hu _ => he U hu⟩

theorem least {d : ℕ} (hd : 2 ≤ d) (rule : EndRule) :
    IsLeast {q | Feasible rule d q} (queries rule d) :=
  ⟨(queries_spec _ hd).1,fun _ h => (queries_spec _ hd).2 _ h⟩

/-- The same minima when the cost is read from the events of the actual sequence. -/
theorem sequence_minima {d : ℕ} (hd : 2 ≤ d) (rule : EndRule) :
    IsLeast {q | Execution.Available rule ⟨d,by omega⟩ q} (queries rule d) := by
  rw [Execution.feasible_counts]
  exact least hd rule

/-- Exactness includes arbitrary inputs entangled with a reference. -/
theorem channel_with_reference {d q : ℕ} (hd : 0 < d) :
    q ∈ channel d ↔ ∃ (m : ℕ) (W : Op d → Frame d m),
      Realizes d q m W ∧ ∀ (R : Type) [Fintype R] [DecidableEq R] (U : Op d), Iso U →
        ∀ X : Matrix (Fin d × R) (Fin d × R) ℂ,
        traceMemory ((W U ⊗ₖ (1 : Matrix R R ℂ)) * X * (W U ⊗ₖ (1 : Matrix R R ℂ))ᴴ) =
          (Uᵀ ⊗ₖ (1 : Matrix R R ℂ)) * X * (Uᵀ ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  rw [channel_eq hd]
  constructor
  · rintro ⟨m,W,hw,he⟩
    exact ⟨m,W,hw,(exact_mixed_iff hd hw).mp he⟩
  · rintro ⟨m,W,hw,he⟩
    exact ⟨m,W,hw,(exact_mixed_iff hd hw).mpr he⟩

/-- With no slots the frame is constant, but a diagonal sign flip changes
an off-diagonal matrix unit. -/
theorem no_zero {d : ℕ} (hd : 2 ≤ d) : 0 ∉ channel d := by
  rintro ⟨m,W,hw,h⟩
  cases hw with
  | initial A hA =>
    let u : Fin d := ⟨0,by omega⟩
    let v : Fin d := ⟨1,by omega⟩
    have hne : v ≠ u := by simp [u,v]
    let z (i : Fin d) : ℂ := if i = u then -1 else 1
    have hu : Iso (diagonal z) := by
      unfold Iso
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst j
          by_cases hi : i = u <;> simp [z,hi]
        · simp [Matrix.conjTranspose_apply,hij]
      · intro k _ hki
        simp [Matrix.conjTranspose_apply,Matrix.diagonal_apply,hki]
      · simp
    have hh := (data_iff.mp (h 1 (by simp [Iso])) u v u v).symm.trans
      (data_iff.mp (h (diagonal z) hu) u v u v)
    norm_num [z,hne] at hh

end Transpose.Paper
