import Results

/-!
Read this file as a second statement of the problem.  The first four
definitions use only complex matrices, sums, and indices.  They do not
refer to any definitions in the proof library.  The quantifiers in the
two endpoint tests make sense without inspecting an auxiliary diagram.

This downstream check is never imported by the proof that it audits.
-/
noncomputable section
set_option autoImplicit false
open Matrix Filter Real
open scoped Topology
namespace Entrywise

abbrev Gate (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Columns (d m : ℕ) := Matrix (Fin m × Fin d) (Fin d) ℂ
variable {d q m : ℕ}

/-- An ordinary query preserves the memory index and uses U in every block. -/
def slot (m : ℕ) (U : Gate d) :
    Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then U x.2 y.2 else 0

/-- Every intermediate memory is finite and nonempty. An isometry is
chosen once for all U. There is no oracle input at depth zero. -/
def built (d : ℕ) : (q m : ℕ) → (Gate d → Columns d m) → Prop
  | 0, m, W => 0 < m ∧ ∃ A : Columns d m, Aᴴ * A = 1 ∧ W = fun _ => A
  | q+1, m, W => 0 < m ∧
    ∃ (n : ℕ) (V : Gate d → Columns d n)
      (A : Matrix (Fin m × Fin d) (Fin n × Fin d) ℂ),
      built d q n V ∧ Aᴴ * A = 1 ∧ W = fun U => A * (slot n U * V U)

/-- Only memory index zero may have amplitude. The phase can depend on U. -/
def reset (d : ℕ) : Set ℕ :=
  {q | ∃ (m : ℕ) (W : Gate d → Columns d m), built d q m W ∧
    ∀ U : Gate d, Uᴴ * U = 1 → ∃ z : ℂ, star z * z = 1 ∧
      ∀ a i j, W U (a,i) j = if a.val = 0 then z * U j i else 0}

/-- The data-output entry (i,k) on input |j⟩⟨l|, after summing out
the memory, must be that of the transposed unitary channel. -/
def unrestricted (d : ℕ) : Set ℕ :=
  {q | ∃ (m : ℕ) (W : Gate d → Columns d m), built d q m W ∧
    ∀ U : Gate d, Uᴴ * U = 1 → ∀ i k j l,
      (∑ a, W U (a,i) j * star (W U (a,k) l)) = U j i * star (U l k)}

open Transpose

theorem slot_eq (m : ℕ) (U : Gate d) : slot m U = forward m U := by
  ext x y
  simp [slot,forward,Matrix.one_apply,ite_mul]

theorem model (hd : 2 ≤ d) (W : Gate d → Columns d m) :
    built d q m W ↔ Realizes d q m W := by
  constructor
  · induction q generalizing m with
    | zero =>
      rw [built]
      rintro ⟨_,A,hA,rfl⟩
      exact .initial A hA
    | succ q ih =>
      rw [built]
      rintro ⟨_,n,V,A,hV,hA,rfl⟩
      simp only [slot_eq]
      exact .next (ih V hV) A hA
  · intro h
    have hd' : 0 < d := by omega
    induction h with
    | initial A hA =>
      rw [built]
      exact ⟨memory_nonempty hd' (.initial A hA),A,hA,rfl⟩
    | next prev A hA ih =>
      rw [built]
      exact ⟨memory_nonempty hd' (.next prev A hA),_,_,A,ih,hA,by simp only [slot_eq]⟩

theorem zero_entry (V : Columns d m) (U : Gate d) (z : ℂ) (hm : 0 < m) :
    (∀ a i j, V (a,i) j = if a.val = 0 then z * U j i else 0) ↔
    V = target U (z • basisEnv ⟨0,hm⟩) := by
  have aux (a : Fin m) (i j : Fin d) :
      target U (z • basisEnv ⟨0,hm⟩) (a,i) j = if a.val = 0 then z * U j i else 0 := by
    simp [target,basisEnv,Fin.ext_iff,mul_ite,ite_mul]
  constructor
  · intro h
    ext ⟨a,i⟩ j
    exact (h a i j).trans (aux a i j).symm
  · rintro rfl
    exact aux

theorem reset_iff (hd : 2 ≤ d) : q ∈ reset d ↔ Feasible .reset d q := by
  have hp : 0 < d := by omega
  rw [feasible_reset_iff hp]
  constructor
  · rintro ⟨m,W,hW,h⟩
    have hw := (model hd W).mp hW
    have hm := memory_nonempty hp hw
    refine ⟨m,hm,W,hw,?_⟩
    intro U hU
    obtain ⟨z,hz,hv⟩ := h U hU
    exact ⟨z,hz,(zero_entry _ _ _ hm).mp hv⟩
  · rintro ⟨m,hm,W,hW,h⟩
    refine ⟨m,W,(model hd W).mpr hW,?_⟩
    intro U hU
    obtain ⟨z,hz,hv⟩ := h U hU
    exact ⟨z,hz,(zero_entry _ _ _ hm).mpr hv⟩

theorem unrestricted_iff (hd : 2 ≤ d) : q ∈ unrestricted d ↔ Feasible .free d q := by
  rw [feasible_free_iff (by omega : 0 < d)]
  constructor
  · rintro ⟨m,W,hW,h⟩
    exact ⟨m,W,(model hd W).mp hW,fun U hU => data_iff.mpr (h U hU)⟩
  · rintro ⟨m,W,hW,h⟩
    exact ⟨m,W,(model hd W).mpr hW,fun U hU => data_iff.mp (h U hU)⟩

/-- At depth zero a fixed circuit cannot preserve a coherence for I
and reverse it for a diagonal unitary. This works for every d ≥ 2. -/
theorem zero_impossible (hd : 2 ≤ d) : 0 ∉ unrestricted d := by
  rintro ⟨m,W,hw,h⟩
  rw [built] at hw
  obtain ⟨_,A,_,rfl⟩ := hw
  let u : Fin d := ⟨0,by omega⟩
  let v : Fin d := ⟨1,by omega⟩
  have hne : v ≠ u := by simp [u,v]
  let z (i : Fin d) : ℂ := if i = u then -1 else 1
  have hu : (diagonal z)ᴴ * diagonal z = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst j
        by_cases hi : i = u <;> simp [z,hi]
      · simp [Matrix.conjTranspose_apply,hij]
    · intro k _ hki
      simp [Matrix.conjTranspose_apply,Matrix.diagonal_apply,hki]
    · simp
  have hh := (h 1 (by simp) u v u v).symm.trans (h (diagonal z) hu u v u v)
  norm_num [z,hne] at hh

/-- The asymptotics refer to least positive integers for the two explicit
matrix tests above. The uniform finite upper bound is only a feasibility
guarantee. No assumptions appear in the statement. -/
theorem costs :
    ∃ R E : ℕ → ℕ,
      (∀ d : ℕ, 2 ≤ d → IsLeast (reset d) (R d) ∧
        IsLeast (unrestricted d) (E d) ∧ 0 < E d ∧ E d ≤ R d ∧ R d ≤ 2*(d-1)*d+1) ∧
      Tendsto (fun d => (R d:ℝ) / ((d:ℝ) * log d)) atTop (𝓝 (1/2:ℝ)) ∧
      Tendsto (fun d => (E d:ℝ) / ((d:ℝ) * log d)) atTop (𝓝 (1/4:ℝ)) ∧
      Tendsto (fun d => (R d:ℝ) / (E d:ℝ)) atTop (𝓝 (2:ℝ)) := by
  refine ⟨queries .reset,queries .free,?_,reset_limit,free_limit,cost_ratio⟩
  intro d hd
  have hr := queries_spec .reset hd
  have he := queries_spec .free hd
  have hx := (unrestricted_iff hd).mpr he.1
  refine ⟨⟨(reset_iff hd).mpr hr.1,fun _ h => hr.2 _ ((reset_iff hd).mp h)⟩,
    ⟨hx,fun _ h => he.2 _ ((unrestricted_iff hd).mp h)⟩,
    Nat.pos_of_ne_zero ?_,queries_compare hd,hr.2 _ (feasible_all hd .reset)⟩
  intro eq
  exact zero_impossible hd (eq ▸ hx)

end Entrywise

#print Entrywise.built
#print Entrywise.reset
#print Entrywise.unrestricted
#check Entrywise.costs
#print axioms Entrywise.model
#print axioms Entrywise.reset_iff
#print axioms Entrywise.unrestricted_iff
#print axioms Entrywise.zero_impossible
#print axioms Entrywise.costs
