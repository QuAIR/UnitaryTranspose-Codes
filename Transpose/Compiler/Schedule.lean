module

public import Transpose.Paths.SectorTower
public import Transpose.Compiler.Path
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-! Compilation of a finite schedule of marked parents. The hypotheses on a
schedule and its terminal weights involve no kernels or circuit data. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Schedule
open Cells Compiler Finset

abbrev Weights := (Columns × ℕ) →₀ ℝ

def atom (h : Columns) (i : ℕ) : Weights := Finsupp.single (h,i) 1

/-- Addition permits splitting weights between moves and collecting outputs
at the same label. The two amplitudes of a pair may have either sign. -/
inductive Layer (d : ℕ) : Weights → Weights → Prop
  | zero : Layer d 0 0
  | add {a b c e : Weights} : Layer d a b → Layer d c e → Layer d (a+c) (b+e)
  | vertical {h : Columns} {i : ℕ} {r : ℝ}
      (hv : Valid d h) (hi : Legal d h i) (hi' : Legal d (grow h i) i) (hr : 0 ≤ r) :
      Layer d (r • atom h i) (r • atom (grow h i) i)
  | horizontal {h : Columns} {i : ℕ} {r : ℝ}
      (hv : Valid d h) (hi : Legal d h i) (he : h i = h (i+1)) (hr : 0 ≤ r) :
      Layer d (r • atom h i) (r • atom (grow h i) (i+1))
  | pair {h : Columns} {i j : ℕ}
      (hv : Valid d h) (hij : i < j) (hi : Legal d h i) (hj : Legal d h j) (x y : ℝ) :
      Layer d (x^2 • atom h i + y^2 • atom h j)
        ((cosine (gap h i j)*x - (1/gap h i j)*y)^2 • atom (grow h j) i +
         ((1/gap h i j)*x + cosine (gap h i j)*y)^2 • atom (grow h i) j)

/-- Only the first q+1 weight vectors are used. Adjacent layers share the
same finitely supported vector, with no matching of their individual flags. -/
def Run (d q : ℕ) (f : ℕ → Weights) : Prop :=
  f 0 = atom (seed d) 0 ∧ ∀ t, t < q → Layer d (f t) (f (t+1))

def distribution (d : ℕ) (h : Columns) (w : ℕ) : Weights :=
  ∑ i ∈ range (w+1), prob d h w i • atom h i

variable {d q : ℕ} {f : ℕ → Weights}

def evaluate (R : Rules d) : Weights →ₗ[ℝ] Kernel d :=
  Finsupp.linearCombination ℝ fun p : Columns × ℕ => R.mark p.1 p.2

theorem evaluate_atom (R : Rules d) (h : Columns) (i : ℕ) :
    evaluate R (atom h i) = R.mark h i := by
  simp [evaluate, atom, Finsupp.linearCombination_single]

theorem Layer.step {a b : Weights} (h : Layer d a b) (R : Rules d) :
    Step (evaluate R a) (evaluate R b) := by
  induction h with
  | zero => rw [map_zero]; exact Step.zero
  | add _ _ h₁ h₂ => rw [map_add, map_add]; exact h₁.add h₂
  | vertical hv hi hi' hr =>
    simp only [map_smul, evaluate_atom]
    exact (R.vertical hv hi hi').smul hr
  | horizontal hv hi he hr =>
    simp only [map_smul, evaluate_atom]
    exact (R.horizontal hv hi he).smul hr
  | pair hv hij hi hj x y =>
    simp only [map_add, map_smul, evaluate_atom]
    exact R.pair hv hij hi hj x y

theorem Run.path (h : Run d q f) (R : Rules d) :
    Path q (start d) (evaluate R (f q)) := by
  refine ⟨fun t => evaluate R (f t), ?_, EqOn.refl _, fun t ht => (h.2 t ht).step R⟩
  change EqOn (evaluate R (f 0)) (start d)
  rw [h.1, evaluate_atom]
  exact R.initial

/-- The rectangular terminal has a fixed environment up to a unit phase. -/
theorem Run.reset (h : Run d q f) (hd : 2 ≤ d) {k : ℕ} (hk : 1 ≤ k)
    (endpt : f q = atom (rect d k) k) : Feasible .reset d q := by
  obtain ⟨R⟩ := Paths.local_rules d hd
  obtain ⟨z, hz, he⟩ := R.reset k hk
  apply (h.path R).reset (EqOn.refl _) z hz
  rw [endpt, evaluate_atom]
  exact he

/-- Stack the finite environments in orthogonal summands. The square roots
make the Gram coefficients equal to the given weights, including zero. -/
theorem mix {ι : Type} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hn : ∑ i, a i = 1) (K : ι → Kernel d)
    (hK : ∀ i, ∃ n : ℕ, ∃ e : Op d → Fin n → ℂ,
      (∀ U, Iso U → Normalized (e U)) ∧ EqOn (K i) (variableEnd e)) :
    ∃ m : ℕ, ∃ E : Op d → Fin m → ℂ, (∀ U, Iso U → Normalized (E U)) ∧
      EqOn (∑ i, a i • K i) (variableEnd E) := by
  choose n e he hE using hK
  let b := (Fintype.equivFin (Σ i, Fin (n i))).symm
  let E (U : Op d) (k : Fin (Fintype.card (Σ i, Fin (n i)))) : ℂ :=
    Real.sqrt (a (b k).1) • e (b k).1 U (b k).2
  have pair (U V : Op d) :
      (∑ k, star (E U k) * E V k) = ∑ i, a i • ∑ j, star (e i U j) * e i V j := by
    calc
      _ = ∑ p : Σ i, Fin (n i), a p.1 • (star (e p.1 U p.2) * e p.1 V p.2) := by
        apply Fintype.sum_equiv b
        intro k
        simp only [E, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [← sq, Real.sq_sqrt (ha _)]
      _ = _ := by rw [Fintype.sum_sigma]; simp only [Finset.smul_sum]
  refine ⟨_, E, ?_, ?_⟩
  · intro U hu
    rw [Normalized, pair]
    have hi (i : ι) : (∑ j, star (e i U j) * e i U j) = 1 := he i U hu
    simp_rw [hi]
    rw [← Finset.sum_smul, hn, one_smul]
  · intro U V hu hv
    simp only [Finset.sum_apply, Pi.smul_apply, fun i => hE i U V hu hv,
      variableEnd, Compiler.scalar, pair, Finset.sum_smul, smul_assoc]

/-- A finite convex combination of the parent laws gives a normalized
variable environment. The indexing may repeat parents or use different widths. -/
theorem Run.free (h : Run d q f) (hd : 2 ≤ d) {ι : Type} [Fintype ι]
    (a : ι → ℝ) (p : ι → Columns) (w : ι → ℕ)
    (ha : ∀ i, 0 ≤ a i) (hn : ∑ i, a i = 1)
    (hp : ∀ i, Valid d (p i)) (hw : ∀ i, p i (w i) = 0)
    (endpt : f q = ∑ i, a i • distribution d (p i) (w i)) :
    Feasible .free d q := by
  obtain ⟨R⟩ := Paths.local_rules d hd
  obtain ⟨m, E, he, hE⟩ := mix a ha hn
    (fun i => evaluate R (distribution d (p i) (w i))) (by
      intro i
      simp only [distribution, map_sum, map_smul, evaluate_atom]
      exact R.free (hp i) (hw i))
  apply (h.path R).free (EqOn.refl _) E he
  rw [endpt, map_sum]
  simp only [map_smul]
  exact hE

end Transpose.Schedule
