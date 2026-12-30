module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Memory may grow at every step. All known isometries are independent of U. -/
noncomputable section
open Matrix Filter
open scoped Kronecker
namespace Transpose

abbrev Op (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Register (d m : ℕ) := Fin m × Fin d
abbrev Frame (d m : ℕ) := Matrix (Register d m) (Fin d) ℂ

def Iso {ι κ : Type} [Fintype ι] [DecidableEq κ] (A : Matrix ι κ ℂ) : Prop :=
  Aᴴ * A = 1

theorem Iso.comp {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
    {A : Matrix α β ℂ} {B : Matrix β γ ℂ} (hA : Iso A) (hB : Iso B) :
    Iso (A * B) := by
  unfold Iso at *
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ, hA, Matrix.mul_one]
  exact hB

def forward {d : ℕ} (m : ℕ) (U : Op d) : Matrix (Register d m) (Register d m) ℂ :=
  (1 : Op m) ⊗ₖ U

theorem forward_iso {d : ℕ} (m : ℕ) {U : Op d} (h : Iso U) : Iso (forward m U) := by
  unfold Iso at h ⊢
  unfold forward
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]

/-- Every step adds one ordinary call followed by a known isometry. -/
inductive Realizes (d : ℕ) : (q m : ℕ) → (Op d → Frame d m) → Prop where
  | initial {m : ℕ} (A : Frame d m) (hA : Iso A) :
      Realizes d 0 m (fun _ => A)
  | next {q m n : ℕ} {W : Op d → Frame d m} (prev : Realizes d q m W)
      (A : Matrix (Register d n) (Register d m) ℂ) (hA : Iso A) :
      Realizes d (q + 1) n (fun U => A * (forward m U * W U))

theorem Realizes.iso {d q m : ℕ} {W : Op d → Frame d m} (hw : Realizes d q m W)
    {U : Op d} (h : Iso U) : Iso (W U) := by
  induction hw with
  | initial _ hA => exact hA
  | next _ _ hA ih => exact hA.comp ((forward_iso _ h).comp ih)

inductive EndRule where
  | reset
  | free
  deriving DecidableEq

def Normalized {m : ℕ} (e : Fin m → ℂ) : Prop :=
  ∑ a, star (e a) * e a = 1

def target {d m : ℕ} (U : Op d) (e : Fin m → ℂ) : Frame d m :=
  Matrix.of fun ai j => e ai.1 * U j ai.2

/-- Any phase on a fixed reset vector is allowed. In the free case, the
environment may depend on the unitary but never on the input. -/
def Exact {d m : ℕ} (rule : EndRule) (W : Op d → Frame d m) : Prop :=
  match rule with
  | .reset => ∃ e : Fin m → ℂ, Normalized e ∧ ∀ U : Op d, Iso U →
      ∃ z : ℂ, star z * z = 1 ∧ W U = target U (z • e)
  | .free => ∀ U : Op d, Iso U → ∃ e : Fin m → ℂ, Normalized e ∧ W U = target U e

def Feasible (rule : EndRule) (d q : ℕ) : Prop :=
  ∃ (m : ℕ) (W : Op d → Frame d m), Realizes d q m W ∧ Exact rule W

theorem Normalized.phase {m : ℕ} {e : Fin m → ℂ} (he : Normalized e)
    {z : ℂ} (hz : star z * z = 1) : Normalized (z • e) := by
  unfold Normalized at he ⊢
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.smul_apply, smul_eq_mul, star_mul]
  rw [mul_assoc, ← mul_assoc (star z), hz, one_mul]

theorem Exact.forget {d m : ℕ} {W : Op d → Frame d m} (h : Exact .reset W) :
    Exact .free W := by
  obtain ⟨e, he, hh⟩ := h
  intro U hU
  obtain ⟨z, hz, hW⟩ := hh U hU
  exact ⟨z • e, he.phase hz, hW⟩

theorem Feasible.forget {d q : ℕ} (h : Feasible .reset d q) : Feasible .free d q := by
  obtain ⟨m, W, hW, he⟩ := h
  exact ⟨m, W, hW, he.forget⟩

/-- Arbitrary reference coefficient array, with no product-state assumption. -/
theorem exact_on_reference {d m r : ℕ} {W : Op d → Frame d m} {U : Op d}
    {e : Fin m → ℂ} (h : W U = target U e) (ψ : Matrix (Fin d) (Fin r) ℂ)
    (a : Fin m) (i : Fin d) (b : Fin r) :
    (W U * ψ) (a,i) b = e a * (Uᵀ * ψ) i b := by
  rw [h, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  simp only [target, Matrix.of_apply, Matrix.transpose_apply, mul_assoc]

def scale (d : ℕ) : ℝ := (d : ℝ) * Real.log d

/-- Quantifying over feasible integers avoids assuming that feasibility is
upward closed or assigning cost zero to an empty set of protocols. -/
def Upper (rule : EndRule) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop,
    ∃ q : ℕ, Feasible rule d q ∧ (q : ℝ) ≤ (c + ε) * scale d

def Lower (rule : EndRule) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop,
    ∀ q : ℕ, Feasible rule d q → (c - ε) * scale d ≤ (q : ℝ)

def Sharp (rule : EndRule) (c : ℝ) : Prop := Upper rule c ∧ Lower rule c

theorem Upper.forget {c : ℝ} (h : Upper .reset c) : Upper .free c := by
  intro ε hε
  filter_upwards [h ε hε] with d hd
  obtain ⟨q, hq, hbound⟩ := hd
  exact ⟨q, hq.forget, hbound⟩

theorem Lower.restrict {c : ℝ} (h : Lower .free c) : Lower .reset c := by
  intro ε hε
  filter_upwards [h ε hε] with d hd q hq
  exact hd q hq.forget

theorem common_coefficient {c : ℝ} (hu : Upper .reset c) (hl : Lower .free c) :
    Sharp .reset c ∧ Sharp .free c :=
  ⟨⟨hu, hl.restrict⟩, ⟨hu.forget, hl⟩⟩

end Transpose
