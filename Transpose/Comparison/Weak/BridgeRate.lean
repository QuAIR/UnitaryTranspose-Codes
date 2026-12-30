module

public import Transpose.Comparison.Weak.BridgeFatou

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Bridge
open Real MeasureTheory Filter Set Sig
open scoped Topology
variable {n i j : ℕ} {r s : Marks} {u v a b x y z δ : ℝ}

open Weak
variable {f g : Marks → ℝ}

def diff (f : Marks → ℝ) (j : ℕ) (m : ℕ) (r : Marks) :=
  (f (shift r j (inc m)) - f r) / inc m

def speed (f : Marks → ℝ) (j : ℕ) (r : Marks) :=
  liminf (fun m => diff f j m r) atTop

def plane (f : Marks → ℝ) (r : Marks) (i j : ℕ) (z : ℝ × ℝ) :=
  speed f j (shift (shift r i z.1) j z.2)

theorem diff_bounds (hf : Nice n f) (r : Marks) (j m : ℕ) :
    0 ≤ diff f j m r ∧ diff f j m r ≤ 1 := by
  obtain ⟨h1,h2⟩ := hf.step r j (inc_pos m).le
  exact ⟨div_nonneg h1 (inc_pos m).le, (div_le_one (inc_pos m)).mpr h2⟩

theorem speed_bounds (hf : Nice n f) (r : Marks) (j : ℕ) :
    0 ≤ speed f j r ∧ speed f j r ≤ 1 :=
  lower_bound (fun m => (diff_bounds hf r j m).1) (fun m => (diff_bounds hf r j m).2)

theorem speed_meas (hf : Nice n f) (r : Marks) (j : ℕ) :
    Measurable (fun y => speed f j (shift r j y)) := by
  apply Measurable.liminf (f := fun m y => diff f j m (shift r j y))
  intro m
  exact ((((hf.lip.move j (inc m)).cont r j).sub (hf.lip.cont r j)).div_const _).measurable

theorem plane_nonneg (hf : Nice n f) (r : Marks) (i j : ℕ) (z : ℝ × ℝ) :
    0 ≤ plane f r i j z := (speed_bounds hf _ j).1

theorem plane_meas (hf : Nice n f) (r : Marks) (i j : ℕ) :
    Measurable (plane f r i j) := by
  apply Measurable.liminf
    (f := fun m (z : ℝ × ℝ) => diff f j m (shift (shift r i z.1) j z.2))
  intro m
  exact ((((hf.lip.move j (inc m)).cont₂ r i j).sub (hf.lip.cont₂ r i j)).div_const _).measurable

theorem plane_int (hf : Nice n f) (r : Marks) (i j : ℕ) (δ : ℝ) :
    Integrable (plane f r i j) (area δ) := by
  apply Integrable.of_bound (plane_meas hf r i j).aestronglyMeasurable 1
  apply Eventually.of_forall
  intro z
  rw [norm_eq_abs,abs_of_nonneg (plane_nonneg hf r i j z)]
  exact (speed_bounds hf _ j).2

theorem speed_line (hf : Nice n f) (r : Marks) (j : ℕ) (hd : 0 < δ) :
    (∫ y, speed f j (shift r j y) ∂side δ) ≤ f (shift r j δ) - f r := by
  have hi : Integrable (fun y => speed f j (shift r j y)) (side δ) := by
    apply Integrable.of_bound (speed_meas hf r j).aestronglyMeasurable 1
    apply Eventually.of_forall
    intro y
    rw [norm_eq_abs,abs_of_nonneg (speed_bounds hf _ j).1]
    exact (speed_bounds hf _ j).2
  have hd' (m : ℕ) : Integrable (fun y => diff f j m (shift r j y)) (side δ) := by
    have hc := (((hf.lip.move j (inc m)).cont r j).sub (hf.lip.cont r j)).div_const (inc m)
    exact (hc.intervalIntegrable (μ := volume) 0 δ).1
  have hl : ∀ᵐ y ∂side δ, LowerSeq (speed f j (shift r j y))
      (fun m => diff f j m (shift r j y)) := by
    apply Eventually.of_forall
    intro y c hc
    exact (eventually_lt_of_lt_liminf hc
      (seq_nonneg (fun m => (diff_bounds hf (shift r j y) j m).1))).mono fun _ h => h.le
  apply (fatou hi hd' (fun m y => (diff_bounds hf _ j m).1) hl).le
  have he := quotient_int (hf.lip.cont r j) δ
  simpa only [intervalIntegral.integral_of_le hd.le,shift_zero,quotient,side,diff,
    shift_shift,div_eq_inv_mul] using he

theorem plane_edge (hf : Nice n f) (r : Marks) (i j : ℕ) (hd : 0 < δ) :
    (∫ z, plane f r i j z ∂area δ) ≤ edge f r i j δ := by
  have hc : Continuous (fun z => f (shift (shift r i z) j δ) - f (shift r i z)) :=
    ((hf.lip.move j δ).cont r i).sub (hf.lip.cont r i)
  rw [integral_prod _ (plane_int hf r i j δ),edge,intervalIntegral.integral_of_le hd.le]
  exact integral_mono (plane_int hf r i j δ).integral_prod_left
    (hc.intervalIntegrable (μ := volume) 0 δ).1 (fun x => speed_line hf (shift r i x) j hd)

end Transpose.Robin.Bridge
