module

public import Mathlib.Topology.Algebra.Star.Unitary
public import Transpose.Paths.Theory
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! Normalized right-invariant integration. The inverse argument converts
left invariance to right invariance; no uniqueness theorem is required. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval
open Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ComplexOrder

abbrev G (d : ℕ) := unitary (Op d)
local instance (d : ℕ) : MeasurableSpace (G d) := borel _
local instance (d : ℕ) : BorelSpace (G d) := ⟨rfl⟩

def full (d : ℕ) : PositiveCompacts (G d) := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

local instance prob (d : ℕ) : IsProbabilityMeasure (haarMeasure (full d)) :=
  ⟨haarMeasure_self⟩

variable {d : ℕ}

def avg (f : Op d → ℂ) : ℂ :=
  ∫ U : G d, f (U⁻¹ : G d).val ∂haarMeasure (full d)

theorem asIso (U : G d) : Iso U.val := U.property.1

def element (V : Op d) (hv : Iso V) : G d := ⟨V,hv,iso_reverse hv⟩

theorem avg_right (f : Op d → ℂ) {V : Op d} (hv : Iso V) :
    avg (fun U => f (U*V)) = avg f := by
  unfold avg
  rw [← integral_mul_left_eq_self (fun U : G d => f (U⁻¹ : G d).val) (element V hv)⁻¹]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  change f ((U⁻¹ * element V hv : G d).val) =
    f ((((element V hv)⁻¹ * U)⁻¹ : G d).val)
  have he : ((element V hv)⁻¹ * U)⁻¹ = U⁻¹ * element V hv := by
    rw [_root_.mul_inv_rev,_root_.inv_inv]
  exact congrArg (fun W : G d => f W.val) he.symm

theorem avg_congr {f g : Op d → ℂ} (h : ∀ U, Iso U → f U = g U) : avg f = avg g :=
  integral_congr_ae (Filter.Eventually.of_forall fun U => h _ (asIso U⁻¹))

@[simp] theorem avg_const (c : ℂ) : avg (fun _ : Op d => c) = c := by
  simp [avg]

theorem avg_mul (c : ℂ) (f : Op d → ℂ) :
    avg (fun U => f U * c) = avg f * c :=
  integral_mul_const _ _

theorem avg_left (c : ℂ) (f : Op d → ℂ) :
    avg (fun U => c * f U) = c * avg f :=
  integral_const_mul _ _

theorem avg_int {f : Op d → ℂ} (hf : Continuous f) :
    Integrable (fun U : G d => f (U⁻¹ : G d).val) (haarMeasure (full d)) :=
  (hf.comp continuous_inv.subtypeVal).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem avg_sum {ι : Type} (F : Finset ι) (f : ι → Op d → ℂ)
    (h : ∀ i ∈ F, Continuous (f i)) :
    avg (fun U => ∑ i ∈ F, f i U) = ∑ i ∈ F, avg (f i) :=
  integral_finsetSum F fun i hi => avg_int (h i hi)

theorem avg_nonneg {f : Op d → ℂ} (h : ∀ U, Iso U → 0 ≤ f U) : 0 ≤ avg f :=
  integral_nonneg (fun U => h _ (asIso U⁻¹))

theorem avg_add {f g : Op d → ℂ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun U => f U + g U) = avg f + avg g :=
  integral_add (avg_int hf) (avg_int hg)

theorem avg_star (f : Op d → ℂ) : avg (fun U => star (f U)) = star (avg f) :=
  integral_conj (𝕜 := ℂ) (f := fun U : G d => f (U⁻¹ : G d).val)

end Transpose.Paths.Eval
