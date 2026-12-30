module

public import Transpose.Comparison.Weak.Basic
public import Transpose.Comparison.Robin.PayData

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Bridge
open Real MeasureTheory Filter Set Sig
open scoped Topology
variable {n i j : ℕ} {r s : Marks} {u v a b x y z δ : ℝ}

/-- Lower right derivative of the fitted pressure under a single mark shift.
The exceptional set may depend on both excursion choices. -/
def Dini (H : ℕ → Marks → ℝ → ℝ) (n : ℕ) (r : Marks) (j : ℕ)
    {I K : Type} [Fintype I] [Fintype K] (U : Pay.Family I) (V : Pay.Family K) : Prop :=
  ∀ u v, Pay.Choice U u → Pay.Choice V v → ∀ᵐ z : ℝ,
    ∀ c : ℝ, c < Pay.response U V (h n r) (r j) u v z →
      ∀ᶠ t in 𝓝[>] (0:ℝ), c ≤ (H n (Weak.shift r j t) z - H n r z) / t

def At (H : ℕ → Marks → ℝ → ℝ) (n : ℕ) (r : Marks) (i j : ℕ) : Prop :=
  ∃ I K : Type, ∃ _ : Fintype I, ∃ _ : Fintype K,
    ∃ (U : Pay.Family I) (V : Pay.Family K),
      Pay.Top U (h n r) ∧ Pay.Bot V (h n r) ∧
      (∀ᵐ z : ℝ, 2 * |Pay.slope U V z| ≤ Pay.weight U V (h n r) z) ∧
      (∀ᵐ z : ℝ, HasDerivAt (H n r) (Pay.weight U V (h n r) z * deriv (h n r) z) z) ∧
      Dini H n r i U V ∧ Dini H n r j U V

def Slices (H : ℕ → Marks → ℝ → ℝ) : Prop :=
  ∀ {n i j : ℕ}, i ≤ n → j ≤ n → i ≠ j → ∀ r : Marks,
    ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, At H n (Weak.shift (Weak.shift r i x) j y) i j

end Transpose.Robin.Bridge
