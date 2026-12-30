module

public import Transpose.Comparison.Weak.Space
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

def avg (δ : ℝ) (F : ℝ → ℝ) := (∫ z in (0:ℝ)..δ, F z)/δ

variable {F G : ℝ → ℝ}

theorem avg_const (hd : 0 < δ) (x : ℝ) : avg δ (fun _ => x) = x := by
  rw [avg,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  exact mul_div_cancel_left₀ _ hd.ne'

theorem avg_sub (δ : ℝ) (h : Continuous F) (k : Continuous G) :
    avg δ (fun x => F x - G x) = avg δ F - avg δ G := by
  rw [avg,avg,avg,intervalIntegral.integral_sub (h.intervalIntegrable _ _)
    (k.intervalIntegrable _ _),sub_div]

theorem avg_add (δ : ℝ) (h : Continuous F) (k : Continuous G) :
    avg δ (fun x => F x + G x) = avg δ F + avg δ G := by
  rw [avg,avg,avg,intervalIntegral.integral_add (h.intervalIntegrable _ _)
    (k.intervalIntegrable _ _),add_div]

theorem avg_mul (δ : ℝ) (u : ℝ) (F : ℝ → ℝ) :
    avg δ (fun x => u * F x) = u * avg δ F := by
  rw [avg,avg,intervalIntegral.integral_const_mul,mul_div_assoc]

theorem avg_le (hd : 0 < δ) (h : Continuous F) (k : Continuous G)
    (hl : ∀ z ∈ Set.Icc (0:ℝ) δ, F z ≤ G z) : avg δ F ≤ avg δ G :=
  div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_on hd.le (h.intervalIntegrable _ _)
      (k.intervalIntegrable _ _) hl) hd.le

theorem avg_lower (hd : 0 < δ) (h : Continuous F)
    (hl : ∀ z ∈ Set.Icc (0:ℝ) δ, u ≤ F z) : u ≤ avg δ F := by
  simpa only [avg_const hd] using avg_le hd (continuous_const (y := u)) h hl

theorem avg_upper (hd : 0 < δ) (h : Continuous F)
    (hl : ∀ z ∈ Set.Icc (0:ℝ) δ, F z ≤ u) : avg δ F ≤ u := by
  simpa only [avg_const hd] using avg_le hd h (continuous_const (y := u)) hl

theorem avg_abs (hd : 0 < δ) (h : Continuous F)
    (hl : ∀ z ∈ Set.Icc (0:ℝ) δ, |F z| ≤ u) : |avg δ F| ≤ u :=
  abs_le.mpr ⟨avg_lower hd h (fun z hz => (abs_le.mp (hl z hz)).1),
    avg_upper hd h (fun z hz => (abs_le.mp (hl z hz)).2)⟩

def one (δ : ℝ) (j : ℕ) (f : Marks → ℝ) (r : Marks) :=
  avg δ (fun z => f (shift r j z))

theorem Lip.one (h : Lip n a f) (hd : 0 < δ) (j : ℕ) : Lip n a (one δ j f) := by
  intro r s u t
  unfold Weak.one
  rw [← avg_sub δ (h.cont r j) (h.cont s j)]
  exact avg_abs hd ((h.cont r j).sub (h.cont s j)) (fun z _ => h (t.move j z))

theorem Nice.one (h : Nice n f) (hd : 0 < δ) (j : ℕ) : Nice n (one δ j f) where
  lip := h.lip.one hd j
  mono := by
    intro r s t
    refine avg_le hd (h.lip.cont r j) (h.lip.cont s j) (fun z _ => h.mono ?_)
    exact fun k hk => add_le_add_left (t k hk) _

theorem one_comm (h : Lip n a f) (hd : 0 < δ) (i j : ℕ) :
    one δ i (one δ j f) = one δ j (one δ i f) := by
  ext r
  let F := fun x y => f (shift (shift r i x) j y)
  let m := volume.restrict (Set.Ioc (0:ℝ) δ)
  have hint : Integrable (Function.uncurry F) (m.prod m) := by
    rw [show m.prod m = (volume.prod volume).restrict
      (Set.Ioc (0:ℝ) δ ×ˢ Set.Ioc (0:ℝ) δ) from Measure.prod_restrict _ _]
    refine IntegrableOn.mono_set (t := Set.Icc (0:ℝ) δ ×ˢ Set.Icc (0:ℝ) δ)
      (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        (h.cont₂ r i j).continuousOn) ?_
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hs := integral_integral_swap (f := F) hint
  unfold one avg
  simp_rw [intervalIntegral.integral_of_le hd.le, integral_div]
  simpa only [F,m,shift_comm r i j] using congrArg (fun t : ℝ => t/δ/δ) hs

end Transpose.Weak
