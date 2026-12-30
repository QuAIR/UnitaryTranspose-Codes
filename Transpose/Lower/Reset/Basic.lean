module

public import Transpose.Lower.Reset.Gap
public import Transpose.Cells.Comparison

@[expose] public section

/-! Endpoint comparison for the reset rule.  The analytic input may
use any fixed power of log d for the regularization length.  A loss
arbitrarily close to four per column still gives the same leading term. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.LowReset
open Cells Real Filter

def Endpoints (A : ℕ) (C δ : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ q k : ℕ, Feasible .reset d q → (q:ℝ) ≤ scale d →
    1 ≤ k → d*k+1 = d+q →
    ∃ V : Potential, Dual d q V ∧
      V (seed d) 0 ≤ log ((log d)^A+1) - log d + C ∧
      log d - log ((log d)^A) - (4+δ)*((k:ℝ)+1) - C ≤ V (rect d k) k

def BandEndpoints (A : ℕ) (C δ : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ q k : ℕ, Feasible .reset d q → (q:ℝ) ≤ scale d →
    1 ≤ k → d*k+1 = d+q →
    ∃ V : Potential, Band d q k V ∧
      V (seed d) 0 ≤ pos d k ((log d)^A) (seed d) 0 + C ∧
      pos d k ((log d)^A) (rect d k) k - (4+δ)*((k:ℝ)+1) - C ≤ V (rect d k) k

theorem BandEndpoints.full {A : ℕ} {C δ : ℝ} (h : BandEndpoints A C δ) :
    Endpoints A C δ := by
  filter_upwards [h, eventually_ge_atTop (2:ℕ)] with d hb hd q k hf hq hk he
  have hl : 0 < (log d)^A :=
    pow_pos (log_pos (by exact_mod_cast (show 1 < d by omega))) _
  obtain ⟨V,hV,hi,ho⟩ := hb q k hf hq hk he
  obtain ⟨W,hW,hw⟩ := hV.extend
  refine ⟨W,hW,?_,?_⟩
  · rw [hw _ (by simp [seed,show k ≠ 0 by omega])]
    linarith only [hi,pos_seed hd hk hl]
  rw [hw _ (by simp [rect])]
  linarith only [ho,pos_rect hd k hl]

theorem finite {A d q k : ℕ} {C δ : ℝ} {V : Potential}
    (hd : 2 ≤ d) (hf : Feasible .reset d q) (he : d*k+1 = d+q)
    (dual : Dual d q V)
    (hi : V (seed d) 0 ≤ log ((log d)^A+1) - log d + C)
    (ho : log d - log ((log d)^A) - (4+δ)*((k:ℝ)+1) - C ≤ V (rect d k) k) :
    2 * log d ≤ log ((log d)^A+1) + log ((log d)^A) + (4+δ)*((k:ℝ)+1) + 2*C := by
  obtain ⟨m,_,hm,_,h⟩ := dual.reset hd hf
  have hmk : m = k := Nat.eq_of_mul_eq_mul_left (by omega : 0 < d)
    (Nat.add_right_cancel (hm.trans he.symm))
  subst m
  linarith only [hi,ho,h]

theorem overhead (A : ℕ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop,
    log ((log d)^A+1) + log ((log d)^A) + C ≤ ε*log d := by
  let u := ε/(4*((A:ℝ)+1))
  have hu : 0 < u := by unfold u; positivity
  have hu' : 2*(A:ℝ)*u ≤ ε/2 := by
    have h : u*(4*((A:ℝ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have ht : Tendsto (fun d : ℕ => log d) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (1:ℝ)),
      ht.eventually (eventually_ge_atTop ((log 2 + C - 2*A*log u)/(ε/2)))]
    with d hd hh
  have h₀ : 0 < log d := by linarith
  have h₁ : 1 ≤ (log d)^A := one_le_pow₀ hd
  have h₂ : log ((log d)^A+1) ≤ log 2 + log ((log d)^A) := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by linarith)
  have hl := log_le_sub_one_of_pos (mul_pos hu h₀)
  rw [log_mul hu.ne' h₀.ne'] at hl
  have ha := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) A)
  have hb := (div_le_iff₀ (by positivity : 0 < ε/2)).mp hh
  rw [log_pow] at h₂ ⊢
  linarith only [ha,hb,h₂,mul_le_mul_of_nonneg_right hu' h₀.le,
    Nat.cast_nonneg (α := ℝ) A]

theorem lower_delta (h : ∀ δ : ℝ, 0 < δ → ∃ (A : ℕ) (C : ℝ), Endpoints A C δ) :
    Lower .reset (1/2) := by
  intro ε hε
  obtain ⟨A,C,h⟩ := h ε hε
  filter_upwards [h, eventually_ge_atTop (2:ℕ), overhead A (8+2*ε+2*C) hε]
    with d hb hd hl q hf
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hlog := log_pos (show 1 < (d:ℝ) by exact_mod_cast (show 1 < d by omega))
  by_cases hq : (q:ℝ) ≤ scale d
  · obtain ⟨n,hn⟩ := reset_count hd hf
    have he : d*(n+1)+1 = d+q := by rw [hn]; ring
    have hk := k_le hd hq he
    obtain ⟨V,hV,hi,ho⟩ := hb q (n+1) hf hq (by omega) he
    have hh := finite hd hf he hV hi ho
    have hr : (1/2-ε)*log d ≤ ((n+1:ℕ):ℝ)-1 := by
      linarith only [hl,hh,mul_le_mul_of_nonneg_left hk hε.le,mul_pos hε hlog]
    have he' : (d:ℝ)*((n+1:ℕ):ℝ)+1 = d+q := by exact_mod_cast he
    unfold scale
    linarith only [mul_le_mul_of_nonneg_left hr hd'.le,he']
  unfold scale at hq ⊢
  linarith only [hq,mul_pos hd' hlog,mul_pos hε (mul_pos hd' hlog)]

theorem lower (A : ℕ) (C : ℝ) (h : Endpoints A C 0) : Lower .reset (1/2) := by
  apply lower_delta
  intro δ hδ
  refine ⟨A,C,?_⟩
  filter_upwards [h] with d hb q k hf hq hk he
  obtain ⟨V,hV,hi,ho⟩ := hb q k hf hq hk he
  refine ⟨V,hV,hi,?_⟩
  linarith only [ho,mul_pos hδ (show (0:ℝ) < (k:ℝ)+1 by positivity)]

theorem lower_of_band (A : ℕ) (C : ℝ) (h : BandEndpoints A C 0) :
    Lower .reset (1/2) := lower A C h.full

theorem lower_of_band_delta
    (h : ∀ δ : ℝ, 0 < δ → ∃ (A : ℕ) (C : ℝ), BandEndpoints A C δ) :
    Lower .reset (1/2) := by
  apply lower_delta
  intro δ hδ
  obtain ⟨A,C,hA⟩ := h δ hδ
  exact ⟨A,C,hA.full⟩

end Transpose.LowReset
