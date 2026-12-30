module

public import Transpose.Freeze.Basic

@[expose] public section

/-! Mass transport between arrays and the terminal recurrence of one array.
Indices are heights, and cut n includes exactly the indices below n. -/
noncomputable section
open Finset
namespace Transpose.Freeze

abbrev Profile := ℕ → ℝ

def cut (p : Profile) (n : ℕ) : ℝ := ∑ i ∈ range n, p i

@[simp] theorem cut_zero (p : Profile) : cut p 0 = 0 := by simp [cut]
@[simp] theorem cut_succ (p : Profile) (n : ℕ) :
    cut p (n + 1) = cut p n + p n := sum_range_succ p n

theorem cut_mono {p q : Profile} {n : ℕ} (h : ∀ i < n, p i ≤ q i) :
    cut p n ≤ cut q n :=
  sum_le_sum fun i hi => h i (mem_range.mp hi)

theorem cut_nonneg {p : Profile} {n : ℕ} (h : ∀ i < n, 0 ≤ p i) :
    0 ≤ cut p n :=
  sum_nonneg fun i hi => h i (mem_range.mp hi)

theorem cut_le {p : Profile} {n t : ℕ} (h : ∀ i < n, 0 ≤ p i) (ht : t ≤ n) :
    cut p t ≤ cut p n := by
  unfold cut
  exact sum_le_sum_of_subset_of_nonneg (range_mono ht) fun i hi _ => h i (mem_range.mp hi)

theorem cut_scale (a : ℝ) (p : Profile) (n : ℕ) :
    cut (fun i => a * p i) n = a * cut p n := by
  unfold cut
  rw [mul_sum]

structure Law (n : ℕ) (p : Profile) : Prop where
  nonneg : ∀ i < n, 0 ≤ p i
  total : cut p n = 1

theorem Law.upper {p : Profile} {n t : ℕ} (hp : Law n p) (ht : t ≤ n) :
    cut p t ≤ 1 := (cut_le hp.nonneg ht).trans hp.total.le

/-- Mass at input height i and incoming surplus at that height fund the
demand and the next upward carry. No carry survives the last height. -/
def Supply (n : ℕ) (p q : Profile) : Prop :=
  ∃ carry : Profile, carry 0 = 0 ∧ carry n = 0 ∧ (∀ i ≤ n, 0 ≤ carry i) ∧
    ∀ i < n, p i + carry i = q i + carry (i + 1)

theorem supply_iff (n : ℕ) (p q : Profile) :
    Supply n p q ↔ cut p n = cut q n ∧ ∀ i ≤ n, cut q i ≤ cut p i := by
  constructor
  · rintro ⟨carry, hz, hn, hc, hs⟩
    have e (i : ℕ) (hi : i ≤ n) : cut p i = cut q i + carry i := by
      induction i with
      | zero => simp [hz]
      | succ i ih =>
        rw [cut_succ, cut_succ, ih (by omega)]
        linarith [hs i hi]
    refine ⟨by simpa [hn] using e n le_rfl, ?_⟩
    intro i hi
    rw [e i hi]
    exact le_add_of_nonneg_right (hc i hi)
  · rintro ⟨he, hd⟩
    refine ⟨fun i => cut p i - cut q i, by simp, sub_eq_zero.mpr he,
      fun i hi => sub_nonneg.mpr (hd i hi), ?_⟩
    intro i _
    simp only [cut_succ]
    ring

theorem supply_support {n j : ℕ} {p q : Profile} (hp : Law n p) (hq : Law n q)
    (hj : j ≤ n) (h1 : cut p (j+1) = 1) (h0 : cut q j = 0) : Supply n p q := by
  apply (supply_iff n p q).mpr
  refine ⟨hp.total.trans hq.total.symm, ?_⟩
  intro i hi
  rcases le_or_gt i j with hij|hji
  · have a : cut q i ≤ cut q j := cut_le (fun k hk => hq.nonneg k (by omega)) hij
    rw [h0] at a
    exact a.trans (cut_nonneg fun k hk => hp.nonneg k (by omega))
  · have a : cut p (j+1) ≤ cut p i :=
      cut_le (fun k hk => hp.nonneg k (by omega)) (Nat.succ_le_of_lt hji)
    rw [h1] at a
    exact (hq.upper hi).trans a

def den (G A : Profile) (n : ℕ) : ℝ := cut (fun t => G t / A t) n
def scaleExit (G A b : Profile) (n : ℕ) : ℝ := (1 - b 0) / den G A n
def delivered (G A b : Profile) (n : ℕ) : Profile :=
  fun t => scaleExit G A b n * (G t / A t)

/-- The final index n = u+1 is harmless even if b n is arbitrary. -/
def tail (q b : Profile) (n t : ℕ) : ℝ := (cut q n - cut q t) / (1 - b t)

def release (q b : Profile) (n t : ℕ) : ℝ := tail q b n t - tail q b n (t + 1)

@[simp] theorem tail_last (q b : Profile) (n : ℕ) : tail q b n n = 0 := by simp [tail]

theorem tail_first {q b : Profile} {n : ℕ} (hq : cut q n = 1 - b 0) (hb : b 0 < 1) :
    tail q b n 0 = 1 := by
  unfold tail
  rw [hq, cut_zero, sub_zero, div_self (sub_pos.mpr hb).ne']

theorem tail_budget {q b : Profile} {n : ℕ} (hb : ∀ i < n, b i < 1)
    {t : ℕ} (ht : t ≤ n) :
    (1 - b t) * tail q b n t = cut q n - cut q t := by
  rcases ht.eq_or_lt with rfl|hlt
  · simp
  · exact mul_div_cancel₀ _ (sub_pos.mpr (hb t hlt)).ne'

theorem release_budget {q b : Profile} {n : ℕ} (hb : ∀ i < n, b i < 1)
    {t : ℕ} (ht : t < n) :
    q t + b t * tail q b n t = release q b n t + b (t+1) * tail q b n (t+1) := by
  have h := tail_budget (q := q) hb (Nat.succ_le_of_lt ht)
  rw [cut_succ] at h
  unfold release
  linear_combination h - tail_budget (q := q) hb ht.le

theorem release_equation {q b : Profile} {n : ℕ} (hb : ∀ i < n, b i < 1)
    {t : ℕ} (ht : t < n) :
    (1 - b t) * release q b n t =
      q t - (b (t+1) - b t) * tail q b n (t+1) := by
  have h := release_budget (q := q) hb ht
  unfold release at *
  linear_combination -h

theorem release_sum (q b : Profile) (n i : ℕ) :
    cut (release q b n) i = tail q b n 0 - tail q b n i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [cut_succ, ih, release]
    ring

/-- The new frozen column consumes exactly its marked share. The later
column pays both its own rotation and the old spectators' tax. -/
theorem carry_split {q b : Profile} {n t : ℕ} (hb : ∀ i < n, b i < 1)
    (ht : t < n) (A p : Profile) (hp : p t = A t * b t)
    (hp' : p (t+1) = A (t+1) * b (t+1)) (ha' : 0 < A (t+1)) :
    A t * (b t * tail q b n t) =
      p t * release q b n t + p t * tail q b n (t+1) ∧
    A t * q t = (A t - p t) * release q b n t +
      ((p (t+1) - p t) + tax (A t) (A (t+1)) * p (t+1)) * tail q b n (t+1) := by
  constructor
  · rw [hp, release]
    ring
  · have h : (p (t+1) - p t) + tax (A t) (A (t+1)) * p (t+1) =
        A t * (b (t+1) - b t) := by
      rw [hp, hp', tax]
      field_simp
      ring
    rw [h, hp]
    linear_combination -(A t) * release_equation (q := q) hb ht

/-- A finite uniform smallness condition. No bound on b n is needed. -/
structure Exit (ε : ℝ) (n : ℕ) (G A b : Profile) : Prop where
  length : 0 < n
  small : 0 ≤ ε ∧ ε ≤ 1/100
  ideal : Law n G
  active : ∀ t < n, 1 - ε ≤ A t ∧ A t ≤ 1
  share : ∀ t < n, 0 ≤ b t ∧ b t ≤ ε
  step : ∀ t, t + 1 < n → 0 ≤ b (t+1) - b t ∧ b (t+1) - b t ≤ ε * G t

def out (G A b : Profile) (n : ℕ) : Profile := release (delivered G A b n) b n

namespace Exit
variable {ε : ℝ} {n : ℕ} {G A b : Profile} (h : Exit ε n G A b)
include h

theorem posA (t : ℕ) (ht : t < n) : 0 < A t := by
  linarith [h.small.2, (h.active t ht).1]

theorem ltB (t : ℕ) (ht : t < n) : b t < 1 := by
  linarith [h.small.2, (h.share t ht).2]

theorem den_bound : 1 ≤ den G A n ∧ den G A n * (1 - ε) ≤ 1 := by
  unfold den
  constructor
  · calc
      _ = cut G n := h.ideal.total.symm
      _ ≤ _ := by
        apply cut_mono
        intro i hi
        apply (le_div_iff₀ (h.posA i hi)).mpr
        exact mul_le_of_le_one_right (h.ideal.nonneg i hi) (h.active i hi).2
  · rw [mul_comm, ← cut_scale]
    refine le_trans (b := cut G n) ?_ h.ideal.total.le
    apply cut_mono
    intro i hi
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (h.posA i hi)).mpr
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h.active i hi).1 (h.ideal.nonneg i hi)

theorem den_pos : 0 < den G A n := zero_lt_one.trans_le h.den_bound.1

theorem scale_bound : 1 - 2 * ε ≤ scaleExit G A b n ∧ scaleExit G A b n ≤ 1 := by
  unfold scaleExit
  constructor
  · apply (le_div_iff₀ h.den_pos).mpr
    calc
      _ ≤ (1 - ε) * (1 - ε) * den G A n :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε]) h.den_pos.le
      _ = (1 - ε) * (den G A n * (1 - ε)) := by ring
      _ ≤ 1 - ε := mul_le_of_le_one_right (by linarith [h.small.2]) h.den_bound.2
      _ ≤ _ := sub_le_sub_left (h.share 0 h.length).2 _
  · apply (div_le_iff₀ h.den_pos).mpr
    linarith [h.den_bound.1, (h.share 0 h.length).1]

theorem scale_pos : 0 < scaleExit G A b n := by linarith [h.scale_bound.1, h.small.2]

theorem delivered_sum : cut (delivered G A b n) n = 1 - b 0 := by
  unfold delivered
  rw [cut_scale, scaleExit]
  exact div_mul_cancel₀ _ h.den_pos.ne'

theorem delivered_bound (i : ℕ) (hi : i < n) :
    (1 - 2 * ε) * G i ≤ delivered G A b n i ∧
    delivered G A b n i * (1 - ε) ≤ G i := by
  unfold delivered
  have ha := h.posA i hi
  have hg := h.ideal.nonneg i hi
  have he : 0 ≤ 1 - ε := by linarith [h.small.2]
  constructor
  · refine mul_le_mul h.scale_bound.1 ?_ hg h.scale_pos.le
    apply (le_div_iff₀ ha).mpr
    exact mul_le_of_le_one_right hg (h.active i hi).2
  · rw [mul_assoc]
    calc
      _ ≤ G i / A i * (1 - ε) :=
        mul_le_of_le_one_left (by positivity) h.scale_bound.2
      _ ≤ G i / A i * A i :=
        mul_le_mul_of_nonneg_left (h.active i hi).1 (by positivity)
      _ = G i := div_mul_cancel₀ _ ha.ne'

theorem delivered_nonneg (i : ℕ) (hi : i < n) : 0 ≤ delivered G A b n i :=
  mul_nonneg h.scale_pos.le (div_nonneg (h.ideal.nonneg i hi) (h.posA i hi).le)

theorem tail_bound {i : ℕ} (hi : i ≤ n) :
    0 ≤ tail (delivered G A b n) b n i ∧ tail (delivered G A b n) b n i ≤ 2 := by
  rcases hi.eq_or_lt with rfl|hlt
  · simp
  have hb := sub_pos.mpr (h.ltB i hlt)
  unfold tail
  constructor
  · exact div_nonneg (sub_nonneg.mpr (cut_le h.delivered_nonneg hlt.le)) hb.le
  · rw [div_le_iff₀ hb, h.delivered_sum]
    have hn : 0 ≤ cut (delivered G A b n) i :=
      cut_nonneg fun t ht => h.delivered_nonneg t (ht.trans hlt)
    linarith [h.small.2, (h.share 0 h.length).1, (h.share i hlt).2]

theorem step_bound {i : ℕ} (hi : i < n) :
    0 ≤ (b (i+1) - b i) * tail (delivered G A b n) b n (i+1) ∧
    (b (i+1) - b i) * tail (delivered G A b n) b n (i+1) ≤ ε * G i * 2 := by
  have he := h.small.1
  have hg := h.ideal.nonneg i hi
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with eq|lt
  · change i + 1 = n at eq
    rw [eq, tail_last, mul_zero]
    exact ⟨le_rfl, by positivity⟩
  · obtain ⟨hd, hu⟩ := h.step i lt
    obtain ⟨ht, hv⟩ := h.tail_bound lt.le
    exact ⟨mul_nonneg hd ht, mul_le_mul hu hv ht (by positivity)⟩

theorem out_bound (i : ℕ) (hi : i < n) :
    (1 - 4 * ε) * G i ≤ out G A b n i ∧ out G A b n i ≤ (1 + 3 * ε) * G i := by
  have ht := h.step_bound hi
  have hg := h.ideal.nonneg i hi
  have he := h.small.1
  have hf : 0 < 1 - ε := by linarith [h.small.2]
  have hbi := h.share i hi
  have hd := h.delivered_bound i hi
  have hr := release_equation (q := delivered G A b n) h.ltB hi
  have hl : (1 - 4 * ε) * G i ≤ (1 - b i) * out G A b n i := by
    unfold out
    rw [hr]
    linarith [hd.1, ht.2]
  have hn : 0 ≤ out G A b n i := by
    have hx : 0 ≤ (1 - b i) * out G A b n i :=
      (mul_nonneg (by linarith [h.small.2]) hg).trans hl
    exact nonneg_of_mul_nonneg_right hx (sub_pos.mpr (h.ltB i hi))
  constructor
  · exact hl.trans (mul_le_of_le_one_left hn (sub_le_self _ hbi.1))
  · have hu : (1 - ε) * out G A b n i ≤ delivered G A b n i := by
      refine (mul_le_mul_of_nonneg_right (sub_le_sub_left hbi.2 1) hn).trans ?_
      unfold out
      rw [hr]
      exact sub_le_self _ ht.1
    have hb : 1 ≤ (1 - ε) ^ 2 * (1 + 3 * ε) := by
      have hm := mul_le_mul_of_nonneg_left h.small.2 he
      nlinarith [mul_nonneg (sq_nonneg ε) he]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hf)
    calc
      _ = ((1 - ε) * out G A b n i) * (1 - ε) := by ring
      _ ≤ delivered G A b n i * (1 - ε) := mul_le_mul_of_nonneg_right hu hf.le
      _ ≤ G i := hd.2
      _ ≤ (1 - ε) ^ 2 * (1 + 3 * ε) * G i := le_mul_of_one_le_left hg hb
      _ = _ := mul_assoc _ _ _

theorem out_nonneg (i : ℕ) (hi : i < n) : 0 ≤ out G A b n i :=
  (mul_nonneg (by linarith [h.small.2]) (h.ideal.nonneg i hi)).trans (h.out_bound i hi).1

theorem out_law : Law n (out G A b n) := by
  refine ⟨h.out_nonneg, ?_⟩
  unfold out
  rw [release_sum, tail_last, tail_first h.delivered_sum (h.ltB 0 h.length), sub_zero]

theorem out_cut {i : ℕ} (hi : i ≤ n) : (1 - 4 * ε) * cut G i ≤ cut (out G A b n) i := by
  rw [← cut_scale]
  exact cut_mono fun t ht => (h.out_bound t (ht.trans_le hi)).1

end Exit

end Transpose.Freeze
