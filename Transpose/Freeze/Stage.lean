module

public import Transpose.Freeze.Array

@[expose] public section

/-! Assembling a normalized inlet and outlet for a sweep with a bypass.
The excess control uses exact conservation and a telescoping oscillation
bound. No product or exponential of per-layer errors is needed. -/
noncomputable section
open Finset
namespace Transpose.Freeze

theorem cut_pad {n m : ℕ} {p : Profile} (hn : n ≤ m)
    (hz : ∀ i, n ≤ i → i < m → p i = 0) : cut p m = cut p n := by
  induction m, hn using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [cut_succ, hz m h (by omega), add_zero]
    exact ih fun i hi him => hz i hi (by omega)

theorem Law.pad {n m : ℕ} {p : Profile} (hp : Law n p) (hn : n ≤ m)
    (hz : ∀ i, n ≤ i → i < m → p i = 0) : Law m p := by
  refine ⟨?_, (cut_pad hn hz).trans hp.total⟩
  intro i hi
  rcases lt_or_ge i n with h|h
  · exact hp.nonneg i h
  · exact (hz i h hi).ge

theorem cut_sub (p q : Profile) (m : ℕ) :
    cut (fun i => p i - q i) m = cut p m - cut q m := by
  unfold cut
  rw [sum_sub_distrib]

theorem cut_add (p q : Profile) (m : ℕ) :
    cut (fun i => p i + q i) m = cut p m + cut q m := by
  unfold cut
  rw [sum_add_distrib]

theorem cut_congr {p q : Profile} {m : ℕ} (he : ∀ i < m, p i = q i) :
    cut p m = cut q m := sum_congr rfl fun i hi => he i (mem_range.mp hi)

/-- An entrance which contains a scaled copy of the ideal law has
excess on every cut bounded by the total residual. -/
theorem cut_defect {m : ℕ} {F U : Profile} {a B C : ℝ} (ha : 0 < a)
    (hf : Law m F) (hc : C ≤ a)
    (hm : ∀ i < m, C * F i ≤ a * U i) (hd : a * cut U m - C ≤ B)
    {t : ℕ} (ht : t ≤ m) :
    cut U t ≤ cut F t + B / a := by
  have h := cut_le (p := fun i => a * U i - C * F i)
    (fun i hi => sub_nonneg.mpr (hm i hi)) ht
  rw [cut_sub, cut_sub, cut_scale, cut_scale, cut_scale, cut_scale, hf.total, mul_one] at h
  apply (sub_le_iff_le_add'.mp _)
  apply (le_div_iff₀ ha).mpr
  have hn := cut_nonneg (p := F) (n := t) fun i hi => hf.nonneg i (hi.trans_le ht)
  linarith [mul_le_mul_of_nonneg_right hc hn]

namespace Sweep
variable {m : ℕ} (W : Sweep m)

def entry (A : Grid) (C β : ℝ) : Profile :=
  fun i => if i = m then β else W.hMass A C i 0

theorem entry_before (A : Grid) (C β : ℝ) {i : ℕ} (hi : i < m) :
    W.entry A C β i = W.hMass A C i 0 := by simp [entry, hi.ne]

theorem entry_cut (A : Grid) (C β : ℝ) {i : ℕ} (hi : i ≤ m) :
    cut (W.entry A C β) i = cut (fun t => W.hMass A C t 0) i :=
  cut_congr fun _ ht => W.entry_before A C β (ht.trans_le hi)

@[simp] theorem entry_last (A : Grid) (C β : ℝ) : W.entry A C β m = β := by simp [entry]

theorem entry_raw {A : Grid} {δ : ℝ} (ha : Reserve m δ A) (C β : ℝ)
    {i : ℕ} (hi : i < m) :
    A i 0 * W.entry A C β i = C * W.input i + (W.excess A C i 0).1 := by
  rw [W.entry_before A C β hi, hMass, input]
  exact mul_div_cancel₀ _ (ha.pos i hi.le 0 (Nat.zero_le _)).ne'

theorem entry_nonneg {A : Grid} {δ C : ℝ} (ha : Reserve m δ A) (hc : 0 ≤ C) (β : ℝ)
    {i : ℕ} (hi : i < m) : 0 ≤ W.entry A C β i := by
  rw [W.entry_before A C β hi, hMass]
  exact div_nonneg (add_nonneg (mul_nonneg hc (sq_nonneg _))
    (W.excess_nonneg ha hc i 0).1) (ha.pos i hi.le 0 (Nat.zero_le _)).le

theorem entry_core {A : Grid} {δ C : ℝ} (ha : Reserve m δ A) (hc : 0 ≤ C) (β : ℝ)
    {i : ℕ} (hi : i < m) : C * W.input i ≤ A 0 0 * W.entry A C β i := by
  calc
    _ ≤ C * W.input i + (W.excess A C i 0).1 :=
      le_add_of_nonneg_right (W.excess_nonneg ha hc i 0).1
    _ = A i 0 * W.entry A C β i := (W.entry_raw ha C β hi).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sub_nonneg.mp (ha.osc hi.le (Nat.zero_le _)).1) (W.entry_nonneg ha hc β hi)

end Sweep
def pad (p : Profile) (n : ℕ) : Profile := fun i => if i < n then p i else 0

theorem cut_clip {p : Profile} {n i : ℕ} (hi : i ≤ n) : cut (pad p n) i = cut p i :=
  cut_congr fun _ ht => ite_eq_left (ht.trans_le hi)

theorem cut_full {p : Profile} {n i : ℕ} (hi : n ≤ i) : cut (pad p n) i = cut p n := by
  refine (cut_pad (p := pad p n) hi ?_).trans (cut_clip le_rfl)
  intro j hj _
  exact ite_eq_right (not_lt.mpr hj)

theorem Law.clip {p : Profile} {n i : ℕ} (hp : Law n p) (hi : n ≤ i) :
    Law i (Freeze.pad p n) := by
  refine ⟨?_, (cut_full hi).trans hp.total⟩
  intro j _
  unfold Freeze.pad
  split
  · exact hp.nonneg j ‹j < n›
  · exact le_rfl

namespace Sweep
variable {m : ℕ} (W : Sweep m)

def inlet (n : ℕ) (A : Grid) (b : Profile) :=
  W.entry A (scaleExit W.output (A m) b n) (b 0)
def outlet (n : ℕ) (A : Grid) (b : Profile) :=
  pad (out W.output (A m) b n) n

structure Stage (n : ℕ) (A : Grid) (b : Profile) (δ ε : ℝ) : Prop where
  extent : n ≤ m
  sparse : ∀ t, n ≤ t → t < m → W.output t = 0
  reserve : Reserve m δ A
  exit : Exit ε n W.output (A m) b

namespace Stage
variable {W : Sweep m} {n : ℕ} {A : Grid} {b : Profile} {δ ε : ℝ}
    (S : W.Stage n A b δ ε)
include S

theorem input_law : Law m W.input :=
  ⟨fun _ _ => sq_nonneg _, W.ideal_budget.trans (S.exit.ideal.pad S.extent S.sparse).total⟩

theorem inlet_cut : cut (W.inlet n A b) m = 1 - b 0 := by
  unfold inlet
  rw [W.entry_cut _ _ _ le_rfl, W.physical_budget S.reserve]
  refine (cut_pad S.extent ?_).trans S.exit.delivered_sum
  intro i hi him
  simp [S.sparse i hi him]

theorem inlet_law : Law (m+1) (W.inlet n A b) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hi
    · unfold inlet
      rw [entry_last]
      exact (S.exit.share 0 S.exit.length).1
    · exact W.entry_nonneg S.reserve S.exit.scale_pos.le _ hi
  · rw [cut_succ, S.inlet_cut, inlet, entry_last, sub_add_cancel]

theorem outlet_law {l : ℕ} (hl : n ≤ l) : Law l (W.outlet n A b) :=
  S.exit.out_law.clip hl

theorem outlet_cut {i : ℕ} (hi : i ≤ n) :
    (1 - 4 * ε) * cut W.output i ≤ cut (W.outlet n A b) i := by
  unfold outlet
  rw [cut_clip hi]
  exact S.exit.out_cut hi

theorem outlet_full {i : ℕ} (hi : n ≤ i) : cut (W.outlet n A b) i = 1 :=
  (cut_full hi).trans S.exit.out_law.total

/-- Exact accounting of the total defect. Each output pays at most its
drop in the available share from the top left corner of the triangle. -/
theorem defect :
    0 ≤ A 0 0 * cut (W.inlet n A b) m - scaleExit W.output (A m) b n ∧
    A 0 0 * cut (W.inlet n A b) m - scaleExit W.output (A m) b n ≤ 2 * m * δ := by
  let C := scaleExit W.output (A m) b n
  let q := delivered W.output (A m) b n
  have eq (t : ℕ) (ht : t < n) :
      A 0 0 * q t - C * W.output t = (A 0 0 - A m t) * q t := by
    have h : A m t * q t = C * W.output t := by
      change A m t * (C * (W.output t / A m t)) = _
      have hp := S.exit.posA t ht
      field_simp
    linear_combination h
  have hr (t : ℕ) (ht : t < n) :
      0 ≤ A 0 0 * q t - C * W.output t ∧
      A 0 0 * q t - C * W.output t ≤ 2 * m * δ * q t := by
    rw [eq t ht]
    have ht' : t ≤ m := (ht.trans_le S.extent).le
    have hq := S.exit.delivered_nonneg t ht
    obtain ⟨hl, hu⟩ := S.reserve.osc (i := m) le_rfl ht'
    refine ⟨mul_nonneg hl hq, mul_le_mul_of_nonneg_right (hu.trans ?_) hq⟩
    have hm : (t : ℝ) ≤ m := by exact_mod_cast ht'
    exact mul_le_mul_of_nonneg_right (by linarith) S.reserve.nonneg
  have h0 := cut_nonneg (p := fun t => A 0 0 * q t - C * W.output t)
    (n := n) fun t ht => (hr t ht).1
  have h1 := cut_mono (p := fun t => A 0 0 * q t - C * W.output t)
    (q := fun t => 2 * m * δ * q t) (n := n) fun t ht => (hr t ht).2
  have hs : cut q n = 1 - b 0 := S.exit.delivered_sum
  rw [cut_sub, cut_scale, cut_scale, hs, S.exit.ideal.total, mul_one] at h0 h1
  rw [cut_scale, hs] at h1
  rw [S.inlet_cut]
  have hd := S.reserve.nonneg
  exact ⟨h0, h1.trans (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (S.exit.share 0 S.exit.length).1))⟩

theorem corner_pos : 0 < A 0 0 := S.reserve.pos 0 (Nat.zero_le _) 0 le_rfl

theorem scale_le : scaleExit W.output (A m) b n ≤ A 0 0 := by
  have hd := sub_nonneg.mp S.defect.1
  rw [S.inlet_cut] at hd
  exact hd.trans (mul_le_of_le_one_right S.corner_pos.le
    (sub_le_self _ (S.exit.share 0 S.exit.length).1))

theorem inlet_bound {t : ℕ} (ht : t ≤ m) :
    cut (W.inlet n A b) t ≤ cut W.input t + (2 * m * δ) / A 0 0 := by
  refine cut_defect S.corner_pos S.input_law S.scale_le ?_ S.defect.2 ht
  exact fun i hi => W.entry_core S.reserve S.exit.scale_pos.le _ hi

theorem excess_bound :
    cut (fun i => (W.excess A (scaleExit W.output (A m) b n) i 0).1) m ≤
      2 * m * δ := by
  let C := scaleExit W.output (A m) b n
  have r (i : ℕ) (hi : i < m) :
      (W.excess A C i 0).1 ≤ A 0 0 * W.inlet n A b i - C * W.input i := by
    unfold inlet
    apply le_sub_iff_add_le.mpr
    rw [add_comm, ← W.entry_raw S.reserve C (b 0) hi]
    exact mul_le_mul_of_nonneg_right (sub_nonneg.mp (S.reserve.osc hi.le (Nat.zero_le _)).1)
      (S.inlet_law.nonneg i (by omega))
  refine (cut_mono r).trans ?_
  rw [cut_sub, cut_scale, cut_scale, S.input_law.total, mul_one]
  exact S.defect.2

end Stage
end Sweep

end Transpose.Freeze
