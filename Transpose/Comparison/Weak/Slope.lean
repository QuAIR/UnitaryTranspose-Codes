module

public import Transpose.Comparison.Weak.Cube

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

def ids (n : ℕ) := List.range (n+1)
def mean (n : ℕ) (δ : ℝ) (f : Marks → ℝ) := cube δ (ids n) f
def jump (δ : ℝ) (j : ℕ) (f : Marks → ℝ) (r : Marks) :=
  (f (shift r j δ) - f r) / δ
def slope (n : ℕ) (δ : ℝ) (f : Marks → ℝ) (j : ℕ) :=
  jump δ j (cube δ ((ids n).erase j) f)

theorem ids_mem : i ∈ ids n ↔ i ≤ n := by simp [ids]
theorem ids_nd (n : ℕ) : (ids n).Nodup := List.nodup_range

theorem mean_one (h : Lip n a f) (hd : 0 < δ) (hj : j ≤ n) :
    mean n δ f = one δ j (cube δ ((ids n).erase j) f) :=
  cube_perm h hd (List.perm_cons_erase (ids_mem.mpr hj))

theorem Nice.mean (h : Nice n f) (hd : 0 < δ) : Nice n (mean n δ f) := h.cube hd _

theorem Nice.jump (h : Nice n f) (hd : 0 < δ) (j : ℕ) :
    Lip n (2/δ) (jump δ j f) := by
  intro r s u t
  rw [Weak.jump,Weak.jump,← sub_div,abs_div,abs_of_pos hd,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by
    simpa only [show (1:ℝ)+1=2 by norm_num] using ((h.lip.move j δ).sub h.lip) t) hd.le

theorem Nice.slope (h : Nice n f) (hd : 0 < δ) (j : ℕ) :
    Lip n (2/δ) (slope n δ f j) := (h.cube hd _).jump hd j

theorem Nice.slope_unit (h : Nice n f) (hd : 0 < δ) (j : ℕ) (r : Marks) :
    0 ≤ Weak.slope n δ f j r ∧ Weak.slope n δ f j r ≤ 1 := by
  have hh := (h.cube hd ((ids n).erase j)).step r j hd.le
  exact ⟨div_nonneg hh.1 hd.le, (div_le_one hd).mpr hh.2⟩

theorem jump_cube (h : Lip n a f) (hd : 0 < δ) (l : List ℕ) (j : ℕ) :
    jump δ j (cube δ l f) = cube δ l (jump δ j f) := by
  ext r
  unfold jump
  simp only [div_eq_inv_mul,cube_mul,cube_sub (h.move j δ) h hd,cube_move δ l f r j δ]

theorem slope_pair (h : Nice n f) (hd : 0 < δ) (hi : i ≤ n) (hij : i ≠ j) :
    slope n δ f j = cube δ (((ids n).erase j).erase i) (one δ i (jump δ j f)) := by
  have he := (ids_nd n).mem_erase_iff.mpr ⟨hij,ids_mem.mpr hi⟩
  rw [slope,jump_cube h.lip hd]
  rw [cube_perm (h.jump hd j) hd (List.perm_cons_erase he)]
  generalize ((ids n).erase j).erase i = l
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [cube] at ih ⊢
    rw [one_comm ((h.jump hd j).cube hd l) hd i k,ih]

private theorem int_bound {F : ℝ → ℝ} (h : Continuous F) (hu : 0 ≤ u)
    (ht : ∀ z ∈ Set.Icc (-u) 0, |F z-v| ≤ 2*u) :
    |(∫ z in (-u)..(0:ℝ), F z)-v*u| ≤ 2*u^2 := by
  have hl := intervalIntegral.integral_mono_on (neg_nonpos.mpr hu)
    (intervalIntegrable_const (μ := volume) (c := v-2*u)) (h.intervalIntegrable _ _)
    (fun z hz => by linarith [(abs_le.mp (ht z hz)).1])
  have hh := intervalIntegral.integral_mono_on (neg_nonpos.mpr hu)
    (h.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume) (c := v+2*u))
    (fun z hz => by linarith [(abs_le.mp (ht z hz)).2])
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hl hh
  rw [abs_le]
  constructor <;> linarith

theorem one_drop (h : Nice n f) (hd : 0 < δ) (r : Marks) (j : ℕ) (hu : 0 ≤ u) :
    |one δ j f r - one δ j f (shift r j (-u)) - jump δ j f r * u| ≤ (2/δ)*u^2 := by
  let F := fun x => f (shift r j x)
  have hF : Continuous F := h.lip.cont _ _
  have hg : Continuous (fun z => F (z+δ)) := hF.comp (continuous_id.add continuous_const)
  have hi (x y : ℝ) : IntervalIntegrable F volume x y := hF.intervalIntegrable _ _
  have he : (∫ z in (0:ℝ)..δ, F z) - (∫ z in (0:ℝ)..δ, F (z+ -u)) =
      ∫ z in (-u)..(0:ℝ), F (z+δ) - F z := by
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hi _ _),
      intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_add_right,
      zero_add,zero_add,add_comm δ (-u)]
    linarith only [intervalIntegral.integral_add_adjacent_intervals (hi (-u) 0) (hi 0 δ),
      intervalIntegral.integral_add_adjacent_intervals (hi (-u) (-u+δ)) (hi _ δ)]
  have hh : |(∫ z in (-u)..(0:ℝ), F (z+δ)-F z) - (F δ - f r)*u| ≤ 2*u^2 := by
    apply int_bound (hg.sub hF) hu
    intro z hz
    have ha : |z| ≤ u := by rw [abs_of_nonpos hz.2]; linarith [hz.1]
    have hb := h.lip (near_shift n r j (z+δ) δ)
    have hc := h.lip (near_shift n r j z 0)
    simp only [one_mul,add_sub_cancel_right,shift_zero,sub_zero] at hb hc
    dsimp only [F,Pi.sub_apply]
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (by linarith)
  have ha : (fun z => f (shift (shift r j (-u)) j z)) = fun z => F (z+ -u) := by
    ext z
    simp only [F,shift_shift,add_comm (-u)]
  unfold one avg jump
  rw [ha,← sub_div,div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos hd,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [← he] at hh
  exact hh

theorem mean_drop (h : Nice n f) (hd : 0 < δ) (r : Marks) (hj : j ≤ n) (hu : 0 ≤ u) :
    |mean n δ f r - mean n δ f (shift r j (-u)) - slope n δ f j r * u| ≤ (2/δ)*u^2 := by
  rw [mean_one h.lip hd hj]
  exact one_drop (h.cube hd _) hd _ _ hu

end Transpose.Weak
