module

public import Transpose.Pulse.Prefix

@[expose] public section

/-! A two-block connector. A single intermediate input suffices whenever
the ratio of the old and new odds is at least one quarter. This handles
both ends by the same formula, and every pair of consecutive indices. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Pulse

/-- Three endpoint comparisons suffice for joining two inputs. -/
theorem join_blocks {d a b : ℕ} {v w : ℕ → ℝ} (_ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ d)
    (hv : mass v d = 1) (he : exitMass d v a = 0)
    (hm : exitMass d v b ≤ mass w a) (hw : mass w b = 1) : Join d v w := by
  intro z hz hd
  rcases le_or_gt z a with h | h
  · exact (exitMass_mono v hz h (hab.trans hb)).trans (he.le.trans (mass_nonneg _ _))
  rcases le_or_gt z b with h' | h'
  · exact (exitMass_mono v hz h' hb).trans (hm.trans (mass_mono _ (by omega)))
  · exact (exitMass_le v hz hd).trans ((hv.trans hw.symm).le.trans (mass_mono _ (by omega)))

theorem join_endpoint {d a : ℕ} {v w : ℕ → ℝ} (ha : 1 ≤ a) (had : a ≤ d)
    (hv : mass v d = 1) (he : exitMass d v a = 0) (hw : mass w a = 1) :
    Join d v w := join_blocks ha le_rfl had hv he (he.le.trans (mass_nonneg _ _)) hw

def atom (d a x : ℕ) : ℝ :=
  if x ≤ a then 1 / Real.sqrt (odds d a) * Real.sqrt (odds d x - odds d (x-1)) else 0

theorem atom_first {a x : ℕ} (d : ℕ) (hx : x ≤ a) :
    atom d a x = 1 / Real.sqrt (odds d a) * Real.sqrt (odds d x - odds d (x-1)) :=
  ite_eq_left hx

theorem atom_exit {d a : ℕ} (ha : 1 ≤ a) (had : a ≤ d) : exitMass d (atom d a) a = 0 :=
  empty_exit ha had (fun _ _ h => atom_first d h)

theorem atom_prefix {d a x : ℕ} (ha : 1 ≤ a) (had : a ≤ d) (hx : x ≤ a) :
    mass (atom d a) x = odds d x / odds d a := by
  have h := (first_block (v := atom d a) (hx.trans had)
    (fun _ _ h => atom_first d (h.trans hx))).1
  rw [h, div_pow, Real.sq_sqrt (odds_pos ha had).le]
  ring

theorem atom_full {d a x : ℕ} (ha : 1 ≤ a) (had : a ≤ d) (hx : a ≤ x) :
    mass (atom d a) x = 1 := by
  rw [mass_stable (v := atom d a) hx (fun _ h _ => ite_eq_right h.not_ge), atom_prefix ha had le_rfl]
  exact div_self (odds_pos ha had).ne'

theorem atom_output {d a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ d) :
    exitMass d (atom d a) b = 1 - odds d a / odds d b := by
  have had := hab.trans hb
  have hm := (block (v := atom d a) (c := 0) hab hb (by
    intro i hi _
    rw [atom, ite_eq_right hi.not_ge, zero_mul])).2
  have h₁ := (first_block (v := atom d a) had (fun _ _ h => atom_first d h)).2
  have hp := odds_pos ha had
  rw [exitMass, atom_full ha had hab, hm, h₁, zero_mul, add_zero, mul_pow, div_pow,
    Real.sq_sqrt hp.le]
  field_simp

/-- The connector has block masses 1-r and r, where r is the odds ratio. -/
def bridge (d a b x : ℕ) : ℝ :=
  (if x ≤ a then Real.sqrt (1-odds d a / odds d b) / Real.sqrt (odds d a)
   else if x ≤ b then Real.sqrt (odds d a / odds d b) / Real.sqrt (odds d b - odds d a)
   else 0) * Real.sqrt (odds d x - odds d (x-1))

theorem bridge_first {a x : ℕ} (d b : ℕ) (hx : x ≤ a) :
    bridge d a b x = Real.sqrt (1-odds d a / odds d b) / Real.sqrt (odds d a)
      * Real.sqrt (odds d x - odds d (x-1)) := by rw [bridge, ite_eq_left hx]

theorem bridge_exit {d a b : ℕ} (ha : 1 ≤ a) (had : a ≤ d) :
    exitMass d (bridge d a b) a = 0 :=
  empty_exit ha had (fun _ _ h => bridge_first d b h)

private theorem bridge_aux {u v : ℝ} (hu : 0 < u) (h : u < v) :
    (Real.sqrt (1-u/v)/Real.sqrt u)^2 * u = 1-u/v ∧
    (Real.sqrt (u/v)/Real.sqrt (v-u))^2 * (v-u) = u/v ∧
    (Real.sqrt (1-u/v)/Real.sqrt u*u +
      Real.sqrt (u/v)/Real.sqrt (v-u)*(v-u))^2 / v = 4*(u/v)*(1-u/v) := by
  have hv := hu.trans h
  have ht := sub_pos.mpr h
  have hp := Real.sqrt_pos.mpr hu
  have hq := Real.sqrt_pos.mpr hv
  have ht' := Real.sqrt_pos.mpr ht
  have h₁ := sub_nonneg.mpr ((div_lt_one hv).mpr h).le
  have h₂ := (div_pos hu hv).le
  refine ⟨?_,?_,?_⟩
  · rw [div_pow, Real.sq_sqrt hu.le, Real.sq_sqrt h₁, div_mul_cancel₀ _ hu.ne']
  · rw [div_pow, Real.sq_sqrt ht.le, Real.sq_sqrt h₂, div_mul_cancel₀ _ ht.ne']
  · have eq : Real.sqrt (1-u/v)/Real.sqrt u*u +
        Real.sqrt (u/v)/Real.sqrt (v-u)*(v-u) =
        2*Real.sqrt u*Real.sqrt (v-u)/Real.sqrt v := by
      rw [show 1-u/v = (v-u)/v by field_simp, Real.sqrt_div ht.le, Real.sqrt_div hu.le]
      field_simp
      rw [Real.sq_sqrt ht.le, Real.sq_sqrt hu.le]
      ring
    rw [eq, div_pow, mul_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
    field_simp
    ring

theorem bridge_sums {d a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ d) :
    mass (bridge d a b) a = 1-odds d a/odds d b ∧
    mass (bridge d a b) b = 1 ∧
    exitMass d (bridge d a b) b = 1 - 4*(odds d a/odds d b)*(1-odds d a/odds d b) := by
  have had := hab.le.trans hb
  obtain ⟨h₁,h₂⟩ := first_block (v := bridge d a b) had
    (fun _ _ h => bridge_first d b h)
  obtain ⟨h₃,h₄⟩ := block (v := bridge d a b) hab.le hb
    (c := Real.sqrt (odds d a / odds d b) / Real.sqrt (odds d b - odds d a)) (by
      intro i hl hu
      rw [bridge, ite_eq_right hl.not_ge, ite_eq_left hu])
  obtain ⟨hx,hy,hz⟩ := bridge_aux (odds_pos ha had) (odds_lt hab hb)
  rw [exitMass, h₃, h₁, h₄, h₂, hx, hy, hz]
  exact ⟨rfl, by ring, by ring⟩

theorem bridge_in {d a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ d) :
    Join d (atom d a) (bridge d a b) := by
  have had := hab.le.trans hb
  obtain ⟨hx,hy,_⟩ := bridge_sums ha hab hb
  exact join_blocks ha hab.le hb (atom_full ha had had) (atom_exit ha had)
    ((atom_output ha hab.le hb).trans hx.symm).le hy

theorem bridge_mass {d a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ d) :
    mass (bridge d a b) d = 1 := by
  rw [mass_stable hb (by
    intro i hi _
    rw [bridge, ite_eq_right (by omega : ¬i ≤ a), ite_eq_right hi.not_ge, zero_mul])]
  exact (bridge_sums ha hab hb).2.1

theorem bridge_out {d a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ d)
    (hr : 1/4 ≤ odds d a / odds d b) : Join d (bridge d a b) (atom d b) := by
  have had := hab.le.trans hb
  have hb' := ha.trans hab.le
  have hz := (bridge_sums ha hab hb).2.2
  have hm := bridge_mass ha hab hb
  apply join_blocks ha hab.le hb hm (bridge_exit ha had) _ (atom_full hb' hb le_rfl)
  rw [hz, atom_prefix hb' hb hab.le]
  have hl := (div_lt_one (odds_pos hb' hb)).mpr (odds_lt hab hb)
  nlinarith

end Transpose.Pulse
