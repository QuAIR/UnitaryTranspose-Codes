module

public import Transpose.Pulse.Atom

@[expose] public section

/-! Finite sequences of array inputs. Length n counts joins, so that the
clock in the circuit construction is exactly n*d+1 calls. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Pulse

def Chain (d n : ℕ) (u v : ℕ → ℝ) : Prop :=
  ∃ f : ℕ → ℕ → ℝ, f 0 = u ∧ f n = v ∧ (∀ i, i ≤ n → mass (f i) d = 1) ∧
    ∀ i, i < n → Join d (f i) (f (i+1))

theorem Chain.refl {d : ℕ} {u : ℕ → ℝ} (hu : mass u d = 1) : Chain d 0 u u :=
  ⟨fun _ => u, rfl, rfl, fun _ _ => hu, fun i hi => (Nat.not_lt_zero i hi).elim⟩

theorem Chain.single {d : ℕ} {u v : ℕ → ℝ}
    (hu : mass u d = 1) (hv : mass v d = 1) (h : Join d u v) : Chain d 1 u v := by
  refine ⟨fun i => if i = 0 then u else v, by simp, by simp, ?_, ?_⟩
  · intro i _
    by_cases hi : i = 0 <;> simp [hi, hu, hv]
  · intro i hi
    have : i = 0 := by omega
    simp [this, h]

theorem Chain.trans {d n m : ℕ} {u v w : ℕ → ℝ}
    (hn : Chain d n u v) (hm : Chain d m v w) : Chain d (n+m) u w := by
  obtain ⟨f,hf,hfn,hfm,hfj⟩ := hn
  obtain ⟨g,hg,hgm,hgn,hgj⟩ := hm
  let t := fun i : ℕ => if i ≤ n then f i else g (i-n)
  have hl (i : ℕ) (hi : i ≤ n) : t i = f i := ite_eq_left hi
  have hr (i : ℕ) (hi : n ≤ i) : t i = g (i-n) := by
    rcases hi.eq_or_lt with h | h
    · rw [← h, hl _ le_rfl, Nat.sub_self, hfn, hg]
    · exact ite_eq_right h.not_ge
  refine ⟨t, (hl 0 (by omega)).trans hf, ?_, ?_, ?_⟩
  · rw [hr (n+m) (by omega), Nat.add_sub_cancel_left, hgm]
  · intro i hi
    rcases le_total i n with h | h
    · rw [hl _ h]; exact hfm _ h
    · rw [hr _ h]; exact hgn _ (by omega)
  · intro i hi
    rcases lt_or_ge i n with h | h
    · rw [hl _ h.le, hl _ (by omega)]
      exact hfj _ h
    · rw [hr _ h, hr _ (by omega), show i+1-n=i-n+1 by omega]
      exact hgj _ (by omega)

theorem odds_quarter {d a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ d)
    (hl : b ≤ 2*a) (hr : d+1-a ≤ 2*(d+1-b)) :
    1/4 ≤ odds d a / odds d b := by
  have had := hab.le.trans hb
  have h₁ : (b:ℝ) ≤ 2*a := by exact_mod_cast hl
  have h₂ : (d:ℝ)+1-a ≤ 2*((d:ℝ)+1-b) := by
    have h : ((d+1-a:ℕ):ℝ) ≤ 2*((d+1-b:ℕ):ℝ) := by exact_mod_cast hr
    rwa [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h
  have h₃ := mul_le_mul h₁ h₂ (odds_den had).le (by positivity)
  rw [le_div_iff₀ (odds_pos (ha.trans hab.le) hb), odds, odds]
  have hp := odds_den hb
  have hq := odds_den had
  field_simp
  linarith

theorem atom_chain {d a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ d)
    (hl : b ≤ 2*a) (hr : d+1-a ≤ 2*(d+1-b)) :
    Chain d 2 (atom d a) (atom d b) := by
  have had := hab.le.trans hb
  have hmid := bridge_mass ha hab hb
  have h₁ := Chain.single (atom_full ha had had) hmid (bridge_in ha hab hb)
  have h₂ := Chain.single hmid (atom_full (ha.trans hab.le) hb hb)
    (bridge_out ha hab hb (odds_quarter ha hab hb hl hr))
  exact h₁.trans h₂

/-- The two ends cost at most two arrays per doubling on either side. -/
theorem endpoint_chains {d p k : ℕ} (hp : 1 ≤ p) (hd : 2*p ≤ d) (hk : p ≤ 2^k) :
    ∃ n, n ≤ 2*k ∧ Chain d n (atom d 1) (atom d p) ∧
      Chain d n (atom d (d+1-p)) (atom d d) := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero] at hk
    have h : p = 1 := by omega
    have hd' : 1 ≤ d := by omega
    rw [h, Nat.add_sub_cancel]
    exact ⟨0, by omega, Chain.refl (atom_full le_rfl hd' hd'),
      Chain.refl (atom_full hd' le_rfl le_rfl)⟩
  | succ k ih =>
    by_cases hp' : p = 1
    · have hd' : 1 ≤ d := by omega
      rw [hp', Nat.add_sub_cancel]
      exact ⟨0, by omega, Chain.refl (atom_full le_rfl hd' hd'),
        Chain.refl (atom_full hd' le_rfl le_rfl)⟩
    let a := (p+1)/2
    have ha : 1 ≤ a := by unfold a; omega
    have hap : a < p := by unfold a; omega
    have hp2 : p ≤ 2*a := by unfold a; omega
    have hk' : a ≤ 2^k := by unfold a; rw [pow_succ] at hk; omega
    obtain ⟨n,hn,hl,hr⟩ := ih ha (by omega) hk'
    have h₁ := atom_chain (d := d) ha hap (by omega) hp2 (by omega)
    have h₂ := atom_chain (d := d) (a := d+1-p) (b := d+1-a)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨n+2, by omega, hl.trans h₁, by rw [Nat.add_comm n 2]; exact h₂.trans hr⟩

/-- A uniform fallback at every positive dimension. In particular, the
small cases need no numerical certificates and no special tables. -/
theorem all_dimensions_aux {d a : ℕ} (ha : 1 ≤ a) (had : a ≤ d) :
    Chain d (2*(a-1)) (atom d 1) (atom d a) := by
  induction a, ha using Nat.le_induction with
  | base => exact Chain.refl (atom_full le_rfl had had)
  | succ a ha ih =>
    have h := atom_chain ha (Nat.lt_add_one a) had (by omega) (by omega)
    rw [show 2*(a+1-1)=2*(a-1)+2 by omega]
    exact (ih (by omega)).trans h

theorem all_dimensions {d : ℕ} (hd : 1 ≤ d) :
    Chain d (2*(d-1)) (atom d 1) (atom d d) := all_dimensions_aux hd le_rfl

end Transpose.Pulse
