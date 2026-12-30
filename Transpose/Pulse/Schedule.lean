module

public import Transpose.Pulse.Energy

@[expose] public section

/-! A finite scalar schedule. At every clock tick before the first exit
the total query weight is one. During a partial exit the residual query
weight is exactly the still undispatched output prefix. -/
noncomputable section
set_option autoImplicit false
open Finset
namespace Transpose.Pulse
open Sweep

structure Program (d N b : ℕ) where
  f : ℕ → ℕ → ℝ
  pos : 1 ≤ b
  bound : b ≤ d
  first : f 0 = atom d 1
  last : f N = atom d b
  normalized : ∀ i, i ≤ N → mass (f i) d = 1
  joined : ∀ i, i < N → Join d (f i) (f (i+1))

theorem Chain.program {d N b : ℕ} (h : Chain d N (atom d 1) (atom d b))
    (hb : 1 ≤ b) (hbd : b ≤ d) : Nonempty (Program d N b) := by
  obtain ⟨f,h₀,hN,hm,hj⟩ := h
  exact ⟨⟨f,hb,hbd,h₀,hN,hm,hj⟩⟩

theorem in_first {d : ℕ} (hd : 1 ≤ d) (t : ℤ) :
    inEnergy d 0 (atom d 1) t = if t = 0 then 1 else 0 := by
  unfold inEnergy
  rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hd⟩), tick_first]
  · simp [atom_one hd le_rfl, stamp]
  · intro x hx hne
    rw [atom_one hd (mem_Icc.mp hx).1, ite_eq_right hne, stamp_zero]

theorem out_before {d N : ℕ} (u : ℕ → ℝ) {t : ℤ} (ht : t ≤ ((N*d:ℕ):ℤ)) :
    outEnergy d N u t = 0 := by
  apply sum_eq_zero
  intro y hy
  have h := (mem_Icc.mp hy).2
  unfold stamp
  rw [tick_out, Nat.succ_mul, Nat.cast_add]
  exact ite_eq_right (by omega)

theorem out_at {d z : ℕ} (N : ℕ) (u : ℕ → ℝ) (hz : 1 ≤ z) (hd : z ≤ d) :
    outEnergy d N u (tick d N 0 z) = (out d u z)^2 := by
  unfold outEnergy
  rw [sum_eq_single_of_mem z (mem_Icc.mpr ⟨hz,hd⟩)]
  · exact ite_eq_left rfl
  · intro y _ hne
    unfold stamp
    rw [tick_out, tick_out]
    exact ite_eq_right (by omega)

namespace Program
variable {d N b : ℕ} (P : Program d N b)

include P in
theorem dim : 1 ≤ d := P.pos.trans P.bound

theorem balance (t : ℤ) :
    energy d P.f t N - energy d P.f (t-1) N =
    (if t = 0 then 1 else 0) - outEnergy d N (P.f N) t := by
  rw [energy_step P.dim P.normalized P.joined, P.first, in_first P.dim]

theorem off {t : ℤ} (ht : t < 0 ∨ ((N*d+1+(d-b):ℕ):ℤ) ≤ t) : energy d P.f t N = 0 := by
  have ha (i : ℕ) (hi : i ≤ N) : arrayEnergy d i (P.f i) t = 0 := by
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    have hx' := (mem_Icc.mp hx).1
    have hy' := (mem_Icc.mp hy).2
    by_cases h : horiz d (P.f i) x y ≠ 0 ∨ vert d (P.f i) x y ≠ 0
    · have hxy : x ≤ y := by
        by_contra! he
        obtain ⟨h₁,h₂⟩ := below_diagonal d (P.f i) he
        exact h.elim (· h₁) (· h₂)
      have h₀ := tick_range P.first P.last P.bound hi hx' hxy hy' h
      have hne : t ≠ tick d i x y := by omega
      simp [hEnergy,vEnergy,stamp,hne]
    · push Not at h
      simp [hEnergy,vEnergy,h.1,h.2]
  have hc (i : ℕ) (hi : i < N) : carryEnergy d i (P.f i) (P.f (i+1)) t = 0 := by
    apply sum_eq_zero
    intro z hz
    have h := tick_join_range hi (mem_Icc.mp hz).1 (mem_Icc.mp hz).2
    exact ite_eq_right (by omega)
  suffices ∀ i, i ≤ N → energy d P.f t i = 0 from this N le_rfl
  intro i hi
  induction i with
  | zero => exact ha 0 hi
  | succ i ih => rw [energy, ih (by omega), hc i hi, ha _ hi, add_zero, add_zero]

theorem active (t : ℕ) (ht : t ≤ N*d) : energy d P.f t N = 1 := by
  have h := P.balance t
  rw [out_before _ (by exact_mod_cast ht)] at h
  induction t with
  | zero =>
    rw [Nat.cast_zero, ite_eq_left rfl, P.off (t := 0-1) (Or.inl (by omega)), sub_zero, sub_zero] at h
    rw [Nat.cast_zero]
    exact h
  | succ t ih =>
    have h' := P.balance t
    rw [out_before _ (by exact_mod_cast (show t ≤ N*d by omega))] at h'
    specialize ih (by omega) h'
    rw [Nat.cast_succ, add_sub_cancel_right, ite_eq_right (by omega), ih] at h
    rw [Nat.cast_succ]
    linarith

theorem remainder {z : ℕ} (hz : 1 ≤ z) (hzd : z ≤ d) :
    energy d P.f (tick d N 0 z) N = mass (out d (P.f N)) (z-1) := by
  have hh (i : ℕ) (hi : 1 ≤ i) (hid : i ≤ d) :
      energy d P.f (tick d N 0 i) N =
        energy d P.f (tick d N 0 i - 1) N - out d (P.f N) i ^ 2 := by
    have he := P.balance (tick d N 0 i)
    have ht : tick d N 0 i ≠ 0 := by rw [tick_out,Nat.succ_mul,Nat.cast_add]; omega
    rw [ite_eq_right ht, out_at _ _ hi hid] at he
    linarith
  suffices ∀ k i : ℕ, 1 ≤ i → k+i = d →
      energy d P.f (tick d N 0 i) N = mass (out d (P.f N)) (i-1) from
    this (d-z) z hz (by omega)
  intro k
  induction k with
  | zero =>
    intro i hi he
    have h : i = d := by omega
    subst i
    have he' : mass (out d (P.f N)) d = mass (out d (P.f N)) (d-1) + out d (P.f N) d ^ 2 := by
      simpa only [Nat.sub_add_cancel hi] using mass_succ (out d (P.f N)) (d-1)
    rw [Sweep.norm _ hi,P.normalized _ le_rfl] at he'
    rw [hh d hi le_rfl, tick_last, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      P.active _ le_rfl]
    linarith
  | succ k ih =>
    intro i hi he
    have ht : tick d N 0 i - 1 = tick d N 0 (i+1) := by
      rw [tick_out,tick_out]; push_cast; ring
    rw [hh i hi (by omega), ht, ih (i+1) (by omega) (by omega), Nat.add_sub_cancel]
    have he' : mass (out d (P.f N)) i = mass (out d (P.f N)) (i-1) + out d (P.f N) i ^ 2 := by
      simpa only [Nat.sub_add_cancel hi] using mass_succ (out d (P.f N)) (i-1)
    linarith

theorem exact_clock (P : Program d N d) (t : ℕ) :
    energy d P.f t N = if t < N*d+1 then 1 else 0 := by
  by_cases h : t < N*d+1
  · rw [ite_eq_left h]; exact P.active t (by omega)
  · rw [ite_eq_right h]; exact P.off (Or.inr (by omega))

end Program
end Transpose.Pulse
