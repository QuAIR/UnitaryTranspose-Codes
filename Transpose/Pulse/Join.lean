module

public import Transpose.Pulse.Input

@[expose] public section

/-! A cut is covered by the end of its old block and the beginning of its
new block. The comparison uses S+1=L and includes the two tails. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Pulse

/-- A cut in the interior is contained in a half-open block. -/
private theorem covered {a : ℕ → ℕ} {k z : ℕ} (hl : a 0 < z) (hu : z ≤ a k) :
    ∃ i, i < k ∧ a i < z ∧ z ≤ a (i+1) := by
  induction k with
  | zero => exact (hl.not_ge hu).elim
  | succ k ih =>
    rcases le_or_gt z (a k) with h | h
    · obtain ⟨i,hi,hx,hy⟩ := ih h
      exact ⟨i,by omega,hx,hy⟩
    · exact ⟨k,Nat.lt_succ_self _,h,hu⟩

namespace Mesh
variable {s : Shape} (g : Mesh s)

theorem raw_initial {m z : ℕ} (hz : 1 ≤ z) (hx : z ≤ g.a m) :
    exitMass g.d (g.raw m) z = 0 :=
  empty_exit (c := 1 / Real.sqrt (g.u m)) hz (hx.trans (g.ad _))
    (fun _ _ hi => g.raw_first (hi.trans hx))

theorem raw_compare {m j : ℕ} (hm : m+s.S+s.J ≤ g.H) (hj : j < s.S+s.J) :
    exitMass g.d (g.raw m) (g.a (m+j+1)) ≤ mass (g.raw (m+s.S)) (g.a (m+j)) := by
  rw [Nat.add_assoc m j, g.raw_exit m (j+1) (by omega) (by omega)]
  rcases lt_or_ge j s.S with h | h
  · have hh := g.ale (show m+j ≤ m+s.S by omega) (by omega)
    rw [(g.raw_first_sums (m := m+s.S) (by omega) hh).1]
    exact g.cut_head m j h (by omega)
  · have hs := s.S_succ
    have hh := (g.raw_sums (m+s.S) (j-s.S) hm (by omega)).1
    rw [show m+s.S+(j-s.S) = m+j by omega, show s.L+(j-s.S) = j+1 by omega] at hh
    rw [hh]
    exact g.cut_bound m (j+1) (by omega) (by omega)

theorem raw_join (m : ℕ) (hm : m+s.S+s.J ≤ g.H) :
    Join g.d (g.raw m) (g.raw (m+s.S)) := by
  intro z hz hd
  rcases le_or_gt z (g.a m) with h | h
  · rw [g.raw_initial hz h]
    exact mass_nonneg _ _
  rcases le_or_gt z (g.a (m+s.S+s.J)) with hx | hx
  · obtain ⟨j,hj,hl,hu⟩ := covered (a := fun i => g.a (m+i)) (k := s.S+s.J)
      (by simpa using h) (by simpa [Nat.add_assoc] using hx)
    have hu' : z ≤ g.a (m+j+1) := hu
    exact (exitMass_mono _ hz hu' (g.ad _)).trans ((g.raw_compare hm hj).trans
      (mass_mono _ (show g.a (m+j) ≤ z-1 by change g.a (m+j) < z at hl; omega)))
  · have hs := mass_stable (v := g.raw (m+s.S)) (a := g.a (m+s.S+s.J))
      (b := z-1) (by omega) (fun _ hi _ => g.raw_tail hm hi)
    rw [hs, (g.raw_sums _ _ hm hm).1, ← g.raw_mass m (by omega)]
    exact exitMass_le _ hz hd

def input (m x : ℕ) := 1 / Real.sqrt (s.A (s.L+s.J)) * g.raw m x

theorem input_mass (m : ℕ) (hm : m+s.J ≤ g.H) : mass (g.input m) g.d = 1 := by
  have ha : 0 < s.A (s.L+s.J) := by
    have h := s.Amono (show s.L ≤ s.L+s.J by omega)
    rw [s.Astart] at h
    linarith
  unfold input
  rw [mass_scale, g.raw_mass m hm, div_pow, Real.sq_sqrt ha.le, div_mul_cancel₀ _ ha.ne']
  ring

theorem input_join (m : ℕ) (hm : m+s.S+s.J ≤ g.H) :
    Join g.d (g.input m) (g.input (m+s.S)) := by
  intro z hz hd
  unfold input
  rw [exitMass_scale, mass_scale]
  exact mul_le_mul_of_nonneg_left (g.raw_join m hm z hz hd) (sq_nonneg _)

theorem input_support {m z : ℕ} (hm : m+s.J ≤ g.H) (hx : g.a (m+s.J) < z) :
    g.input m z = 0 := by rw [input, g.raw_tail hm hx, mul_zero]

theorem input_initial {m z : ℕ} (hz : 1 ≤ z) (hx : z ≤ g.a m) :
    exitMass g.d (g.input m) z = 0 := by
  unfold input
  rw [exitMass_scale, g.raw_initial hz hx, mul_zero]

end Mesh
end Transpose.Pulse
