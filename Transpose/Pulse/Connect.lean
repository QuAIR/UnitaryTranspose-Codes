module

public import Transpose.Pulse.Chain
public import Transpose.Pulse.Join

@[expose] public section

/-! Joining the normalized moving inputs to the two endpoint chains. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Pulse
namespace Mesh
variable {s : Shape} (g : Mesh s)

theorem sweep (n : ℕ) (h : n*s.S+s.J ≤ g.H) :
    Chain g.d n (g.input 0) (g.input (n*s.S)) := by
  refine ⟨fun i => g.input (i*s.S), by simp, rfl, ?_, ?_⟩
  · intro i hi
    have := Nat.mul_le_mul_right s.S hi
    exact g.input_mass _ (by omega)
  · intro i hi
    have hh := Nat.mul_le_mul_right s.S (show i+1 ≤ n from hi)
    rw [Nat.succ_mul] at hh
    dsimp only
    rw [Nat.succ_mul]
    exact g.input_join _ (by omega)

theorem enter {p : ℕ} (hp : 1 ≤ p) (hd : p ≤ g.d) (hj : s.J ≤ g.H)
    (ha : g.a s.J ≤ p) : Chain g.d 1 (atom g.d p) (g.input 0) := by
  have hm := g.input_mass 0 (by omega)
  have he := atom_full hp hd hd
  have hx : mass (g.input 0) p = 1 := by
    rw [← hm]
    exact (mass_stable hd (by
      intro i hi _
      apply g.input_support (by omega)
      rw [Nat.zero_add]
      exact ha.trans_lt hi)).symm
  exact Chain.single he hm (join_endpoint hp hd he (atom_exit hp hd) hx)

theorem leave {m p : ℕ} (hp : 1 ≤ p) (hd : p ≤ g.d) (hm : m+s.J ≤ g.H)
    (ha : g.d+1-p ≤ g.a m) : Chain g.d 1 (g.input m) (atom g.d (g.d+1-p)) := by
  have hl : 1 ≤ g.d+1-p := by omega
  have hu : g.d+1-p ≤ g.d := by omega
  have hx := g.input_mass m hm
  exact Chain.single hx (atom_full hl hu hu)
    (join_endpoint hl hu hx (g.input_initial hl ha) (atom_full hl hu le_rfl))

theorem complete {n p k : ℕ} (h : n*s.S+s.J ≤ g.H)
    (hp : 1 ≤ p) (hd : 2*p ≤ g.d) (hk : p ≤ 2^k)
    (hl : g.a s.J ≤ p) (hr : g.d+1-p ≤ g.a (n*s.S)) :
    ∃ N, N ≤ n + 4*k + 2 ∧ Chain g.d N (atom g.d 1) (atom g.d g.d) := by
  obtain ⟨u,hu,h₁,h₅⟩ := endpoint_chains hp hd hk
  have h₂ := g.enter hp (by omega) (by omega) hl
  have h₃ := g.sweep n h
  have h₄ := g.leave hp (by omega) h hr
  exact ⟨u+1+n+1+u, by omega, (((h₁.trans h₂).trans h₃).trans h₄).trans h₅⟩

end Mesh

namespace Shape
variable (s : Shape)

/-- A common bound for the physical distances to the two ends. -/
def edge : ℝ := s.K * s.ρ^(s.J+s.S+1)

theorem Kedge : s.K ≤ s.edge :=
  le_mul_of_one_le_right s.Kpos.le (one_le_pow₀ s.rho_gt.le)

theorem edge_pos : 0 < s.edge := s.Kpos.trans_le s.Kedge
theorem edge_one : 1 ≤ s.edge := by linarith [s.Kedge, s.Kmin]

end Shape
namespace Mesh
variable {s : Shape} (g : Mesh s)

theorem start_bound {p : ℕ} (hp : 4*s.edge ≤ p) : g.a s.J ≤ p := by
  have hd := g.dpos
  have hd' : (g.d:ℝ)+1 ≤ 2*g.d := by linarith [g.Kd, s.Kmin]
  have h₁ := knot_le (d := g.d) (g.Tpos s.J)
  have h₂ := mul_le_mul_of_nonneg_right hd' (g.Tpos s.J).le
  have h₃ : (g.d:ℝ) * g.T s.J ≤ s.edge := by
    rw [T, ← mul_assoc, mul_div_cancel₀ _ hd.ne']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.rho_gt.le (by omega)) s.Kpos.le
  have h : (knot g.d (g.T s.J):ℝ) ≤ p := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (knot g.d (g.T s.J))) (g.Tpos s.J).le,
      s.edge_pos]
  exact_mod_cast h

theorem finish_bound {p m : ℕ} (hp : 4*s.edge ≤ p)
    (hmax : ((g.d:ℝ)/s.K)^2 < s.ρ^(g.H+1)) (hm : g.H ≤ m+s.J+s.S) :
    g.d+1-p ≤ g.a m := by
  have hd := g.dpos
  have hk := s.Kpos
  have hh := hmax.trans_le (pow_le_pow_right₀ s.rho_gt.le
    (show g.H+1 ≤ m+(s.J+s.S+1) by omega))
  have hu : (g.d:ℝ) < g.T m*s.edge := by
    calc
      _ = s.K/g.d * ((g.d:ℝ)/s.K)^2 * s.K := by field_simp
      _ < s.K/g.d * s.ρ^(m+(s.J+s.S+1)) * s.K :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hh (by positivity)) hk
      _ = _ := by rw [T, Shape.edge, pow_add]; ring
  have h₁ := knot_lt (d := g.d) (g.Tpos m)
  have h₂ : (g.d:ℝ)+1 ≤ 2*g.d := by linarith [g.Kd, s.Kmin]
  have h₃ : (g.d:ℝ)+1 ≤ (knot g.d (g.T m):ℝ)+p := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+g.T m by linarith [g.Tpos m])
    linarith [mul_le_mul_of_nonneg_right hp (g.Tpos m).le,
      mul_le_mul_of_nonneg_right s.edge_one (g.Tpos m).le, s.edge_one]
  have h : g.d+1 ≤ g.a m+p := by exact_mod_cast h₃
  omega

end Mesh

namespace Shape
variable (s : Shape)

/-- Number of joins for any shape and any sufficiently large dimension.
The integer k pays for the short connectors on the two ends. -/
theorem long_chain {d p k : ℕ} (hp : 4*s.edge ≤ p) (hd : 2*p ≤ d) (hk : p ≤ 2^k) :
    ∃ N m : ℕ, N ≤ m + 4*k + 2 ∧ (m:ℝ)*s.S*Real.log s.ρ ≤ 2*Real.log d ∧
      Chain d N (atom d 1) (atom d d) := by
  have hp' : 1 ≤ (p:ℝ) := by linarith [s.edge_one]
  have hp1 : 1 ≤ p := by exact_mod_cast hp'
  have hdp : (p:ℝ) ≤ d := by exact_mod_cast (show p ≤ d by omega)
  have hkd : s.K ≤ d := by linarith [s.Kedge, s.edge_one]
  have hd' : 0 < (d:ℝ) := s.Kpos.trans_le hkd
  have h₁ : 1 ≤ (d:ℝ)/s.K := (one_le_div s.Kpos).mpr hkd
  obtain ⟨H,hH,hx⟩ := exists_nat_pow_near (one_le_pow₀ h₁ (n := 2)) s.rho_gt
  have hJ : s.J ≤ H := by
    have hh : s.ρ^s.J ≤ (d:ℝ)/s.K := by
      rw [le_div_iff₀ s.Kpos, mul_comm]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ s.rho_gt.le (show s.J ≤ s.J+s.S+1 by omega)) s.Kpos.le).trans
        (show s.edge ≤ d by linarith [s.edge_pos])
    by_contra! h
    have hg := hx.trans_le (pow_le_pow_right₀ s.rho_gt.le (show H+1 ≤ s.J from h))
    exact hg.not_ge (hh.trans (show (d:ℝ)/s.K ≤ ((d:ℝ)/s.K)^2 by nlinarith))
  let m := (H-s.J)/s.S
  have he : m*s.S + (H-s.J)%s.S = H-s.J := by
    rw [Nat.mul_comm m]
    exact Nat.div_add_mod _ _
  have hm := Nat.mod_lt (H-s.J) s.Spos
  have hms : m*s.S + s.J ≤ H := by omega
  have hmt : H ≤ m*s.S + s.J + s.S := by omega
  let g : Mesh s := ⟨d,H,hkd,hH⟩
  obtain ⟨N,hN,hchain⟩ := g.complete (n := m) hms hp1 hd hk (g.start_bound hp)
    (g.finish_bound hp hx hmt)
  refine ⟨N,m,hN,?_,hchain⟩
  have h₀ : (d:ℝ)/s.K ≤ d := div_le_self hd'.le (by linarith [s.Kmin])
  have hpow : s.ρ^(m*s.S) ≤ (d:ℝ)^2 :=
    (pow_le_pow_right₀ s.rho_gt.le (show m*s.S ≤ H by omega)).trans
      (hH.trans (pow_le_pow_left₀ (zero_le_one.trans h₁) h₀ 2))
  have hlog := Real.log_le_log (pow_pos s.rho_pos _) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  exact hlog

end Shape
end Transpose.Pulse
