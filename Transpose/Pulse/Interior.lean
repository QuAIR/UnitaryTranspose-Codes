module

public import Transpose.Pulse.Asymptotic

@[expose] public section

/-! The shorter chain to a prescribed interior index only traverses half
of the logarithmic odds range. The estimates are uniform in that index. -/
noncomputable section
set_option autoImplicit false
open Filter Real
namespace Transpose.Pulse
namespace Mesh
variable {s : Shape} (g : Mesh s)

theorem leave_to {m b : ℕ} (hb : 1 ≤ b) (hm : m+s.J ≤ g.H) (ha : b ≤ g.a m) :
    Chain g.d 1 (g.input m) (atom g.d b) := by
  have hu := ha.trans (g.ad m)
  have hx := g.input_mass m hm
  exact Chain.single hx (atom_full hb hu hu)
    (join_endpoint (hb.trans ha) (g.ad m) hx (g.input_initial (hb.trans ha) le_rfl)
      (atom_full hb hu ha))

theorem interior_knot {C m b : ℕ} (hb : b ≤ g.d) (hc : g.d ≤ C*(g.d-b))
    (hC : (C:ℝ)+4 ≤ s.K) (hm : m ≤ g.H) (ht : (g.d:ℝ) ≤ s.ρ^m) :
    b ≤ g.a m := by
  have hc' : (g.d:ℝ) ≤ (C:ℝ)*((g.d:ℝ)-b) := by
    have h' : (g.d:ℝ) ≤ (C:ℝ)*((g.d-b:ℕ):ℝ) := by exact_mod_cast hc
    rwa [Nat.cast_sub hb] at h'
  have hb' : (b:ℝ) ≤ g.d := by exact_mod_cast hb
  have hu : odds g.d b ≤ C := by
    rw [odds, div_le_iff₀ (odds_den hb)]
    linarith [Nat.cast_nonneg (α := ℝ) C]
  have h₁ : s.K ≤ g.T m := by
    rw [T, div_mul_eq_mul_div, le_div_iff₀ g.dpos]
    exact mul_le_mul_of_nonneg_left ht s.Kpos.le
  have h₂ : (C:ℝ) ≤ g.u m := by
    have h₃ := mul_le_mul_of_nonneg_left h₁
      (sub_nonneg.mpr (s.εbase.trans s.εlt.le))
    have he : (1-4/s.K)*s.K = s.K-4 := by have := s.Kpos; field_simp
    linarith [g.ulower m hm]
  by_contra! h
  exact (odds_lt h hb).not_ge (hu.trans h₂)

end Mesh
namespace Shape
variable (s : Shape)

/-- Number of joins, with the last pulse chosen at the first stride
where the odds are at least K. -/
theorem interior_chain {d p k C : ℕ} (hp : 4*s.edge ≤ p)
    (hd : 2*p^2 ≤ d) (hk : p ≤ 2^k) (hC : (C:ℝ)+4 ≤ s.K) :
    ∃ N m : ℕ, N ≤ m + 2*k + 3 ∧ (m:ℝ)*s.S*log s.ρ ≤ log d ∧
      ∀ b, 1 ≤ b → b ≤ d → d ≤ C*(d-b) →
        Chain d N (atom d 1) (atom d b) := by
  have hp' : 1 ≤ (p:ℝ) := by linarith [s.edge_one]
  have hp1 : 1 ≤ p := by exact_mod_cast hp'
  have hd' : 2*(p:ℝ)^2 ≤ d := by exact_mod_cast hd
  have hd'' : 2*p ≤ d := by
    have h : p ≤ p^2 := by rw [sq]; exact Nat.le_mul_self _
    omega
  have hdp : (p:ℝ) ≤ d := by exact_mod_cast (show p ≤ d by omega)
  have hkd : s.K ≤ d := by linarith [s.Kedge, s.edge_one]
  have hpos : 0 < (d:ℝ) := s.Kpos.trans_le hkd
  have h₁ : 1 < s.ρ^s.S := one_lt_pow₀ s.rho_gt s.Spos.ne'
  obtain ⟨m,hm,hx⟩ := exists_nat_pow_near (hp'.trans hdp) h₁
  rw [← pow_mul, Nat.mul_comm] at hm hx
  have h₂ : s.K^2 * s.ρ^(s.S+s.J) ≤ d := by
    have hh : s.K^2 * s.ρ^(s.S+s.J) ≤ s.edge^2 := by
      rw [edge, mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.rho_gt.le (by omega)) (sq_nonneg _)
    have h₃ := pow_le_pow_left₀ s.edge_pos.le
      (show s.edge ≤ (p:ℝ) by linarith [s.edge_one]) 2
    linarith
  have hlim : s.ρ^((m+1)*s.S + s.J) ≤ ((d:ℝ)/s.K)^2 := by
    have hkpos := s.Kpos
    rw [div_pow, le_div_iff₀ (by positivity), Nat.succ_mul, Nat.add_assoc, pow_add]
    have h₃ := mul_le_mul hm h₂ (mul_nonneg (sq_nonneg _) (pow_pos s.rho_pos _).le) hpos.le
    linarith
  let g : Mesh s := ⟨d,(m+1)*s.S+s.J,hkd,hlim⟩
  obtain ⟨u,hu,hin,_⟩ := endpoint_chains hp1 hd'' hk
  have h₃ := g.enter hp1 (by change p ≤ d; omega)
    (by change s.J ≤ (m+1)*s.S+s.J; omega) (g.start_bound hp)
  have h₄ := g.sweep (m+1) le_rfl
  have hlog := log_le_log (pow_pos s.rho_pos _) hm
  rw [log_pow, Nat.cast_mul] at hlog
  refine ⟨u+1+(m+1)+1,m,by omega,hlog,?_⟩
  intro b hb hbd hc
  have ha := g.interior_knot hbd hc hC
    (show (m+1)*s.S ≤ g.H from Nat.le_add_right _ _) hx.le
  exact ((hin.trans h₃).trans h₄).trans (g.leave_to hb le_rfl ha)

end Shape
private theorem interior_size {n d : ℕ} (hd : 1 ≤ d) (hn : 1000000 ≤ n)
    (hl : (n:ℝ)^3 ≤ log d) : 2*(2^(20000000000*n))^2 ≤ d := by
  have hn' : 1000000 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hh : 40000000000*(n:ℝ)+1 ≤ (n:ℝ)^3 := by
    have h : 1000000000000 ≤ (n:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]
  have hu : (2:ℝ) * ((2:ℝ)^(20000000000*n))^2 ≤ d := by
    rw [← log_le_log_iff (by positivity) hd', log_mul (by norm_num) (by positivity),
      log_pow, log_pow]
    push_cast
    have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast hu

/-- A common number of joins works for all interior targets b. The target
condition uses only integer multiplication and subtraction. -/
theorem quantitative_interior {C d n : ℕ} (hd : 1 ≤ d) (hn : 1000000 ≤ n)
    (hC : C ≤ n) (hl : (n:ℝ)^3 ≤ log d) (hu : log d < ((n:ℝ)+1)^3) :
    ∃ N : ℕ, ((N*d+1:ℕ):ℝ) ≤ (1/4)*scale d + 50000000000*d*n ∧
      ∀ b, 1 ≤ b → b ≤ d → d ≤ C*(d-b) → Chain d N (atom d 1) (atom d b) := by
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨s,hL,hJ⟩ := shape_exists hn₂
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn₂
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hC' : (C:ℝ)+4 ≤ s.K := by
    have h₁ : (C:ℝ) ≤ n := by exact_mod_cast hC
    have h₂ : (s.L:ℝ) = (n:ℝ)^2 := by exact_mod_cast hL
    nlinarith [s.Klinear]
  obtain ⟨N,m,hN,hm,hc⟩ := s.interior_chain (k := 20000000000*n)
    (s.edge_cover hn₂ hL hJ) (interior_size hd hn hl) le_rfl hC'
  have hm' := s.main_length (m := 2*m) hn₂ hL hu (by push_cast; linarith)
  push_cast at hm'
  have hN' : (N:ℝ) ≤ m + 2*(20000000000*(n:ℝ))+3 := by exact_mod_cast hN
  have h : (N:ℝ)+1 ≤ log d/4 + 50000000000*n := by linarith
  refine ⟨N,?_,hc⟩
  unfold scale
  push_cast
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) d)]

theorem eventual_interior (C k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∃ n N : ℕ, k ≤ n ∧ (n:ℝ)^3 ≤ log d ∧ log d < ((n:ℝ)+1)^3 ∧
      ((N*d+1:ℕ):ℝ) ≤ (1/4)*scale d + 50000000000*d*n ∧
      ∀ b, 1 ≤ b → b ≤ d → d ≤ C*(d-b) → Chain d N (atom d 1) (atom d b) := by
  filter_upwards [eventually_ge_atTop (1:ℕ), eventual_chains (max C (max k 1000000))]
    with d hd hx
  obtain ⟨n,_,hn,hl,hu,_⟩ := hx
  obtain ⟨N,hb,hc⟩ := quantitative_interior hd (by omega) (show C ≤ n by omega) hl hu
  exact ⟨n,N,by omega,hl,hu,hb,hc⟩

theorem quarter_chains (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∃ N : ℕ, ((N*d+1:ℕ):ℝ) ≤ (1/4+ε)*scale d ∧
      ∀ b, 1 ≤ b → b ≤ d → d ≤ C*(d-b) → Chain d N (atom d 1) (atom d b) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (50000000000/ε)
  filter_upwards [eventual_interior C k] with d hd
  obtain ⟨n,N,hn,hl,_,hN,hc⟩ := hd
  have hn' : (k:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show n ≤ n^2 by
    rw [sq]; exact Nat.le_mul_self _)
  have h₂ := (div_le_iff₀ hε).mp (hk.le.trans (hn'.trans h₁))
  have h₃ : 50000000000*(n:ℝ) ≤ ε*log d := by
    linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hl hε.le]
  refine ⟨N,hN.trans ?_,hc⟩
  unfold scale
  linarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) d)]

end Transpose.Pulse
