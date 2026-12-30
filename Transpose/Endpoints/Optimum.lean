module

public import Transpose.Endpoints.Upper

@[expose] public section

/-! The actual minimum (well defined on the problem domain) and its
normalization. Outside d ≥ 2 the value is a placeholder. -/
noncomputable section
set_option autoImplicit false
namespace Transpose
open Filter
open scoped Topology Classical

theorem exists_protocol (rule : EndRule) {d : ℕ} (hd : 2 ≤ d) : ∃ q, Feasible rule d q :=
  ⟨_,feasible_all hd rule⟩

def queries (rule : EndRule) (d : ℕ) : ℕ :=
  if hd : 2 ≤ d then Nat.find (exists_protocol rule hd) else 0

theorem queries_spec (rule : EndRule) {d : ℕ} (hd : 2 ≤ d) :
    Feasible rule d (queries rule d) ∧ ∀ q, Feasible rule d q → queries rule d ≤ q := by
  rw [queries,dite_eq_left hd]
  exact ⟨Nat.find_spec _,fun _ => Nat.find_min' _⟩

theorem queries_compare {d : ℕ} (hd : 2 ≤ d) : queries .free d ≤ queries .reset d :=
  (queries_spec .free hd).2 _ (queries_spec .reset hd).1.forget

theorem scale_pos_dim {d : ℕ} (hd : 2 ≤ d) : 0 < scale d := by
  have h : (1:ℝ) < d := by exact_mod_cast (show 1 < d from hd)
  exact mul_pos (by linarith) (Real.log_pos h)

theorem Sharp.limit {rule : EndRule} {c : ℝ} (h : Sharp rule c) :
    Tendsto (fun d => (queries rule d : ℝ)/scale d) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp := half_pos he
  filter_upwards [eventually_ge_atTop 2,h.1 _ hp,h.2 _ hp] with d hd hu hl
  obtain ⟨q,hq,hb⟩ := hu
  obtain ⟨ha,hm⟩ := queries_spec rule hd
  have hq' : (queries rule d : ℝ) ≤ q := by exact_mod_cast hm q hq
  have h1 := (le_div_iff₀ (scale_pos_dim hd)).mpr (hl _ ha)
  have h2 := (div_le_iff₀ (scale_pos_dim hd)).mpr (hq'.trans hb)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [h1,h2,he]

theorem queries_reset_explicit :
    ∀ᶠ d : ℕ in atTop, ∃ n : ℕ, (n:ℝ)^3 ≤ Real.log d ∧
      Real.log d < ((n:ℝ)+1)^3 ∧
      (queries .reset d:ℝ) ≤ 1/2*scale d + 100000000000*d*n := by
  filter_upwards [eventually_ge_atTop 2,reset_explicit] with d hd hr
  obtain ⟨n,q,h1,h2,h3,h4⟩ := hr
  exact ⟨n,h1,h2,le_trans (Nat.cast_le.mpr ((queries_spec _ hd).2 q h3)) h4⟩

theorem queries_free_explicit :
    ∀ᶠ d : ℕ in atTop, ∃ n : ℕ, (n:ℝ)^3 ≤ Real.log d ∧
      Real.log d < ((n:ℝ)+1)^3 ∧
      (queries .free d:ℝ) ≤ 1/4*scale d + 50000000002*d*n := by
  filter_upwards [eventually_ge_atTop 2,free_explicit] with d hd hr
  obtain ⟨n,q,h1,h2,h3,h4⟩ := hr
  exact ⟨n,h1,h2,le_trans (Nat.cast_le.mpr ((queries_spec _ hd).2 q h3)) h4⟩

end Transpose
