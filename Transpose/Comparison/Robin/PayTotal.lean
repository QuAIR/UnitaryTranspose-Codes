module

public import Transpose.Comparison.Robin.PayPoint
public import Transpose.Comparison.Robin.PayExit

@[expose] public section

/-! Integrating the benchmark. Each family member has its own depth witness. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Transpose.Robin.Pay
open MeasureTheory Real Filter Set
open Transpose.Robin.Sig
open scoped Topology
variable {I K : Type} [Fintype I] [Fintype K]
variable {n i j : ℕ} {r : Marks} {a b x y z : ℝ}
variable {H : ℝ → ℝ} {U : Family I} {V : Family K} {u : I → ℝ} {v : K → ℝ}
variable {f : ℝ → ℝ}

omit [Fintype I] in
theorem coef_int (U : Family I) (k : I) (hf : Continuous f) :
    Integrable (fun z => coef U k z * f z) := by
  simp only [coef,mul_assoc]
  exact (win_int hf _ _).const_mul _

omit [Fintype I] in
theorem coef_eval (U : Family I) (k : I) (hs : U.x k ≤ U.y k) :
    (∫ z, coef U k z * f z) = U.γ k * ∫ z in U.x k..U.y k, f z := by
  simp only [coef,mul_assoc]
  rw [integral_const_mul,win_eval hs]

omit [Fintype I] in
theorem topTerm_int (h0 : Continuous H) (h1 : Continuous (deriv H))
    (hu : Choice U u) (a b : ℝ) (k : I) : Integrable (topTerm U H a b u k) :=
  (coef_int U k (top_cont h0 h1)).add ((tf_int hu (g_cont a b) k).const_mul _)

omit [Fintype K] in
theorem botTerm_int (h0 : Continuous H) (h1 : Continuous (deriv H))
    (hv : Choice V v) (a b : ℝ) (k : K) : Integrable (botTerm V H a b v k) :=
  (coef_int V k (bot_cont h0 h1)).add ((bf_int hv (g_cont a b) k).const_mul _)

omit [Fintype I] in
theorem topTerm_eval (hd : Differentiable ℝ H) (h1 : Continuous (deriv H))
    (ht : Top U H) (hu : Choice U u) (a b : ℝ) (k : I) :
    (∫ z, topTerm U H a b u k z) =
      U.γ k * (J a b (U.y k)-J a b (U.x k) +
        8*c a b^2*g a b (U.x k)*(∫ z in U.x k..U.y k, g a b z) +
        2*c a b^2*g a b (U.x k)*(H (U.x k)-H (u k))*(∫ z in U.x k..u k, g a b z)) := by
  unfold topTerm
  rw [integral_add (coef_int U k (top_cont hd.continuous h1))
    ((tf_int hu (g_cont a b) k).const_mul _), coef_eval U k (ht.span k).le,
    top_eval hd h1 (ht.tie k), integral_const_mul, tf_eval hu (g_cont a b)]
  ring

omit [Fintype K] in
theorem botTerm_eval (hd : Differentiable ℝ H) (h1 : Continuous (deriv H))
    (hb : Bot V H) (hv : Choice V v) (a b : ℝ) (k : K) :
    (∫ z, botTerm V H a b v k z) =
      V.γ k * (Jr a b (V.x k)-Jr a b (V.y k) +
        8*c a b^2*g a b (V.y k)*(∫ z in V.x k..V.y k, g a b z) +
        2*c a b^2*g a b (V.y k)*(H (v k)-H (V.y k))*(∫ z in v k..V.y k, g a b z)) := by
  unfold botTerm
  rw [integral_add (coef_int V k (bot_cont hd.continuous h1))
    ((bf_int hv (g_cont a b) k).const_mul _), coef_eval V k (hb.span k).le,
    bot_eval hd h1 (hb.tie k), integral_const_mul, bf_eval hv (g_cont a b)]
  ring

theorem bench_int (h0 : Continuous H) (h1 : Continuous (deriv H))
    (hu : Choice U u) (hv : Choice V v) (a b : ℝ) :
    Integrable (bench U V H a b u v) :=
  ((speed_int a b).add (integrable_finsetSum Finset.univ
    (f := topTerm U H a b u) (fun k _ => topTerm_int h0 h1 hu a b k))).add
    (integrable_finsetSum Finset.univ (f := botTerm V H a b v)
      (fun k _ => botTerm_int h0 h1 hv a b k))

theorem bench_nonneg (h0 : Continuous H) (h1 : Continuous (deriv H))
    (hu : Choice U u) (hv : Choice V v) (hU : ∀ k, 0 ≤ ∫ z, topTerm U H a b u k z)
    (hV : ∀ k, 0 ≤ ∫ z, botTerm V H a b v k z) : 0 ≤ ∫ z, bench U V H a b u v z := by
  have ht : ∀ k ∈ Finset.univ, Integrable (topTerm U H a b u k) :=
    fun k _ => topTerm_int h0 h1 hu a b k
  have hb : ∀ k ∈ Finset.univ, Integrable (botTerm V H a b v k) :=
    fun k _ => botTerm_int h0 h1 hv a b k
  have hti := integrable_finsetSum Finset.univ (f := topTerm U H a b u) ht
  have hbi := integrable_finsetSum Finset.univ (f := botTerm V H a b v) hb
  have hti' : Integrable (fun z => speed a b z + ∑ k, topTerm U H a b u k z) :=
    (speed_int a b).add hti
  unfold bench
  rw [integral_add hti' hbi, integral_add (speed_int a b) hti,
    integral_finsetSum Finset.univ (f := topTerm U H a b u) ht,
    integral_finsetSum Finset.univ (f := botTerm V H a b v) hb,
    speed_zero,zero_add]
  exact add_nonneg (Finset.sum_nonneg fun k _ => hU k) (Finset.sum_nonneg fun k _ => hV k)

theorem witnesses (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j)
    (ht : Top U (h n r)) (hb : Bot V (h n r)) :
    ∃ (u : I → ℝ) (v : K → ℝ), Choice U u ∧ Choice V v ∧
      0 ≤ ∫ z : ℝ, bench U V (h n r) (r i) (r j) u v z := by
  let up := fun k => upper_exit n r i j (U.x k) (U.y k) hi hj hij
    (ht.span k) (ht.tie k) (ht.dom k) (ht.loc k)
  let dn := fun k => lower_exit n r i j (V.x k) (V.y k) hi hj hij
    (hb.span k) (hb.tie k) (hb.dom k) (hb.loc k)
  let u := fun k => (up k).choose
  let v := fun k => (dn k).choose
  have hu : Choice U u := fun k => (up k).choose_spec.1
  have hv : Choice V v := fun k => (dn k).choose_spec.1
  refine ⟨u,v,hu,hv,bench_nonneg (h_cont n r) (h_reg n r) hu hv ?_ ?_⟩
  · intro k
    rw [topTerm_eval (h_diff n r) (h_reg n r) ht hu]
    exact mul_nonneg (ht.pos k) (up k).choose_spec.2
  · intro k
    rw [botTerm_eval (h_diff n r) (h_reg n r) hb hv]
    exact mul_nonneg (hb.pos k) (dn k).choose_spec.2

end Transpose.Robin.Pay
