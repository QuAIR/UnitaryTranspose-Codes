module

public import Transpose.Paths.RectangleTurn
public import Transpose.Paths.Eval.Feasible

@[expose] public section

/-! A unit-modulus evaluation coefficient is a determinant power up to
a fixed phase. This also determines the relative phase of an arbitrary
exact reset circuit, without a choice of basis for any multiplicities. -/
noncomputable section
set_option autoImplicit false
namespace Transpose
open Matrix Paths Compiler
variable {d q m : ℕ} {T : Theory d} {W : Op d → Frame d m}

theorem Paths.Theory.Central.phase_det (h : T.Central q) (hd : 2 ≤ d)
    (F : Sq T.ι →ₗ[ℂ] ℂ) (hf : ∀ U, Iso U → UnitPhase (F (T.R U))) :
    ∃ k : ℕ, 1 ≤ k ∧ d*k+1 = d+q ∧
      ∀ U, Iso U → F (T.R U) = U.det^(k-1) * F 1 := by
  obtain ⟨k, hk, hright⟩ := h.phase (by omega) F hf
  cases k with
  | zero => simp at hk; omega
  | succ n =>
    have line (U Q : Op d) (z : ℂ) (hu : Iso U) (hq : Line Q) (hz : UnitPhase z) :
        F (T.R (U * turn Q z)) = z^n * F (T.R U) := by
      have he := (hright U Q hu hq).2 z hz
      rw [pow_succ', mul_assoc] at he
      exact mul_left_cancel₀ hz.ne he
    have full (V : Op d) (hv : Iso V) :
        ∀ U, Iso U → F (T.R (U*V)) = V.det^n * F (T.R U) := by
      apply turn_induction (fun X => ∀ U, Iso U →
        F (T.R (U*X)) = X.det^n * F (T.R U)) _ _ hv
      · intro U _
        rw [Matrix.mul_one, det_one, one_pow, one_mul]
      · intro Q z X hq hz _ ih U hu
        rw [← Matrix.mul_assoc, ih _ (hu.comp (turn_iso hq.toProj hz)),
          line U Q z hu hq hz, det_mul, hq.det_turn, mul_pow, ← mul_assoc,
          mul_comm (X.det^n)]
    refine ⟨n+1, by omega, hk, ?_⟩
    intro U hu
    simpa only [Matrix.one_mul, T.one, Nat.add_sub_cancel] using
      full U hu 1 (by simp [Iso])

/-- Relative phase for any choice of normalized fixed environment and
phase function witnessing reset on the unitary group. -/
theorem Realizes.reset_phase (h : Realizes d q m W) (hd : 2 ≤ d)
    {e : Fin m → ℂ} (he : Normalized e) (z : Op d → ℂ)
    (hz : ∀ U, Iso U → star (z U) * z U = 1)
    (ht : ∀ U, Iso U → W U = target U (z U • e)) :
    ∃ k : ℕ, 1 ≤ k ∧ d*k+1 = d+q ∧
      ∀ U, Iso U → z U = U.det^(k-1) * z 1 := by
  obtain ⟨T, C, _, hρ, hc⟩ := Eval.realized h
  obtain ⟨r,hr⟩ : ∃ r, e r ≠ 0 := by
    by_contra! hn
    simp [Normalized,hn] at he
  let i : Fin d := ⟨0,by omega⟩
  let F := (e r)⁻¹ • Eval.entry T C (r,i) i
  have hf (U : Op d) (hu : Iso U) : F (T.R U) = z U := by
    change (e r)⁻¹ * Eval.eval T C U (r,i) i = z U
    rw [hc U hu, ht U hu, Eval.target_bar hu]
    simp [env, Matrix.one_apply, mul_comm (z U) (e r), inv_mul_cancel_left₀ hr]
  obtain ⟨k, hk, hcount, hdet⟩ := hρ.central.phase_det hd F (by
    intro U hu
    rw [hf U hu]
    exact hz U hu)
  have h1 := hf 1 (by simp [Iso])
  rw [T.one] at h1
  refine ⟨k,hk,hcount,?_⟩
  intro U hu
  rw [← hf U hu, hdet U hu, h1]

/-- Absorb the phase at the identity into the fixed environment. -/
theorem Realizes.reset_det (h : Realizes d q m W) (hd : 2 ≤ d) (hw : Exact .reset W) :
    ∃ k : ℕ, 1 ≤ k ∧ d*k+1 = d+q ∧ ∃ e : Fin m → ℂ, Normalized e ∧
      ∀ U : Op d, Iso U → W U = target U (U.det^(k-1) • e) := by
  obtain ⟨e,he,ht⟩ := hw
  have hh : ∀ U, ∃ z : ℂ, Iso U → star z * z = 1 ∧ W U = target U (z • e) := by
    intro U
    by_cases hu : Iso U
    · obtain ⟨z,hz,hz'⟩ := ht U hu
      exact ⟨z, fun _ => ⟨hz,hz'⟩⟩
    exact ⟨1, fun h => (hu h).elim⟩
  choose z hz using hh
  obtain ⟨k,hk,hcount,hdet⟩ := h.reset_phase hd he z
    (fun U hu => (hz U hu).1) (fun U hu => (hz U hu).2)
  refine ⟨k,hk,hcount,z 1 • e,he.phase (hz 1 (by simp [Iso])).1,?_⟩
  intro U hu
  rw [(hz U hu).2, hdet U hu, smul_smul]

end Transpose
