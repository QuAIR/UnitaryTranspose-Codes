module

public import Transpose.Paths.Route.Phase

@[expose] public section

/-! Equality of represented scalar functions on unitaries is enough
to compare their first moments. In particular all coordinates of a
fixed final state times a phase have the same generator eigenvalue. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset

theorem pair_sub {d : ℕ} (X Y P : Op d) : pair (X-Y) P = pair X P - pair Y P := by
  simp only [pair,Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

variable {d : ℕ} {T : Theory d}

theorem moment_respects {F G : Sq T.ι →ₗ[ℂ] ℂ}
    (he : ∀ V : Op d, Iso V → F (T.R V) = G (T.R V)) {P : Op d} (hp : Line P) :
    F (gen T.A P) = G (gen T.A P) := by
  let m := T.modes hp
  rw [m.first,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul]
  exact wave_first m.k (fun i => F (m.amp i)) (fun i => G (m.amp i)) fun z hz => by
    rw [m.moment_eval F z hz, m.moment_eval G z hz, he _ (turn_iso hp.toProj hz)]

theorem moment_scalar {k : ℕ} {F G : Sq T.ι →ₗ[ℂ] ℂ} {U : Op d} (hu : Iso U)
    (hk : ∀ P : Op d, Line P → F (T.R U * gen T.A P) = (k:ℂ)*F (T.R U))
    {w : ℂ} (he : ∀ V : Op d, Iso V → G (T.R V) = w * F (T.R V)) :
    momentMatrix T.A (T.translate G U) = ((k:ℂ) * G (T.R U)) • (1 : Op d) := by
  have h (V : Op d) (hv : Iso V) :
      T.translate G U (T.R V) = (w • T.translate F U) (T.R V) := by
    change G (T.R U * T.R V) = w * F (T.R U * T.R V)
    rw [← T.mul,he _ (hu.comp hv)]
  apply sub_eq_zero.mp
  apply pair_separates
  intro P hp
  rw [pair_sub, pair_scalar_line _ hp, moment_pair, moment_respects h hp]
  change w * F (T.R U * gen T.A P) - (k:ℂ) * G (T.R U) = 0
  rw [hk _ hp, he _ hu]
  ring

end Transpose.Paths
