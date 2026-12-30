module

public import Transpose.Paths.SectorTotal
public import Transpose.Paths.TurnInduction

@[expose] public section

/-! In a rectangle the whole remaining representation is scalar. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset Cells Compiler
variable {d N : ℕ} {T : Theory d}

theorem gen_up {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (P : Sq ι)
    {Q : Sq κ} (hq : Line Q) : gen (up κ P) Q = P := by
  ext i j
  have h : ∑ k, Q k k = 1 := hq.unit
  simp [gen_apply,mul_ite,← Finset.sum_mul,h]

theorem Sector.gen_rect (p : Sector T) (e : p.h = rect d N)
    {Q : Op d} (hq : Line Q) : gen T.A Q * p.P = (N:ℂ) • p.P := by
  rw [← gen_right,p.full_act e]
  have h : (N:ℝ) • up (Fin d) p.P = up (Fin d) ((N:ℝ) • p.P) := (up_smul _ _).symm
  rw [h,gen_up _ hq,← Complex.coe_smul,Complex.ofReal_natCast]

theorem UnitPhase.mul {x y : ℂ} (hx : UnitPhase x) (hy : UnitPhase y) :
    UnitPhase (x*y) := by
  rw [UnitPhase,star_mul,← mul_assoc,mul_assoc (star y),show star x*x=1 from hx, mul_one]
  exact hy

theorem Sector.scalar_rect (p : Sector T) (e : p.h = rect d N)
    {U : Op d} (hu : Iso U) : ∃ z : ℂ, UnitPhase z ∧ T.R U * p.P = z • p.P := by
  apply turn_induction (fun X => ∃ z : ℂ, UnitPhase z ∧ T.R X * p.P = z • p.P) _ _ hu
  · exact ⟨1,by simp [UnitPhase],by rw [T.one,Matrix.one_mul,one_smul]⟩
  · rintro Q z X hq hz _ ⟨x,hx,he⟩
    have h1 : UnitPhase (star z * z^N) := by
      rw [UnitPhase,star_mul,star_star,star_pow,mul_assoc,← mul_assoc z,
        mul_comm z,show star z*z=1 from hz,one_mul,← mul_pow,show star z*z=1 from hz,one_pow]
    have h2 := (T.modes hq).eigen_phase (p.gen_rect e hq) hz
    have hm := congrArg (fun M => star z • M) h2
    rw [Matrix.smul_mul,smul_smul,show star z*z=1 from hz,one_smul,smul_smul] at hm
    refine ⟨x*(star z*z^N),hx.mul h1,?_⟩
    rw [T.mul,Matrix.mul_assoc,he,Matrix.mul_smul,hm,smul_smul]

theorem Sector.reset (p : Sector T) (e : p.h = rect d N) :
    ∃ z : Op d → ℂ, (∀ U, Iso U → star (z U)*z U = 1) ∧ EqOn (p.mark N) (phase z) := by
  classical
  have h : ∀ U, ∃ z : ℂ, Iso U → UnitPhase z ∧ T.R U * p.P = z • p.P := by
    intro U
    by_cases hu : Iso U
    · obtain ⟨z,hz⟩ := p.scalar_rect e hu
      exact ⟨z,fun _ => hz⟩
    exact ⟨1,fun hu' => False.elim (hu hu')⟩
  choose z hz using h
  refine ⟨z,fun U hu => (hz U hu).1,?_⟩
  rw [Sector.mark,p.full e]
  exact route_reset (lt_of_lt_of_le (by decide) p.dim) p.proj p.nz fun U hu => (hz U hu).2

end Transpose.Paths
