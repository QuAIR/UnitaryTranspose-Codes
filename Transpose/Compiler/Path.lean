module

public import Transpose.Compiler.Embed
public import Transpose.Compiler.Clock

@[expose] public section

/-! The comparison input is only a right multiplication inside the proof.
Each step in this file compiles into the initial or next constructor of
Realizes. Unused memory is consistently embedded by a fixed isometry. -/
noncomputable section
set_option autoImplicit false
open Matrix
namespace Transpose.Compiler

variable {d m n q : ℕ} {K L : Kernel d}

def analysis (W : Op d → Frame d m) (U : Op d) : Frame d m := W U * bar U

def Reaches (q : ℕ) (K : Kernel d) : Prop :=
  ∃ (m : ℕ) (W : Op d → Frame d m), Realizes d q m W ∧ EqOn (gram (analysis W)) K

def oneEnv : Fin 1 → ℂ := fun _ => 1

theorem norm_oneEnv : Normalized oneEnv := by simp [Normalized,oneEnv]

theorem initial (d : ℕ) : Reaches 0 (start d) := by
  have h := env_iso d norm_oneEnv
  refine ⟨1,_,Realizes.initial _ h,?_⟩
  unfold analysis
  rw [gram_iso h, bar_gram]
  exact EqOn.refl _

theorem Reaches.congr (r : Reaches q K) (h : EqOn K L) : Reaches q L := by
  obtain ⟨n,W,hw,hg⟩ := r
  exact ⟨n,W,hw,hg.trans h⟩

theorem place (r : Reaches q K) {A : Op d → Frame d n} (ha : EqOn (gram A) K) :
    ∃ m : ℕ, ∃ W : Op d → Frame d (m+n), Realizes d q (m+n) W ∧
      ∀ U : Op d, Iso U → analysis W U = widen d (emb (Nat.le_add_left n m)) * A U := by
  obtain ⟨m,W,hw,hg⟩ := r
  obtain ⟨M,hM,hm⟩ := bridge (hg.trans ha.symm)
  refine ⟨m,_,post hw hM,?_⟩
  intro U hu
  rw [analysis, Matrix.mul_assoc]
  exact hm U hu

theorem Reaches.next (r : Reaches q K) (h : Step K L) : Reaches (q+1) L := by
  obtain ⟨n,A,ha,hb⟩ := h
  obtain ⟨m,W,hw,he⟩ := place r ha
  have h₁ : Iso (1 : Matrix (Register d (m+n)) (Register d (m+n)) ℂ) := by simp [Iso]
  refine ⟨m+n,_,Realizes.next hw 1 h₁,?_⟩
  let Y := widen d (emb (Nat.le_add_left n m))
  have hy : Iso Y := widen_iso d (emb_iso _)
  have hh (U : Op d) (hu : Iso U) :
      analysis (fun V => (1 : Matrix (Register d (m+n)) (Register d (m+n)) ℂ) *
        (forward (m+n) V * W V)) U = Y * after A U := by
    rw [analysis, Matrix.one_mul, Matrix.mul_assoc, ← analysis, he U hu,
      ← Matrix.mul_assoc, widen_forward, Matrix.mul_assoc]
    rfl
  intro U V hu hv
  rw [gram,hh U hu,hh V hv]
  exact (congrFun (congrFun (gram_iso hy (after A)) U) V).trans (hb U V hu hv)

/-- Every intermediate comparison kernel is implemented in the original
circuit model. The proof does not assume all kernels are normalized. -/
theorem Path.reaches (p : Path q K L) (h : EqOn K (start d)) : Reaches q L := by
  obtain ⟨f,h₀,hq,hs⟩ := p
  have hr : ∀ i, i ≤ q → Reaches i (f i) := by
    intro i hi
    induction i with
    | zero => exact (initial d).congr (h₀.trans h).symm
    | succ i ih => exact (ih (by omega)).next (hs i hi)
  exact (hr q le_rfl).congr hq

theorem Path.terminal (p : Path q K L) (h : EqOn K (start d))
    (e : Op d → Fin n → ℂ) (hl : EqOn L (variableEnd e)) :
    ∃ m : ℕ, ∃ W : Op d → Frame d (m+n), Realizes d q (m+n) W ∧
      ∀ U : Op d, Iso U → W U = target U ((emb (Nat.le_add_left n m)) *ᵥ e U) := by
  have hr := p.reaches h
  have ha : EqOn (gram (fun U => env d (e U))) L := by
    intro U V hu hv
    rw [gram, env_gram]; exact (hl U V hu hv).symm
  obtain ⟨m,W,hw,hg⟩ := place hr ha
  refine ⟨m,W,hw,?_⟩
  intro U hu
  have he := congrArg (fun F => F * Uᵀ) (hg U hu)
  simpa only [analysis, widen_env, env_target, Matrix.mul_assoc (W U), bar_right hu,
    Matrix.mul_one] using he

theorem Path.free (p : Path q K L) (h : EqOn K (start d))
    (e : Op d → Fin n → ℂ) (he : ∀ U, Iso U → Normalized (e U))
    (hl : EqOn L (variableEnd e)) : Feasible .free d q := by
  obtain ⟨m,W,hw,hg⟩ := p.terminal h e hl
  exact ⟨m+n,W,hw,fun U hu => ⟨_,norm_pad (emb_iso _) (he U hu),hg U hu⟩⟩

theorem Path.reset (p : Path q K L) (h : EqOn K (start d))
    (z : Op d → ℂ) (hz : ∀ U, Iso U → star (z U) * z U = 1)
    (hl : EqOn L (phase z)) : Feasible .reset d q := by
  let e (U : Op d) := z U • oneEnv
  have he : EqOn L (variableEnd e) := by
    intro U V hu hv
    rw [hl U V hu hv]
    simp [phase, variableEnd, scalar, e, oneEnv]
  obtain ⟨m,W,hw,hg⟩ := p.terminal h e he
  refine ⟨m+1,W,hw,emb (Nat.le_add_left 1 m) *ᵥ oneEnv,
    norm_pad (emb_iso _) norm_oneEnv,?_⟩
  intro U hu
  refine ⟨z U, hz U hu, ?_⟩
  rw [hg U hu, show e U = z U • oneEnv from rfl, Matrix.mulVec_smul]

end Transpose.Compiler
