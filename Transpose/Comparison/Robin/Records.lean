module

public import Transpose.Comparison.Robin.Range

@[expose] public section

/-! Equal maxima are retained in the chain. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
open Finset
open scoped Classical
variable {I : Type} [Fintype I] (d : Hills I) {i : I} {x t : ℝ}

def Record (x : ℝ) (i : I) : Prop := d.a i < x ∧
  ∀ k, d.a i < d.a k → d.a k < x → d.top k ≤ d.top i

def chain (x t : ℝ) := univ.filter (fun i => d.Record x i ∧ t ≤ d.top i)

theorem mem_chain : i ∈ d.chain x t ↔ d.Record x i ∧ t ≤ d.top i := by simp [chain]

theorem chain_empty (h : d.latest x t = none) : d.chain x t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨h1,h2⟩ := d.mem_chain.mp hi
  exact (d.latest_none.mp h i h1.1).not_ge h2

theorem chain_prev (h : d.latest x t = some i) :
    d.chain x t = insert i (d.chain (d.a i) (d.top i)) := by
  obtain ⟨hi,ht,hg⟩ := d.latest_some.mp h
  have hu (k : I) (h1 : d.a i < d.a k) (h2 : d.a k < x) : d.top k < t :=
    lt_of_not_ge (fun h3 => h1.not_ge (hg k h2 h3))
  ext k
  rw [mem_insert,d.mem_chain,d.mem_chain]
  constructor
  · rintro ⟨⟨hk,hr⟩,hkt⟩
    rcases (hg k hk hkt).eq_or_lt with he|he
    · exact Or.inl (d.inj he)
    · exact Or.inr ⟨⟨he,fun j h1 h2 => hr j h1 (h2.trans hi)⟩,hr i he hi⟩
  · rintro (rfl|⟨⟨hk,hr⟩,hkt⟩)
    · exact ⟨⟨hi,fun j h1 h2 => (hu j h1 h2).le.trans ht⟩,ht⟩
    refine ⟨⟨hk.trans hi,?_⟩,ht.trans hkt⟩
    intro j h1 h2
    rcases lt_trichotomy (d.a j) (d.a i) with he|he|he
    · exact hr j h1 he
    · rwa [d.inj he]
    · exact ((hu j he h2).le.trans ht).trans hkt

theorem notPrev (i : I) : i ∉ d.chain (d.a i) (d.top i) := by
  intro hi
  exact lt_irrefl _ (d.mem_chain.mp hi).1.1

theorem telescope (F : I → ℝ) (x t : ℝ) :
    ∑ i ∈ d.chain x t, (F i - (d.prev i).elim 0 F) = (d.latest x t).elim 0 F := by
  generalize he : (d.chain x t).card = n
  induction n using Nat.strong_induction_on generalizing x t with
  | ind n ih =>
    cases hl : d.latest x t with
    | none => rw [d.chain_empty hl,sum_empty]; rfl
    | some i =>
      have hc := d.chain_prev hl
      rw [hc,card_insert_of_notMem (d.notPrev i)] at he
      rw [hc,sum_insert (d.notPrev i),
        ih _ (by omega : (d.chain (d.a i) (d.top i)).card < n)
          (d.a i) (d.top i) rfl]
      exact sub_add_cancel _ _

def α (i : I) := (d.fit i).2
def γ (i : I) := d.α i - (d.prev i).elim 0 d.α
def packet (F : I → Line) (i : I) (x : ℝ) :=
  atL (F i) x - read F (d.prev i) x 0

theorem packet_sum (F : I → Line) (x t y : ℝ) :
    ∑ i ∈ d.chain x t, d.packet F i y = read F (d.latest x t) y 0 :=
  d.telescope (fun i => atL (F i) y) x t

theorem packet_value (i : I) (y : ℝ) :
    d.packet d.fit i y = d.γ i * (d.hi i - y) := by
  have he := d.solves.top i
  unfold packet γ α
  cases hn : d.prev i <;> rw [hn] at he <;>
    simp only [read_none,read_some,atL,Option.elim_none,Option.elim_some] at he ⊢ <;>
    linarith only [he]

def U (x t y : ℝ) := read d.fit (d.latest x t) y 0

theorem U_eq (x t y : ℝ) :
    d.U x t y = ∑ i ∈ d.chain x t, d.γ i * (d.hi i-y) := by
  unfold U
  rw [← d.packet_sum]
  exact sum_congr rfl fun i _ => d.packet_value i y

end Transpose.Robin.Fit.Hills
