module

public import Transpose.Compiler.Clock
public import Transpose.Freeze.Cell

@[expose] public section

/-! Cancellation lemmas for partial schedules at a common deadline.
A boundary may be emitted at many different ticks. The index of the
unitary oracle is shared by all summands at a given tick. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Freeze
open Compiler Finset

abbrev Stream (d : ℕ) := ℤ → Kernel d
abbrev Route (d D : ℕ) := Flow d 0 D

def send {d : ℕ} (t : ℕ) (K : Kernel d) : Stream d := atTick t K

variable {d D : ℕ}
variable {I O J U V : Stream d}

theorem send_add (t : ℕ) (K L : Kernel d) : send t (K+L) = send t K + send t L := by
  funext u
  simp only [send, atTick, Pi.add_apply]
  split <;> simp

theorem send_smul (t : ℕ) (c : ℝ) (K : Kernel d) : send t (c • K) = c • send t K := by
  funext u
  simp only [send, atTick, Pi.smul_apply]
  split <;> simp

theorem route_refl (D : ℕ) (I : Stream d) : Route d D I I := by
  refine ⟨0,0,fun _ => Step.zero,?_,fun _ _ => rfl,fun _ _ => rfl⟩
  intro t
  simp

theorem route_step {K L : Kernel d} (h : Step K L) {t : ℕ} (ht : t < D) :
    Route d D (send t K) (send (t+1) L) := by
  refine ⟨send t K, send (t+1) L, ?_, fun _ => rfl, ?_, ?_⟩
  · intro u
    simpa only [send, atTick, Nat.cast_add, Nat.cast_one, add_left_inj] using h.atTick t u
  · intro u hu
    exact ite_eq_right (by omega)
  · intro u hu
    exact ite_eq_right (by omega)

theorem route_chain (f : Route d D I J) (g : Route d D J O) : Route d D I O := by
  simpa only [min_self,max_self] using f.trans g

theorem route_pad (f : Route d D I O) (K : Stream d) : Route d D (I+K) (O+K) :=
  f.add (route_refl D K)

theorem route_adjust (f : Route d D I O) (h : I-O = U-V) : Route d D U V :=
  f.change fun t => congrFun h t

/-- Input i plus arriving surplus is split into the required emission
and next surplus. The operation sending just the latter advances time. -/
theorem route_line {n : ℕ} (X Y C : ℕ → Stream d)
    (h : ∀ i < n, Route d D (X i + C i) (Y i + C (i+1))) :
    Route d D ((∑ i ∈ range n, X i) + C 0) ((∑ i ∈ range n, Y i) + C n) := by
  induction n with
  | zero => simp; exact route_refl _ _
  | succ n ih =>
    have hl := (ih (fun _ hi => h _ (by omega))).add (h n (by omega))
    apply route_adjust hl
    rw [sum_range_succ, sum_range_succ]
    abel

theorem route_line_zero {n : ℕ} (X Y C : ℕ → Stream d)
    (h0 : C 0 = 0) (hn : C n = 0)
    (h : ∀ i < n, Route d D (X i + C i) (Y i + C (i+1))) :
    Route d D (∑ i ∈ range n, X i) (∑ i ∈ range n, Y i) := by
  simpa only [h0,hn,add_zero] using route_line X Y C h

/-- Every internal horizontal and vertical edge occurs once on each side. -/
theorem route_triangle {m : ℕ} (X Y : ℕ → ℕ → Stream d)
    (h : ∀ i < m, ∀ t ≤ i, Route d D (X i t + Y i t) (X i (t+1) + Y (i+1) t))
    (hx : ∀ i < m, X i (i+1) = 0) (hy : ∀ i < m, Y i i = 0) :
    Route d D (∑ i ∈ range m, X i 0) (∑ i ∈ range m, Y m i) := by
  induction m with
  | zero => simp; exact route_refl _ _
  | succ m ih =>
    have hl := ih (fun _ hi => h _ (by omega)) (fun _ hi => hx _ (by omega))
      (fun _ hi => hy _ (by omega))
    have hr := route_line (n := m+1) (Y m) (Y (m+1)) (X m)
      (fun i hi => route_adjust (h m (by omega) i (by omega)) (by abel))
    rw [sum_range_succ (Y m), hy m (by omega), hx m (by omega), add_zero, add_zero] at hr
    rw [sum_range_succ]
    exact route_chain (route_pad hl (X m 0)) hr

def spread (n : ℕ) (p : Profile) (K : ℕ → Stream d) : Stream d :=
  ∑ i ∈ range n, p i • K i

theorem spread_pad {p : Profile} {n m : ℕ} (K : ℕ → Stream d) (h : n ≤ m) :
    spread m (pad p n) K = spread n p K := by
  unfold spread
  rw [← sum_subset (range_mono h) _]
  · exact sum_congr rfl (fun i hi => by rw [pad,ite_eq_left (mem_range.mp hi)])
  · intro i _ hi
    rw [pad, ite_eq_right (by simpa using hi), zero_smul]

theorem route_supply {m : ℕ} {p q : Profile} (h : Supply (m+1) p q)
    (K : ℕ → Stream d)
    (hs : ∀ i < m, ∀ r : ℝ, 0 ≤ r → Route d D (r • K i) (r • K (i+1))) :
    Route d D (spread (m+1) p K) (spread (m+1) q K) := by
  obtain ⟨c,h₀,h₁,hc,hsplit⟩ := h
  apply route_line_zero (n := m+1) (fun i => p i • K i) (fun i => q i • K i)
    (fun i => c i • K i) (by simp [h₀]) (by simp [h₁])
  intro i hi
  rw [← add_smul, hsplit i hi, add_smul]
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with e|e
  · subst i; simp only [h₁, zero_smul]; exact route_refl _ _
  exact (route_refl _ _).add (hs i e _ (hc _ hi))

end Transpose.Freeze
