module

public import Transpose.Freeze.Join
public import Transpose.Freeze.Carry

@[expose] public section

/-! A finite schedule certificate. Width 2000(u+1) suffices; the two
last widths are 2000 and 1000. No limiting order tests enter the schedule. -/
noncomputable section
open Finset
namespace Transpose.Freeze

def atZero : Profile := fun i => if i = 0 then 1 else 0

/-- A schedule starts at the support of the previous exit law. Each
constructor records the exact upward carry, an ideal signed sweep with
proved quantitative hypotheses, and the resulting next profile.
The parameter q counts parent height gained between the zero-height
origins of the first and last boundaries. -/
inductive Schedule (d : ℕ) :
    (m : ℕ) → History d m → Profile → ℕ → History d 0 → Prop where
  | finish (T : History d 0) : Schedule d 0 T atZero 0 T
  | step {m k n q : ℕ} {P : History d m} {T : History d 0} {p : Profile}
      (W : Sweep m) (hm : 1000 ≤ m) (hd : m < d) (hk : 3*k ≤ 2*m)
      (hw : W.Ready n) (hl : n ≤ k+1) (hp : Law (m+1) p)
      (hs : Supply (m+1) p (W.inlet n P.available P.share))
      (next : Schedule d k (P.push hd hk) (W.outlet n P.available P.share) q T) :
      Schedule d m P p (m + q) T

def History.boxes {d m : ℕ} (P : History d m) := ∑ i ∈ range P.n, P.h i

theorem History.push_boxes {d m k : ℕ} (P : History d m) (hd : m < d) (hk : 3*k ≤ 2*m) :
    (P.push hd hk).boxes = P.boxes + m := by
  unfold boxes
  rw [show (P.push hd hk).n = P.n+1 by rfl, sum_range_succ']
  rfl

theorem Schedule.boxes {d m q : ℕ} {P : History d m} {p : Profile} {T : History d 0}
    (s : Schedule d m P p q T) : T.boxes = P.boxes + q := by
  induction s with
  | finish => simp
  | step _ _ _ _ _ _ _ _ _ ih => rw [ih, History.push_boxes, Nat.add_assoc]

theorem Schedule.terminal_height {d m q : ℕ} {P : History d m} {p : Profile} {T : History d 0}
    (s : Schedule d m P p q T) (hp : ∀ i < P.n, 1000 ≤ P.h i) :
    ∀ i < T.n, 1000 ≤ T.h i := by
  induction s with
  | finish => exact hp
  | step _ hm _ _ _ _ _ _ _ ih =>
    apply ih
    intro i hi
    cases i with
    | zero => exact hm
    | succ i => exact hp i (Nat.lt_of_succ_lt_succ hi)

def width (j : ℕ) : ℕ := 2000 * 2^j + 2000
def shortCost (j : ℕ) : ℕ := 2000 * 2^(j+1) + 2000 * j + 3000

theorem shortCost_step (j : ℕ) :
    shortCost (j+1) = width (j+1) + shortCost j := by
  unfold shortCost width
  rw [pow_succ _ (j+1)]
  omega

theorem width_min (j : ℕ) : 1000 ≤ width j :=
  (show 1000 ≤ 2000 by norm_num).trans (Nat.le_add_left _ _)

theorem width_large (j : ℕ) : 200 * (2^j + 1) ≤ width j := by unfold width; omega

theorem width_ratio (j : ℕ) : 3 * width j ≤ 2 * width (j+1) := by
  have h : 0 < (2:ℕ)^j := by positivity
  unfold width
  rw [pow_succ]
  omega

theorem short_bound (j : ℕ) : shortCost j ≤ 8000 * 2^j := by
  have hj : j < 2^j := Nat.lt_two_pow_self
  rw [shortCost, pow_succ]
  omega

theorem short_linear {d j : ℕ} (h : 2*width j ≤ d) : shortCost j ≤ 2*d := by
  have := short_bound j
  unfold width at h
  omega

/-- Complete the last ordinary atom, the mixed bridge, and the pure exit. -/
theorem last_three {d : ℕ} (P : History d 4000) (hd : 4000 < d)
    {p : Profile} (hp : Law (4000+1) p)
    (hs : Supply (4000+1) p ((Atom.sweep 4000 1).inlet 2 P.available P.share)) :
    ∃ T, Schedule d 4000 P p (shortCost 0) T := by
  let B := P.push hd (by norm_num : 3*2000 ≤ 2*4000)
  have hB : 2000 < d := by omega
  let F := B.push hB (by norm_num : 3*1000 ≤ 2*2000)
  have hF : 1000 < d := by omega
  let T := F.push hF (by norm_num : 3*0 ≤ 2*1000)
  have hX := Atom.ready (m := 4000) (u := 1) (by norm_num)
  have hY := Atom.bridge_ready (m := 2000) (by norm_num)
  have hZ := Atom.ready (m := 1000) (u := 0) (by norm_num)
  have hXY := (bridge_meets (m := 4000) (k := 2000) (by norm_num) (by norm_num)).supply
    hX hY P B (by norm_num) (by norm_num) hd hB
  have hYZ := (terminal_meets (m := 2000) (k := 1000) (by norm_num) (by norm_num)).supply
    hY hZ B F (by norm_num) (by norm_num) hB hF
  refine ⟨T, ?_⟩
  change Schedule d 4000 P p (4000 + (2000 + (1000 + 0))) T
  refine Schedule.step (k := 2000) (Atom.sweep 4000 1) (by norm_num) hd (by norm_num)
    hX (by norm_num) hp hs ?_
  refine Schedule.step (k := 1000) (Atom.bridge 2000) (by norm_num) hB (by norm_num)
    hY (by norm_num) ((hX.stage P (by norm_num) hd).outlet_law (by norm_num)) hXY ?_
  refine Schedule.step (k := 0) (Atom.sweep 1000 0) (by norm_num) hF (by norm_num)
    hZ (by norm_num) ((hY.stage B (by norm_num) hB).outlet_law (by norm_num)) hYZ ?_
  rw [terminal_exact _ (by norm_num) hF]
  exact Schedule.finish T

theorem dyadic {d j : ℕ} (P : History d (width j)) (hd : width j < d)
    {p : Profile} (hp : Law (width j + 1) p)
    (hs : Supply (width j + 1) p
      ((Atom.sweep (width j) (2^j)).inlet (2^j+1) P.available P.share)) :
    ∃ T, Schedule d (width j) P p (shortCost j) T := by
  induction j generalizing p with
  | zero => exact last_three P hd hp hs
  | succ j ih =>
    have hr := width_ratio j
    have hw : width j < d := by omega
    let B := P.push hd hr
    have hX := Atom.ready (width_large (j+1))
    have hY := Atom.ready (width_large j)
    have he : (2:ℕ)^(j+1) = 2*2^j := by rw [pow_succ, mul_comm]
    have ha : Meets (Atom.sweep (width (j+1)) (2^(j+1)))
        (Atom.sweep (width j) (2^j)) (2^(j+1)+1) := by
      rw [he]
      exact dyadic_meets (by positivity) (by rw [← he]; exact width_large _)
        (width_large j) (width_min j)
    have hXY := ha.supply hX hY P B (width_min _) (width_min _) hd hw
    have hL := (hX.stage P (width_min _) hd).outlet_law ha.1
    obtain ⟨T, hn⟩ := ih B hw hL hXY
    rw [shortCost_step]
    exact ⟨T, Schedule.step _ (width_min _) hd hr hX ha.1 hp hs hn⟩

/-- The full-size output may have any normalized weights on heights
0,...,2^j. No numerical details of the preceding ascent are required. -/
theorem schedule {d j : ℕ} (hd : 2*width j ≤ d) {p : Profile} (hp : Law (2^j+1) p) :
    ∃ T : History d 0,
      Schedule d (width j) (History.empty d (width j)) (pad p (2^j+1)) (shortCost j) T ∧
      T.boxes = shortCost j ∧ (∀ i < T.n, 1000 ≤ T.h i) ∧ T.boxes ≤ 2*d := by
  have h1 := width_min j
  have h2 := width_large j
  have h3 : width j < d := by omega
  have hs := entrance_support h1 h3 h2 p hp
  have hl := hp.clip (show 2^j + 1 ≤ width j + 1 by omega)
  obtain ⟨T, ht⟩ := dyadic _ h3 hl hs
  have e : T.boxes = shortCost j := by simpa [History.boxes, History.empty] using ht.boxes
  exact ⟨T, ht, e, ht.terminal_height (by simp [History.empty]), e.le.trans (short_linear hd)⟩

end Transpose.Freeze
