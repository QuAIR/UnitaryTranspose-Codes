module

public import Transpose.Scalar.Polynomials

@[expose] public section

/-! Closed rectangular checks for the probe location (first range). -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace Transpose.Robin.Large.Box

theorem edge0 {a r : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/2)
    (hr : 0 ≤ r) (ht : r ≤ 1) :
    0 < gap a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 1/2+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1+1/1000000 by linarith)
  simp only [gap]
  field_simp
  ring_nf
  positivity

end Transpose.Robin.Large.Box
