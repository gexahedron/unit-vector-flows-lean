module

public import JainFirst.Pairwise.CobordismFixedBoundaryUpperGraphClearWindow

/-! The selected perturbation rectangle need not avoid the entire cylindrical
exterior. It does avoid one open planar neighborhood of the entire lower graph
and forbidden side, including at the boundary times. -/

public noncomputable section

open Set Manifold TauCeti
open scoped Manifold Topology

namespace JainFirst.Pairwise

set_option autoImplicit false

/-- An open band extending from the forbidden side up to a fixed positive
distance above the incoming lower graph. -/
def cobordismFixedBoundary_incomingFrozenPlanar (σ : ℝ → ℝ) (B H : ℝ) : Set ℂ :=
  {z | z.im < σ z.re + (H - B) / 2}

theorem isOpen_cobordismFixedBoundary_incomingFrozenPlanar
    {σ : ℝ → ℝ} (hσ : Continuous σ) (B H : ℝ) :
    IsOpen (cobordismFixedBoundary_incomingFrozenPlanar σ B H) :=
  isOpen_lt Complex.continuous_im
    ((hσ.comp Complex.continuous_re).add continuous_const)

theorem mem_cobordismFixedBoundary_incomingFrozenPlanar_of_le
    {σ : ℝ → ℝ} {B H : ℝ} (hBH : B < H) {z : ℂ} (hz : z.im ≤ σ z.re) :
    z ∈ cobordismFixedBoundary_incomingFrozenPlanar σ B H := by
  change z.im < σ z.re + (H - B) / 2
  linarith

/-- The selected support misses the entire open band, not just its lower
boundary. All the remaining sphere factors and real times are arbitrary. -/
theorem cobordismFixedBoundary_upperGraphClearWindow_avoids_frozenPlanar
    {N : Type} [TopologicalSpace N] {C B H a : ℝ} {σ : ℝ → ℝ}
    (hFlat : ∀ x ≥ -C - 1, σ x = -H)
    {q : ℝ × CobordismFixedBoundaryAmbient N}
    (hq : q.2.1.1 ∈ cobordismFixedBoundary_incomingFrozenPlanar σ B H) :
    q ∉ closure (cobordismFixedBoundary_upperGraphClearWindow N C B H a) := by
  intro hc
  obtain ⟨_,_,hRe,hIm⟩ :=
    closure_cobordismFixedBoundary_upperGraphClearWindow_le C B H a hc
  change q.2.1.1.im < σ q.2.1.1.re + (H - B) / 2 at hq
  have hx : -C - 1 ≤ q.2.1.1.re := by linarith [(abs_le.mp hRe).1]
  rw [hFlat _ hx] at hq
  linarith [(abs_le.mp hIm).1]

end JainFirst.Pairwise
