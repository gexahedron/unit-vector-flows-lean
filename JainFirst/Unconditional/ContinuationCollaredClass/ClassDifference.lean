module

public import JainFirst.Unconditional.ContinuationCollaredClass.ClassIdentification

/-!
# The original same-end class difference used in the paper

The two original cap records can use different late cuts.  After one
common index threshold their signed difference equals the difference of
the two original unflattened collared strips.  The endpoint correction
chains cancel because both complete ordered ends are the same.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer GraphTrace Unconditional.ContinuationCollaredClass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

variable {forward : Bool} {K K' : ContinuationData (NativeCylindricalEdgeFirst.edgeForm ι)}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {u : ContinuationStrip K lower upper input output}
  {v : ContinuationStrip K' lower upper input output}
  {L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere))}
  {U : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {n : ℕ} {ψminus ψplus : PartialDiffeomorph
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    𝓘(ℝ, BoundaryCoordinates n)
    (CobordismFixedBoundaryAmbient (ι → UnitSphere)) (BoundaryCoordinates n) ∞}

/-- The literal capped-window difference represents the original
collared-strip difference, at independent late cuts of the same cap records.
The two interior continuation data can vary independently. -/
theorem FullProductEndpointCaps.eventually_class_difference_eq_original
    (capsU : FullProductEndpointCaps W forward u L U ψminus ψplus)
    (capsV : FullProductEndpointCaps W forward v L U ψminus ψplus)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower (movingProfile W forward c) L)
    (hUpper : ∀ c, upper c = U)
    (hSewnU : capsU.SewnReadbacks W) (hSewnV : capsV.SewnReadbacks W)
    (Gminus : CenteredBoundaryGeometry ψminus (output chordStart)
      (lower chordStart) (upper chordStart))
    (Gplus : CenteredBoundaryGeometry ψplus (input chordStart)
      (lower chordFinish) (upper chordFinish))
    (hendMinus : ∀ t, output t = output chordStart)
    (hendPlus : ∀ t, input t = input chordStart) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      (capsU.cappedWindow W hLower hUpper hSewnU j).polygonClass -
          (capsV.cappedWindow W hLower hUpper hSewnV k).polygonClass =
        actualCollaredClass W (continuous_movingBoundaryClock forward) u L U hLower hUpper -
          actualCollaredClass W (continuous_movingBoundaryClock forward) v L U hLower hUpper := by
  obtain ⟨Nu, hu⟩ := capsU.eventually_cappedWindow_class_eq_whole W hLower hUpper hSewnU
    Gminus Gplus hendMinus hendPlus
  obtain ⟨Nv, hv⟩ := capsV.eventually_cappedWindow_class_eq_whole W hLower hUpper hSewnV
    Gminus Gplus hendMinus hendPlus
  refine ⟨max Nu Nv, fun j hj k hk ↦ ?_⟩
  rw [hu j ((le_max_left Nu Nv).trans hj), hv k ((le_max_right Nu Nv).trans hk)]
  exact actualSewnWholeClass_sub_eq_original_of_endClocks W
    (continuous_movingBoundaryClock forward) u L U hLower hUpper
    (continuous_movingBoundaryClock forward) v hLower hUpper rfl rfl

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
