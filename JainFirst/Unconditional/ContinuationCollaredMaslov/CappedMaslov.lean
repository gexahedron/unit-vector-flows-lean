module

public import JainFirst.Unconditional.ContinuationCollaredMaslov.ClosedDifference
public import JainFirst.Unconditional.ContinuationCollaredMaslov.GeometricMaslov
public import JainFirst.Unconditional.ContinuationCollaredClass.ClassDifference
public import JainFirst.Unconditional.ContinuationCollaredClass.RelativeClassDifference

/-!
# Geometric Maslov winding of the same capped and collared difference

The original cap records and endpoint charts remain fixed.  Each pair of
independent sufficiently late cuts represents the actual closed full-product
collared difference.  Its integer is evaluated by the genuine two-label
tangent determinant character.  Equal full end paths cancel the explicit
endpoint corrections before that evaluation is made.
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredMaslov

open Floer _root_.JainFirst.Pairwise Pairwise.GraphTrace Pairwise.NativeCylindricalSelectedComparison
open Unconditional.ContinuationCollaredClass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "Target" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))

section IntrinsicDifference

variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {D D' : ContinuationData form}
  {lower upper lower' upper' : ChordInterval → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {clock clock' : ChordInterval → ℝ}
  (hclock : Continuous clock) (hclock' : Continuous clock')
  (u : ContinuationStrip D lower upper input output)
  (v : ContinuationStrip D' lower' upper' input output)
  (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
  (U : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere)))
  (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
  (hUpper : ∀ c, upper c = U)
  (hLower' : ∀ c, lower' c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock' c)) L)
  (hUpper' : ∀ c, upper' c = U)
  (hStart : clock chordStart = clock' chordStart)
  (hFinish : clock chordFinish = clock' chordFinish)

local notation "Labels" => stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U

/-- The literal original collared difference has both ordinary relative
summands, and the geometric Maslov is their signed full-product sum. -/
theorem exists_actualCollaredDiscMaslovSum
    (C : MixedStageCobordismRelativeSections ι Labels) :
    ∃ (a : DiscClass (M := Target) (cobordismFixedBoundaryLower W.outgoingProfile L))
      (b : DiscClass (M := Target) U),
      actualCollaredClass W hclock u L U hLower hUpper -
          actualCollaredClass W hclock' v L U hLower' hUpper' =
        PolygonClass.disc (X := TopCat.of Target) Labels false a +
          PolygonClass.disc (X := TopCat.of Target) Labels true b ∧
      C.maslov (actualCollaredClosedDifference W hclock hclock' u v L U
        hLower hUpper hLower' hUpper' hStart hFinish) =
          C.discMaslov false a + C.discMaslov true b := by
  exact exists_fullProduct_closed_discMaslovSum Labels C
    (actualCollaredClosedDifference W hclock hclock' u v L U
      hLower hUpper hLower' hUpper' hStart hFinish) (u.map (chordStart, chordStart))

end IntrinsicDifference

section OneWay

variable {forward : Bool}
  {K K' : ContinuationData (NativeCylindricalEdgeFirst.edgeForm ι)}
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

local notation "Labels" => stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U

/-- At independent late cuts of these same two cap records, the actual
capped difference is closed and its native Maslov is the Maslov of the
original unflattened collared difference. -/
theorem cappedWindows_geometricMaslov_eq_original
    (C : MixedStageCobordismRelativeSections ι Labels)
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
      ∃ hclosed : PolygonClass.boundary (X := TopCat.of Target) Labels
          ((capsU.cappedWindow W hLower hUpper hSewnU j).polygonClass -
            (capsV.cappedWindow W hLower hUpper hSewnV k).polygonClass) = 0,
        C.maslov ⟨(capsU.cappedWindow W hLower hUpper hSewnU j).polygonClass -
            (capsV.cappedWindow W hLower hUpper hSewnV k).polygonClass, hclosed⟩ =
          C.maslov (actualCollaredClosedDifference W
            (continuous_movingBoundaryClock forward) (continuous_movingBoundaryClock forward)
            u v L U hLower hUpper hLower hUpper rfl rfl) := by
  obtain ⟨N, hN⟩ := capsU.eventually_class_difference_eq_original W capsV
    hLower hUpper hSewnU hSewnV Gminus Gplus hendMinus hendPlus
  let B := actualCollaredClosedDifference W
    (continuous_movingBoundaryClock forward) (continuous_movingBoundaryClock forward)
    u v L U hLower hUpper hLower hUpper rfl rfl
  refine ⟨N, fun j hj k hk ↦ ?_⟩
  have hB : (capsU.cappedWindow W hLower hUpper hSewnU j).polygonClass -
      (capsV.cappedWindow W hLower hUpper hSewnV k).polygonClass = B.val := hN j hj k hk
  have hclosed : PolygonClass.boundary (X := TopCat.of Target) Labels
      ((capsU.cappedWindow W hLower hUpper hSewnU j).polygonClass -
        (capsV.cappedWindow W hLower hUpper hSewnV k).polygonClass) = 0 := by
    rw [hB]
    exact B.property
  exact ⟨hclosed, congrArg C.maslov (Subtype.ext hB)⟩

end OneWay

section Relative

variable {forward : Bool}
  {K K' : ContinuationData (NativeCylindricalEdgeFirst.edgeForm ι)}
  {lower upper lower' upper' : ChordInterval → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {u : ContinuationStrip K lower upper input output}
  {v : ContinuationStrip K' lower' upper' input output}
  {L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere))}
  {U : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {n : ℕ} {ψminus ψplus : PartialDiffeomorph
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    𝓘(ℝ, BoundaryCoordinates n)
    (CobordismFixedBoundaryAmbient (ι → UnitSphere)) (BoundaryCoordinates n) ∞}
  {clock clock' : ChordInterval → ℝ}
  {cutMinus cutPlus cutMinus' cutPlus' : ℝ}

local notation "Labels" => stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U

/-- The same geometric identification for independently varying interior
data and clocks.  Equality only of their endpoint clock values is used,
and the two physical cut pairs and late cut indices remain independent. -/
theorem relativeCappedWindows_geometricMaslov_eq_original
    (C : MixedStageCobordismRelativeSections ι Labels)
    (capsU : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      (fun r ↦ clock (stripParameter r)) cutMinus cutPlus)
    (capsV : SameEndFullProductEndpointCaps W forward v L U ψminus ψplus
      (fun r ↦ clock' (stripParameter r)) cutMinus' cutPlus')
    (hclock : Continuous clock) (hclock' : Continuous clock')
    (hPhysicalClock : ContDiff ℝ ∞ (fun r : ℝ ↦ clock (stripParameter r)))
    (hPhysicalClock' : ContDiff ℝ ∞ (fun r : ℝ ↦ clock' (stripParameter r)))
    (hStartU : clock chordStart = movingBoundaryClock forward chordStart)
    (hFinishU : clock chordFinish = movingBoundaryClock forward chordStart)
    (hStart : clock chordStart = clock' chordStart)
    (hFinish : clock chordFinish = clock' chordFinish)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (hUpper : ∀ c, upper c = U)
    (hLower' : ∀ c, lower' c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock' c)) L)
    (hUpper' : ∀ c, upper' c = U)
    (hSewnU : capsU.SewnReadbacks W) (hSewnV : capsV.SewnReadbacks W)
    (hNegativeClock : ∀ r ≤ cutMinus,
      clock (stripParameter r) = movingBoundaryClock forward chordStart)
    (hPositiveClock : ∀ r, cutPlus ≤ r →
      clock (stripParameter r) = movingBoundaryClock forward chordStart)
    (hNegativeClock' : ∀ r ≤ cutMinus',
      clock' (stripParameter r) = movingBoundaryClock forward chordStart)
    (hPositiveClock' : ∀ r, cutPlus' ≤ r →
      clock' (stripParameter r) = movingBoundaryClock forward chordStart)
    (Gminus : CenteredBoundaryGeometry ψminus (output chordStart)
      (lower chordStart) (upper chordStart))
    (Gplus : CenteredBoundaryGeometry ψplus (input chordStart)
      (lower chordFinish) (upper chordFinish))
    (hendMinus : ∀ t, output t = output chordStart)
    (hendPlus : ∀ t, input t = input chordStart) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      ∃ hclosed : PolygonClass.boundary (X := TopCat.of Target) Labels
          ((capsU.cappedWindow W hPhysicalClock hLower hUpper hSewnU j).polygonClass -
            (capsV.cappedWindow W hPhysicalClock' hLower' hUpper' hSewnV k).polygonClass) = 0,
        C.maslov ⟨(capsU.cappedWindow W hPhysicalClock hLower hUpper hSewnU j).polygonClass -
            (capsV.cappedWindow W hPhysicalClock' hLower' hUpper' hSewnV k).polygonClass, hclosed⟩ =
          C.maslov (actualCollaredClosedDifference W hclock hclock' u v L U
            hLower hUpper hLower' hUpper' hStart hFinish) := by
  obtain ⟨N, hN⟩ := capsU.eventually_class_difference_eq_original_of_endClocks W capsV
    hclock hclock' hPhysicalClock hPhysicalClock' hStartU hFinishU hStart hFinish
    hLower hUpper hLower' hUpper' hSewnU hSewnV
    hNegativeClock hPositiveClock hNegativeClock' hPositiveClock'
    Gminus Gplus hendMinus hendPlus
  let B := actualCollaredClosedDifference W hclock hclock' u v L U
    hLower hUpper hLower' hUpper' hStart hFinish
  refine ⟨N, fun j hj k hk ↦ ?_⟩
  have hB : (capsU.cappedWindow W hPhysicalClock hLower hUpper hSewnU j).polygonClass -
      (capsV.cappedWindow W hPhysicalClock' hLower' hUpper' hSewnV k).polygonClass = B.val :=
    hN j hj k hk
  have hclosed : PolygonClass.boundary (X := TopCat.of Target) Labels
      ((capsU.cappedWindow W hPhysicalClock hLower hUpper hSewnU j).polygonClass -
        (capsV.cappedWindow W hPhysicalClock' hLower' hUpper' hSewnV k).polygonClass) = 0 := by
    rw [hB]
    exact B.property
  exact ⟨hclosed, congrArg C.maslov (Subtype.ext hB)⟩

end Relative

end JainFirst.Unconditional.ContinuationCollaredMaslov
