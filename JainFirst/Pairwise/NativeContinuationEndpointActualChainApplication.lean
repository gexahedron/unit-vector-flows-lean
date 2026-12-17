module

public import JainFirst.Pairwise.NativeContinuationEndpointActualChain
public import JainFirst.Pairwise.NativeContinuationEndpointActualCaps
import all JainFirst.Floer.StripClassCore

/-!
# Actual cap-window chains at the retained continuation cuts

Both constructors below use the literal selected raw caps and the same
smooth finite window of the actual collared strip. No cap, solution,
clock, chart or cut sequence is selected anew. The previous chain theorem
therefore applies to these physical maps, with their full original ends.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer GraphTrace NativeContinuationEndpointChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))

variable {forward : Bool} {K : ContinuationData (NativeCylindricalEdgeFirst.edgeForm ι)}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {u : ContinuationStrip K lower upper input output}
  {L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere))}
  {U : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {n : ℕ} {ψminus ψplus : PartialDiffeomorph
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    𝓘(ℝ, BoundaryCoordinates n)
    (CobordismFixedBoundaryAmbient (ι → UnitSphere)) (BoundaryCoordinates n) ∞}

/-- The one-way comparison's actual smooth three-piece chain, on the
original caps and cuts. Its labels are the original fixed branes. -/
def FullProductEndpointCaps.cappedWindow
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower (movingProfile W forward c) L)
    (hUpper : ∀ c, upper c = U) (hSewn : caps.SewnReadbacks W) (k : ℕ) :
    SmoothCappedWindow I (stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U) where
  negative := endpointSewnCap W (movingBoundaryClock forward chordStart)
    (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k))
  window := actualSewnWindow W (movingBoundaryClock forward) u
    (caps.negativeCut k) (caps.positiveCut k)
  positive := endpointSewnCap W (movingBoundaryClock forward chordFinish)
    (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k))
  negative_smooth := (hSewn.1 k).smooth
  window_smooth := contMDiff_actualSewnWindow W
    (contDiff_movingBoundaryClock_stripParameter forward) u _ _
  positive_smooth := (hSewn.2 k).smooth
  negative_lower := (hSewn.1 k).lower
  negative_upper := (hSewn.1 k).upper
  window_lower := actualSewnWindow_lower_mem W (movingBoundaryClock forward) u L hLower _ _
  window_upper := by
    intro r
    have h := actualSewnWindow_upper_mem W (movingBoundaryClock forward) u
      (caps.negativeCut k) (caps.positiveCut k) r
    simpa only [hUpper, stripLabels] using h
  positive_lower := (hSewn.2 k).lower
  positive_upper := (hSewn.2 k).upper
  left_seam := (caps.actual_window_seams W hSewn k).1
  right_seam := (caps.actual_window_seams W hSewn k).2

/-- The cap centres of that same chain read the complete actual chosen
collar ends, using the same transverse parameter as its finite window. -/
theorem FullProductEndpointCaps.cappedWindow_centres
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower (movingProfile W forward c) L)
    (hUpper : ∀ c, upper c = U) (hSewn : caps.SewnReadbacks W) (k : ℕ) :
    (∀ t, (caps.cappedWindow W hLower hUpper hSewn k).negative (0, t) =
      actualCollaredSquare W (continuous_movingBoundaryClock forward) u L hLower
        (chordStart, chordParameter (endpointSewnParameter t))) ∧
    (∀ t, (caps.cappedWindow W hLower hUpper hSewn k).positive (0, t) =
      actualCollaredSquare W (continuous_movingBoundaryClock forward) u L hLower
        (chordFinish, chordParameter (endpointSewnParameter t))) := by
  have h := caps.actual_sewn_readbacks W hLower hSewn
  exact ⟨(h.negative k).centre, (h.positive k).centre⟩

variable {clock : ChordInterval → ℝ} {cutMinus cutPlus : ℝ}

/-- The relative family's same-end caps and the literal common finite
window give the required smooth three-piece chain at every retained cut. -/
def SameEndFullProductEndpointCaps.cappedWindow
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      (fun r ↦ clock (stripParameter r)) cutMinus cutPlus)
    (hPhysicalClock : ContDiff ℝ ∞ (fun r : ℝ ↦ clock (stripParameter r)))
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (hUpper : ∀ c, upper c = U) (hSewn : caps.SewnReadbacks W) (k : ℕ) :
    SmoothCappedWindow I (stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U) where
  negative := endpointSewnCap W (movingBoundaryClock forward chordStart)
    (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k))
  window := actualSewnWindow W clock u (caps.negativeCut k) (caps.positiveCut k)
  positive := endpointSewnCap W (movingBoundaryClock forward chordStart)
    (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k))
  negative_smooth := (hSewn.1 k).smooth
  window_smooth := contMDiff_actualSewnWindow W hPhysicalClock u _ _
  positive_smooth := (hSewn.2 k).smooth
  negative_lower := (hSewn.1 k).lower
  negative_upper := (hSewn.1 k).upper
  window_lower := actualSewnWindow_lower_mem W clock u L hLower _ _
  window_upper := by
    intro r
    have h := actualSewnWindow_upper_mem W clock u (caps.negativeCut k) (caps.positiveCut k) r
    simpa only [hUpper, stripLabels] using h
  positive_lower := (hSewn.2 k).lower
  positive_upper := (hSewn.2 k).upper
  left_seam := (caps.actual_window_seams W hSewn k).1
  right_seam := (caps.actual_window_seams W hSewn k).2

/-- The relative chain retains the complete two endpoint paths of the
same original collar. Neither path is assumed constant after sewing. -/
theorem SameEndFullProductEndpointCaps.cappedWindow_centres
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      (fun r ↦ clock (stripParameter r)) cutMinus cutPlus)
    (hclock : Continuous clock)
    (hPhysicalClock : ContDiff ℝ ∞ (fun r : ℝ ↦ clock (stripParameter r)))
    (hStart : clock chordStart = movingBoundaryClock forward chordStart)
    (hFinish : clock chordFinish = movingBoundaryClock forward chordStart)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (hUpper : ∀ c, upper c = U) (hSewn : caps.SewnReadbacks W) (k : ℕ) :
    (∀ t, (caps.cappedWindow W hPhysicalClock hLower hUpper hSewn k).negative (0, t) =
      actualCollaredSquare W hclock u L hLower
        (chordStart, chordParameter (endpointSewnParameter t))) ∧
    (∀ t, (caps.cappedWindow W hPhysicalClock hLower hUpper hSewn k).positive (0, t) =
      actualCollaredSquare W hclock u L hLower
        (chordFinish, chordParameter (endpointSewnParameter t))) := by
  have h := caps.actual_sewn_readbacks W hclock hStart hFinish hLower hSewn
  exact ⟨(h.negative k).centre, (h.positive k).centre⟩

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
