module

public import JainFirst.Pairwise.NativeContinuationEndpointActualSewing
public import JainFirst.Pairwise.NativeContinuationEndpointSewnSelected
public import JainFirst.Pairwise.NativeContinuationEndpointRelativeSewn
public import JainFirst.Pairwise.NativeContinuationBoundaryCollarRelative

/-!
# Attach the same endpoint caps to the actual collared continuation square

The cap maps and cut sequences below are the original selected ones. Their
two vertical paths are identified with the literal added-band square, and
both attaching paths agree with the globally smooth common finite window.
The area results continue to concern those identical maps. No independent
gauge pullback is substituted for the added-band collar.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer GraphTrace NativeContinuationBoundaryCollar

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

section ActualGeometry

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {D : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (ι → UnitSphere))}

/-- Rewrite the original sewn paths as the exact full slice and endpoint
of the same actual collar. Both sides retain the cap's same flattening. -/
theorem sewnEndpointCapAtPaths_actualCollaredSquare
    {clock : ChordInterval → ℝ} (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    {cap : Point → M} {U : Set M} (e : ChordInterval) (a : ℝ)
    (hcap : SewnEndpointCapAtPaths cap
      (endpointSewnPath W (clock e) (fun t ↦ u.map (e, chordParameter t)))
      (endpointSewnPath W (clock (stripParameter a)) (fun t ↦ stripMap u.map (a, t)))
      (cobordismFixedBoundaryLower W.outgoingProfile L) U) :
    SewnEndpointCapAtPaths cap
      (fun t ↦ actualCollaredSquare W hclock u L hlower (e, chordParameter t))
      (fun t ↦ actualCollaredSquare W hclock u L hlower
        (stripParameter a, chordParameter t))
      (cobordismFixedBoundaryLower W.outgoingProfile L) U := by
  refine ⟨hcap.smooth, ?_, ?_, hcap.lower, hcap.upper⟩
  · intro t
    rw [actualCollaredSquare_flattened]
    exact hcap.centre t
  · intro t
    rw [actualCollaredSquare_flattened]
    exact hcap.attaching t

/-- A negative sewn cap and the same common finite window meet pointwise
on their complete attaching sides, with no change of transverse parameter. -/
theorem sewnEndpointCapAtPaths_matches_window_left
    (clock : ChordInterval → ℝ) (u : ContinuationStrip D lower upper input output)
    {cap : Point → M} {endPath : ℝ → M} {L₀ L₁ : Set M} (a b : ℝ)
    (hcap : SewnEndpointCapAtPaths cap endPath
      (endpointSewnPath W (clock (stripParameter a)) (fun t ↦ stripMap u.map (a, t)))
      L₀ L₁) (t : ℝ) :
    cap (1, t) = actualSewnWindow W clock u a b (0, t) := by
  rw [actualSewnWindow_left]
  exact hcap.attaching t

/-- The positive cap matches the other side of exactly that same window. -/
theorem sewnEndpointCapAtPaths_matches_window_right
    (clock : ChordInterval → ℝ) (u : ContinuationStrip D lower upper input output)
    {cap : Point → M} {endPath : ℝ → M} {L₀ L₁ : Set M} (a b : ℝ)
    (hcap : SewnEndpointCapAtPaths cap endPath
      (endpointSewnPath W (clock (stripParameter b)) (fun t ↦ stripMap u.map (b, t)))
      L₀ L₁) (t : ℝ) :
    cap (1, t) = actualSewnWindow W clock u a b (1, t) := by
  rw [actualSewnWindow_right]
  exact hcap.attaching t

/-- Exact cap data at both ends of a specified original collared square.
The square and the cap maps are parameters, not independently selected fields. -/
structure ActualSewnCapReadbacks (square : C(Square, M))
    (negativeCut positiveCut : ℕ → ℝ) (negativeCap positiveCap : ℕ → Point → M)
    (L₀ L₁ : Set M) : Prop where
  negative : ∀ k, SewnEndpointCapAtPaths (negativeCap k)
    (fun t ↦ square (chordStart, chordParameter t))
    (fun t ↦ square (stripParameter (negativeCut k), chordParameter t)) L₀ L₁
  positive : ∀ k, SewnEndpointCapAtPaths (positiveCap k)
    (fun t ↦ square (chordFinish, chordParameter t))
    (fun t ↦ square (stripParameter (positiveCut k), chordParameter t)) L₀ L₁

end ActualGeometry

section OriginalCaps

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

/-- The one-way cap maps attach to the actual published collar at every
retained cut, and to its two full sewn endpoints. -/
theorem FullProductEndpointCaps.actual_sewn_readbacks
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower (movingProfile W forward c) L)
    (hSewn : caps.SewnReadbacks W) :
    ActualSewnCapReadbacks
      (actualCollaredSquare W (continuous_movingBoundaryClock forward) u L hLower)
      caps.negativeCut caps.positiveCut
      (fun k ↦ endpointSewnCap W (movingBoundaryClock forward chordStart)
        (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k)))
      (fun k ↦ endpointSewnCap W (movingBoundaryClock forward chordFinish)
        (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k)))
      (cobordismFixedBoundaryLower W.outgoingProfile L) U := by
  constructor
  · intro k
    exact sewnEndpointCapAtPaths_actualCollaredSquare W
      (continuous_movingBoundaryClock forward) u L hLower chordStart
      (caps.negativeCut k) (hSewn.1 k)
  · intro k
    exact sewnEndpointCapAtPaths_actualCollaredSquare W
      (continuous_movingBoundaryClock forward) u L hLower chordFinish
      (caps.positiveCut k) (hSewn.2 k)

/-- Both caps match a single globally smooth finite window in the actual
one-way collar, at their original cuts and common transverse parameter. -/
theorem FullProductEndpointCaps.actual_window_seams
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus)
    (hSewn : caps.SewnReadbacks W) (k : ℕ) :
    (∀ t, endpointSewnCap W (movingBoundaryClock forward chordStart)
      (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k)) (1, t) =
      actualSewnWindow W (movingBoundaryClock forward) u
        (caps.negativeCut k) (caps.positiveCut k) (0, t)) ∧
    (∀ t, endpointSewnCap W (movingBoundaryClock forward chordFinish)
      (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k)) (1, t) =
      actualSewnWindow W (movingBoundaryClock forward) u
        (caps.negativeCut k) (caps.positiveCut k) (1, t)) :=
  ⟨sewnEndpointCapAtPaths_matches_window_left W (movingBoundaryClock forward) u
      (caps.negativeCut k) (caps.positiveCut k) (hSewn.1 k),
    sewnEndpointCapAtPaths_matches_window_right W (movingBoundaryClock forward) u
      (caps.negativeCut k) (caps.positiveCut k) (hSewn.2 k)⟩

variable {clock : ChordInterval → ℝ} {cutMinus cutPlus : ℝ}

/-- Same-end caps attach to the actual relative collar when its two
compactified endpoint clocks are the original starting clock. The physical
clock is the literal readout of that same compactified clock. -/
theorem SameEndFullProductEndpointCaps.actual_sewn_readbacks
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      (fun r ↦ clock (stripParameter r)) cutMinus cutPlus)
    (hclock : Continuous clock)
    (hStart : clock chordStart = movingBoundaryClock forward chordStart)
    (hFinish : clock chordFinish = movingBoundaryClock forward chordStart)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (hSewn : caps.SewnReadbacks W) :
    ActualSewnCapReadbacks (actualCollaredSquare W hclock u L hLower)
      caps.negativeCut caps.positiveCut
      (fun k ↦ endpointSewnCap W (movingBoundaryClock forward chordStart)
        (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k)))
      (fun k ↦ endpointSewnCap W (movingBoundaryClock forward chordStart)
        (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k)))
      (cobordismFixedBoundaryLower W.outgoingProfile L) U := by
  constructor
  · intro k
    apply sewnEndpointCapAtPaths_actualCollaredSquare W hclock u L hLower chordStart
      (caps.negativeCut k)
    simpa only [hStart] using hSewn.1 k
  · intro k
    apply sewnEndpointCapAtPaths_actualCollaredSquare W hclock u L hLower chordFinish
      (caps.positiveCut k)
    simpa only [hFinish] using hSewn.2 k

/-- The relative caps also match one actual common finite window, without
changing either original selected comparison datum or either cap. -/
theorem SameEndFullProductEndpointCaps.actual_window_seams
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      (fun r ↦ clock (stripParameter r)) cutMinus cutPlus)
    (hSewn : caps.SewnReadbacks W) (k : ℕ) :
    (∀ t, endpointSewnCap W (movingBoundaryClock forward chordStart)
      (stripChartCap ψminus (stripMap u.map) (caps.negativeCut k)) (1, t) =
      actualSewnWindow W clock u (caps.negativeCut k) (caps.positiveCut k) (0, t)) ∧
    (∀ t, endpointSewnCap W (movingBoundaryClock forward chordStart)
      (stripChartCap ψplus (stripMap u.map) (caps.positiveCut k)) (1, t) =
      actualSewnWindow W clock u (caps.negativeCut k) (caps.positiveCut k) (1, t)) :=
  ⟨sewnEndpointCapAtPaths_matches_window_left W clock u
      (caps.negativeCut k) (caps.positiveCut k) (hSewn.1 k),
    sewnEndpointCapAtPaths_matches_window_right W clock u
      (caps.negativeCut k) (caps.positiveCut k) (hSewn.2 k)⟩

end OriginalCaps

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
