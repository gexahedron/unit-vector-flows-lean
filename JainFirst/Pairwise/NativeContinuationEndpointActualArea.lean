module

public import JainFirst.Pairwise.NativeContinuationEndpointActualChainArea
public import JainFirst.Pairwise.NativeContinuationEndpointActualChainApplication
public import JainFirst.Pairwise.NativeContinuationEndpointActualWindowArea

/-!
# Actual endpoint corrections to the original finite strip and collar

The area of the same three-piece smooth chain differs from the original
physical strip plus its actual added collar by exactly the difference of
the two attached cap areas. Both applications below retain the original
caps, charts, clocks and exhausting cut sequences.

This comparison is about the literal smooth chain. It does not assert
invariance under changing cuts or identify a whole-strip relative class.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer GraphTrace NativeContinuationBoundaryCollar NativeContinuationEndpointChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))
local notation "σ" => NativeCylindricalEdgeFirst.edgeForm ι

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

/-- Area of the same original physical strip rectangle and its actual
added lower band, before the common square reparametrization. -/
def actualStripAndCollarArea (clock : ChordInterval → ℝ)
    (u : ContinuationStrip K lower upper input output) (a b : ℝ) : ℝ :=
  (∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1,
    stripSymplecticAreaDensity (σ) (stripMap u.map) z) +
  fullArea (sphereProductForm ι) W.outgoingProfile W.incomingProfile
    (fun s ↦ clock (stripParameter s)) (fun s ↦ stripMap u.map (s, 0)) a b

/-- Exact correction for the one-way comparison's retained capped window. -/
theorem FullProductEndpointCaps.chain_area_correction
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower (movingProfile W forward c) L)
    (hUpper : ∀ c, upper c = U) (hSewn : caps.SewnReadbacks W) (k : ℕ) :
    (integrationIntCochain (σ).val).hom
        (caps.cappedWindow W hLower hUpper hSewn k).ambientChain -
      actualStripAndCollarArea W (movingBoundaryClock forward) u
        (caps.negativeCut k) (caps.positiveCut k) =
      caps.negativeSewnArea W k - caps.positiveSewnArea W k := by
  have hw : (∫ z in unitSquare, planeAreaDensity (σ).val
      (actualSewnWindow W (movingBoundaryClock forward) u
        (caps.negativeCut k) (caps.positiveCut k)) z) =
      actualStripAndCollarArea W (movingBoundaryClock forward) u
        (caps.negativeCut k) (caps.positiveCut k) :=
    integral_nativeArea_actualSewnWindow W
      (contDiff_movingBoundaryClock_stripParameter forward) u L hLower
      (caps.cuts k).2.2
  rw [← hw]
  exact SmoothCappedWindow.integrationIntCochain_ambientChain_sub_window
    (caps.cappedWindow W hLower hUpper hSewn k) (σ)

/-- A bound for those same two cap areas bounds the actual correction to
the original physical strip and its band. -/
theorem FullProductEndpointCaps.abs_chain_area_correction_lt
    (caps : FullProductEndpointCaps W forward u L U ψminus ψplus)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower (movingProfile W forward c) L)
    (hUpper : ∀ c, upper c = U) (hSewn : caps.SewnReadbacks W) (k : ℕ) {η : ℝ}
    (hCaps : |caps.negativeSewnArea W k| + |caps.positiveSewnArea W k| < η) :
    |(integrationIntCochain (σ).val).hom
        (caps.cappedWindow W hLower hUpper hSewn k).ambientChain -
      actualStripAndCollarArea W (movingBoundaryClock forward) u
        (caps.negativeCut k) (caps.positiveCut k)| < η := by
  rw [caps.chain_area_correction W hLower hUpper hSewn k]
  exact lt_of_le_of_lt (abs_sub _ _) hCaps

variable {clock : ChordInterval → ℝ} {cutMinus cutPlus : ℝ}

/-- Exact correction for the literal same-end relative family. Its
physical clock may vary; both cap end clocks remain the starting clock. -/
theorem SameEndFullProductEndpointCaps.chain_area_correction
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      (fun r ↦ clock (stripParameter r)) cutMinus cutPlus)
    (hPhysicalClock : ContDiff ℝ ∞ (fun r : ℝ ↦ clock (stripParameter r)))
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (hUpper : ∀ c, upper c = U) (hSewn : caps.SewnReadbacks W) (k : ℕ) :
    (integrationIntCochain (σ).val).hom
        (caps.cappedWindow W hPhysicalClock hLower hUpper hSewn k).ambientChain -
      actualStripAndCollarArea W clock u (caps.negativeCut k) (caps.positiveCut k) =
      caps.negativeSewnArea W k - caps.positiveSewnArea W k := by
  have hw : (∫ z in unitSquare, planeAreaDensity (σ).val
      (actualSewnWindow W clock u (caps.negativeCut k) (caps.positiveCut k)) z) =
      actualStripAndCollarArea W clock u (caps.negativeCut k) (caps.positiveCut k) :=
    integral_nativeArea_actualSewnWindow W hPhysicalClock u L hLower (caps.cuts k).2.2
  rw [← hw]
  exact SmoothCappedWindow.integrationIntCochain_ambientChain_sub_window
    (caps.cappedWindow W hPhysicalClock hLower hUpper hSewn k) (σ)

/-- The exact relative chain correction is controlled by its two actual
cap areas, with the original physical clock and original cut locations. -/
theorem SameEndFullProductEndpointCaps.abs_chain_area_correction_lt
    (caps : SameEndFullProductEndpointCaps W forward u L U ψminus ψplus
      (fun r ↦ clock (stripParameter r)) cutMinus cutPlus)
    (hPhysicalClock : ContDiff ℝ ∞ (fun r : ℝ ↦ clock (stripParameter r)))
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (hUpper : ∀ c, upper c = U) (hSewn : caps.SewnReadbacks W) (k : ℕ) {η : ℝ}
    (hCaps : |caps.negativeSewnArea W k| + |caps.positiveSewnArea W k| < η) :
    |(integrationIntCochain (σ).val).hom
        (caps.cappedWindow W hPhysicalClock hLower hUpper hSewn k).ambientChain -
      actualStripAndCollarArea W clock u (caps.negativeCut k) (caps.positiveCut k)| < η := by
  rw [caps.chain_area_correction W hPhysicalClock hLower hUpper hSewn k]
  exact lt_of_le_of_lt (abs_sub _ _) hCaps

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
