module

public import JainFirst.Pairwise.NativeContinuationBoundaryCollarSewing
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces
public import JainFirst.Pairwise.NativeSelectedContinuationSectionGauge
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry

/-!
# Full-product collars at the original selected comparison members

The supplied family, parameter, datum, full endpoint paths and physical strip
are unchanged. Both comparison directions are covered by the same definition.
The collar uses the fixed outgoing graph as its lower reference in both
directions; no new strip equation or Floer solution is asserted for the band.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeContinuationBoundaryCollar

open Floer GraphTrace CylindricalGraphBraneAttachment
  NativeCylindricalSelectedComparison NativeCylindricalReindex
  NativeCylindricalGraph NativeCylindricalOriginalEnds
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {W : NativeCylindricalTestWindow hR} {s : Finset E}
  {axes : Dart E → Vec3}
  {A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {forward : Bool}
  {K : Family G φ edge hRef upper hUpper hR W s axes A forward}
  {b : HilbertParameters}
  {input : HamiltonianChord A
    (movingLowerTrack G edge hRef upper hUpper W axes forward chordFinish)
    (upperBrane edge hR s).support}
  {output : HamiltonianChord A
    (movingLowerTrack G edge hRef upper hUpper W axes forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip (K.family.data b)
    (movingLowerTrack G edge hRef upper hUpper W axes forward)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)

/-- The literal band attached to the supplied selected continuation strip. -/
def selectedCollar (q : ChordInterval × ℝ) :
    CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere) :=
  collar W.outgoingProfile W.incomingProfile (movingBoundaryClock forward)
    (fun c ↦ u.map (c, chordStart)) q

/-- The entire seam is the original physical lower boundary. -/
theorem selectedCollar_one (c : ChordInterval) :
    selectedCollar u (c, 1) = u.map (c, chordStart) := by
  apply collar_one W.outgoingProfile W.incomingProfile (movingBoundaryClock forward)
    (fun d ↦ u.map (d, chordStart))
    (compactSupport edge (originalMovedLower G hRef upper hUpper axes)) c
  exact u.atLower c

/-- The outer side belongs to the exact original fixed outgoing support. -/
theorem selectedCollar_zero_mem (c : ChordInterval) :
    selectedCollar u (c, 0) ∈
      cobordismFixedBoundaryLower W.outgoingProfile
        (compactSupport edge (originalMovedLower G hRef upper hUpper axes)) := by
  apply collar_zero_mem W.outgoingProfile W.incomingProfile (movingBoundaryClock forward)
    (fun d ↦ u.map (d, chordStart))
    (compactSupport edge (originalMovedLower G hRef upper hUpper axes)) c
  exact u.atLower c

/-- The fixed support is the already constructed genuine lower brane. -/
theorem selectedCollar_zero_mem_branes (c : ChordInterval) :
    selectedCollar u (c, 0) ∈
      (lowerBrane G φ edge (originalHeightData hRef upper hUpper axes (∅, false))
        (contDiff_cylindricalTestProfile W.H (W.C + 1))).support := by
  rw [lowerBrane_support]
  exact selectedCollar_zero_mem u c

/-- Every sphere coordinate is retained at every point of the band. -/
theorem selectedCollar_compactFactor (q : ChordInterval × ℝ) :
    ((selectedCollar u q).1.2, (selectedCollar u q).2) =
      ((u.map (q.1, chordStart)).1.2, (u.map (q.1, chordStart)).2) := rfl

/-- The original real planar coordinate is retained as well. -/
theorem selectedCollar_planar_re (q : ChordInterval × ℝ) :
    (selectedCollar u q).1.1.re = (u.map (q.1, chordStart)).1.1.re := rfl

/-- Every intermediate point has its original compact lower label. -/
theorem selectedCollar_mem_lower (c : ChordInterval) (t : ℝ) :
    selectedCollar u (c, t) ∈
      cobordismFixedBoundaryLower
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
          (t * movingBoundaryClock forward c))
        (compactSupport edge (originalMovedLower G hRef upper hUpper axes)) := by
  apply collar_mem_lower
  exact (u.atLower c).2

/-- The negative endpoint of the band is read from the original output path. -/
theorem selectedCollar_chordStart (t : ℝ) :
    selectedCollar u (chordStart, t) =
      ((cobordismFixedPlanarParam
          (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
            (t * (if forward then 0 else 1)))
          (output.val chordStart).1.1.re,
        (output.val chordStart).1.2), (output.val chordStart).2) := by
  simp only [selectedCollar, collar, movingBoundaryClock_chordStart, u.atOutput]

/-- The positive endpoint uses the same original input path. -/
theorem selectedCollar_chordFinish (t : ℝ) :
    selectedCollar u (chordFinish, t) =
      ((cobordismFixedPlanarParam
          (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
            (t * (if forward then 1 else 0)))
          (input.val chordStart).1.1.re,
        (input.val chordStart).1.2), (input.val chordStart).2) := by
  simp only [selectedCollar, collar, movingBoundaryClock_chordFinish, u.atInput]

/-- Continuity holds at the two original compactified ends, not just at finite
strip coordinates. No endpoint paths are replaced by chosen points. -/
theorem continuous_selectedCollar : Continuous (selectedCollar u) :=
  continuous_collar
    (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
    (contDiff_cylindricalTestProfile W.H (-W.C - 2)).continuous
    (continuous_movingBoundaryClock forward)
    (u.map.continuous.comp (continuous_id.prodMk continuous_const))


/-- The selected band is definitionally the generic native collar of this u. -/
theorem selectedCollar_eq_native (q : ChordInterval × ℝ) :
    selectedCollar u q =
      nativeCollar W.outgoingProfile W.incomingProfile
        (movingBoundaryClock forward) u q := rfl

/-- All full-product components of the actual selected band are smooth in
physical coordinates up to each side. This does not assert smoothness of the
adjoined square across its joining seam. -/
theorem contMDiff_selectedCollar :
    ContMDiff 𝓘(ℝ, ℝ × ℝ)
      (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod
        (sphereProductModel (RemainingDart edge))) ∞
      (fun q : ℝ × ℝ ↦ selectedCollar u (stripParameter q.1, q.2)) := by
  have heq : (fun q : ℝ × ℝ ↦ selectedCollar u (stripParameter q.1, q.2)) =
      physicalCollar W.outgoingProfile W.incomingProfile (movingBoundaryClock forward) u := by
    funext q
    exact (physicalCollar_eq_native W.outgoingProfile W.incomingProfile
      (movingBoundaryClock forward) u q).symm
  rw [heq]
  exact contMDiff_physicalCollar
    (contDiff_cylindricalTestProfile W.H (W.C + 1))
    (contDiff_cylindricalTestProfile W.H (-W.C - 2))
    (contDiff_movingBoundaryClock_stripParameter forward) u


/-- Adjoin this literal band to the entire original selected strip. The
result has the original fixed lower brane, the unchanged upper brane,
and both complete original end paths on its original half. -/
theorem exists_selectedCollaredSquare :
    ∃ v : C(ChordInterval × ChordInterval,
        CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)),
      (∀ d, v (d, chordStart) ∈
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper axes (∅, false))
          (contDiff_cylindricalTestProfile W.H (W.C + 1))).support) ∧
      (∀ d, v (d, chordFinish) ∈ (upperBrane edge hR s).support) ∧
      (∀ d t, v (d, upperHalf t) = u.map (d, t)) ∧
      (∀ d t, v (d, lowerHalf t) = selectedCollar u (d, (t : ℝ))) ∧
      (∀ t, v (chordStart, upperHalf t) = output.val t) ∧
      (∀ t, v (chordFinish, upperHalf t) = input.val t) := by
  obtain ⟨v, hLower, hUpper, hOriginal, hCollar, hOutput, hInput⟩ :=
    exists_nativeCollaredSquare
      (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)).continuous
      (continuous_movingBoundaryClock forward) u
      (compactSupport edge (originalMovedLower G hRef upper hUpper axes))
      (fun _ ↦ rfl)
  refine ⟨v, ?_, hUpper, hOriginal, hCollar, hOutput, hInput⟩
  intro d
  rw [lowerBrane_support]
  exact hLower d

end JainFirst.Pairwise.NativeContinuationBoundaryCollar
