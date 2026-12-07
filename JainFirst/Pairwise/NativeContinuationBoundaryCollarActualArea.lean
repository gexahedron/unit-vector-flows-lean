module

public import JainFirst.Pairwise.NativeContinuationBoundaryCollarBounds
public import JainFirst.Pairwise.NativeContinuationBoundaryCollarRelative
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelativeGeometry
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry
import all JainFirst.Pairwise.NativeRelativeContinuationMovingClock

/-!
# Uniform area of the actual translated-family collar

The area below is the integral of the full native product form on the literal
band already constructed from the same original strip. The common positive
allowance is chosen before both retained parameters, either starting direction,
both supplied comparison families, their parameters, every nonnegative neck,
all relative parameters, both full end paths and the solution.

The horizontal-window condition is discharged by the original selected-family
confinement theorem. No solution-dependent window or area bound is assumed.
This concerns the adjoined band's area; the collared relative class and the
continuation energy identity remain separate obligations.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Pairwise.NativeContinuationBoundaryCollar

open Floer GraphTrace CylindricalGraphBraneAttachment
  NativeCylindricalSelectedComparison NativeCylindricalReindex
  NativeCylindricalGraph NativeCylindricalOriginalEnds
  NativeRelativeContinuationMoving JainFirst.Analysis
  JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

section RelativeArea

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
  {Kfirst : Family G φ edge hRef upper hUpper hR W s axes A forward}
  {Ksecond : Family G φ edge hRef upper hUpper hR W s axes A (!forward)}
  {bfirst bsecond : HilbertParameters} {T : ℝ}
  {c : HilbertParameters × HilbertParameters}
  {input output : HamiltonianChord A
    (movingLowerTrack G edge hRef upper hUpper W axes forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip
    (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
    (lowerTrack G edge hRef upper hUpper W axes forward T)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)


/-- Integral of the actual product-form density on the same physical band. -/
def relativeCollarArea (r₀ r₁ : ℝ) : ℝ :=
  ∫ r in r₀..r₁, ∫ t in (0 : ℝ)..1,
    fullAreaDensity (sphereProductForm (RemainingDart edge))
      (fun q : ℝ × ℝ ↦ relativeCollar u (stripParameter q.1, q.2)) (r, t)

/-- The literal band integral has the same oriented clock and the complete
original physical lower boundary used by the full-product area theorem. -/
theorem relativeCollarArea_eq_fullArea (r₀ r₁ : ℝ) :
    relativeCollarArea u r₀ r₁ =
      fullArea (sphereProductForm (RemainingDart edge))
        W.outgoingProfile W.incomingProfile
        (orientedRoundTrip forward Real.smoothTransition T)
        (fun r ↦ stripMap u.map (r, 0)) r₀ r₁ := by
  have heq : (fun q : ℝ × ℝ ↦ relativeCollar u (stripParameter q.1, q.2)) =
      collar W.outgoingProfile W.incomingProfile
        (orientedRoundTrip forward Real.smoothTransition T)
        (fun r ↦ stripMap u.map (r, 0)) := by
    have hclock : (fun r : ℝ ↦ if forward then clock T r else 1 - clock T r) =
        orientedRoundTrip forward Real.smoothTransition T := by
      funext r
      rfl
    have hboundary : (fun r : ℝ ↦ u.map (stripParameter r, chordStart)) =
        (fun r ↦ stripMap u.map (r, 0)) := by
      funext r
      simp only [stripMap, chordParameter, projIcc_left, chordStart]
    funext q
    rw [relativeCollar_physical, hclock, hboundary]
  simp only [relativeCollarArea, fullArea, heq]

end RelativeArea

section ActualArea

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper axes U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E)

/-- One positive bound covers the actual bands of every original translated
relative-family strip, in both directions and at every nonnegative neck.
The original native confinement theorem supplies the horizontal-window bound.
Neither regularity of a parameter nor an extra condition on a solution is used. -/
theorem exists_uniform_actualRelativeCollar_area_bound :
    ∃ B > (0 : ℝ), ∀ (p b : HilbertParameters) (forward : Bool)
      (Kfirst : Family G φ edge hRef upper hUpper hR
        (NativeCylindricalAdmissible.bufferedWindow W) s axes
        (retainedData hQ W p s b) forward)
      (Ksecond : Family G φ edge hRef upper hUpper hR
        (NativeCylindricalAdmissible.bufferedWindow W) s axes
        (retainedData hQ W p s b) (!forward))
      (bfirst bsecond : HilbertParameters) (T : ℝ), 0 ≤ T →
      ∀ (c : HilbertParameters × HilbertParameters)
      {input output : HamiltonianChord (retainedData hQ W p s b)
        (movingLowerTrack G edge hRef upper hUpper
          (NativeCylindricalAdmissible.bufferedWindow W) axes forward chordStart)
        (upperBrane edge hR s).support}
      (u : ContinuationStrip
        (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
        (lowerTrack G edge hRef upper hUpper
          (NativeCylindricalAdmissible.bufferedWindow W) axes forward T)
        (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
      (r₀ r₁ : ℝ), r₀ ≤ r₁ → |relativeCollarArea u r₀ r₁| ≤ B := by
  let WB := NativeCylindricalAdmissible.bufferedWindow W
  obtain ⟨B, hB, hbound⟩ := exists_uniform_orientedRoundTrip_fullArea_bound
    (sphereProductForm (RemainingDart edge))
    (contDiff_cylindricalTestProfile WB.H (WB.C + 1))
    (contDiff_cylindricalTestProfile WB.H (-WB.C - 2))
    Real.smoothTransition.contDiff Real.smoothTransition.monotone
    (fun r ↦ ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩)
    (WB.C + 3)
  refine ⟨B, hB, ?_⟩
  intro p b forward Kfirst Ksecond bfirst bsecond T hT c input output u r₀ r₁ hr
  rw [relativeCollarArea_eq_fullArea]
  apply hbound forward T hT (contMDiff_nativeLowerBoundary u) hr
  intro r _
  have hw := translatedData_uniform_confinement hQ W Kfirst Ksecond
    bfirst bsecond hT c u (stripParameter r, chordStart)
  have hx : |(u.map (stripParameter r, chordStart)).1.1.re| ≤ WB.C + 3 := hw.1
  simpa only [Set.mem_Icc, stripMap, chordParameter, projIcc_left, chordStart] using
    (abs_le.mp hx)

end ActualArea

end JainFirst.Pairwise.NativeContinuationBoundaryCollar
