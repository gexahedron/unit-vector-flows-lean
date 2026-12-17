module

public import JainFirst.Pairwise.NativeContinuationBoundaryCollarArea
public import JainFirst.Pairwise.NativeContinuationBoundaryCollarSelected
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry

/-!
# Uniform area of the original selected comparison collars

The same positive allowance covers both comparison directions, every originally
supplied cylindrical datum and comparison family, every parameter and every full
native solution. Its horizontal window follows from that family's proved
confinement. The area is the full product-form integral on the literal band;
no area hypothesis is substituted for the constructed collar.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Pairwise.NativeContinuationBoundaryCollar

open Floer GraphTrace CylindricalGraphBraneAttachment
  NativeCylindricalSelectedComparison NativeCylindricalReindex
  NativeCylindricalGraph NativeCylindricalOriginalEnds
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- Either original comparison direction has total variation at most one. -/
theorem integral_abs_deriv_movingBoundaryClock_le_one
    (forward : Bool) (r₀ r₁ : ℝ) :
    (∫ r in r₀..r₁,
      |deriv (fun t ↦ movingBoundaryClock forward (stripParameter t)) r|) ≤ 1 := by
  have heq : (fun r ↦ movingBoundaryClock forward (stripParameter r)) =
      fun r ↦ if forward then Real.smoothTransition r else 1 - Real.smoothTransition r :=
    funext (movingBoundaryClock_stripParameter forward)
  have habs (r : ℝ) :
      |deriv (fun t ↦ movingBoundaryClock forward (stripParameter t)) r| =
        |deriv Real.smoothTransition r| := by
    rw [heq]
    cases forward
    · change |deriv (fun t : ℝ ↦ 1 - Real.smoothTransition t) r| = _
      have hd := (hasDerivAt_const r (1 : ℝ)).sub
        (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) r).hasDerivAt)
      have hderiv : deriv (fun t : ℝ ↦ 1 - Real.smoothTransition t) r =
          0 - deriv Real.smoothTransition r := hd.deriv
      rw [hderiv]
      simp only [zero_sub, abs_neg]
    · rfl
  simp only [habs]
  exact PlanarGraphContinuation.integral_abs_deriv_le_one
    Real.smoothTransition.contDiff Real.smoothTransition.monotone
    (fun r ↦ ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩) r₀ r₁

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]

section SelectedArea

variable {W : NativeCylindricalTestWindow hR} {s : Finset E}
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

/-- Product-form area of the actual band attached to the original strip. -/
def selectedCollarArea (r₀ r₁ : ℝ) : ℝ :=
  ∫ r in r₀..r₁, ∫ t in (0 : ℝ)..1,
    fullAreaDensity (sphereProductForm (RemainingDart edge))
      (fun q : ℝ × ℝ ↦ selectedCollar u (stripParameter q.1, q.2)) (r, t)

/-- Exact readback to the generic native area, with the original physical
boundary and the original direction's clock. -/
theorem selectedCollarArea_eq_fullArea (r₀ r₁ : ℝ) :
    selectedCollarArea u r₀ r₁ =
      fullArea (sphereProductForm (RemainingDart edge))
        W.outgoingProfile W.incomingProfile
        (fun r ↦ movingBoundaryClock forward (stripParameter r))
        (fun r ↦ stripMap u.map (r, 0)) r₀ r₁ := by
  have heq : (fun q : ℝ × ℝ ↦ selectedCollar u (stripParameter q.1, q.2)) =
      collar W.outgoingProfile W.incomingProfile
        (fun r ↦ movingBoundaryClock forward (stripParameter r))
        (fun r ↦ stripMap u.map (r, 0)) := by
    funext q
    exact (physicalCollar_eq_native W.outgoingProfile W.incomingProfile
      (movingBoundaryClock forward) u q).symm
  simp only [selectedCollarArea, fullArea, heq]

end SelectedArea

/-- A common positive area allowance precedes every original datum, selected
family, parameter, full endpoint path and solution in either direction.
The bound uses the family's original confinement, with no new premise on u. -/
theorem exists_uniform_selectedCollar_area_bound
    (W : NativeCylindricalTestWindow hR) (s : Finset E) (axes : Dart E → Vec3) :
    ∃ B > (0 : ℝ),
      ∀ (A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)))
      (forward : Bool) (K : Family G φ edge hRef upper hUpper hR W s axes A forward)
      (b : HilbertParameters)
      {input : HamiltonianChord A
        (movingLowerTrack G edge hRef upper hUpper W axes forward chordFinish)
        (upperBrane edge hR s).support}
      {output : HamiltonianChord A
        (movingLowerTrack G edge hRef upper hUpper W axes forward chordStart)
        (upperBrane edge hR s).support}
      (u : ContinuationStrip (K.family.data b)
        (movingLowerTrack G edge hRef upper hUpper W axes forward)
        (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
      (r₀ r₁ : ℝ), r₀ ≤ r₁ → |selectedCollarArea u r₀ r₁| ≤ B := by
  have h₀ : ContDiff ℝ ∞ W.outgoingProfile :=
    contDiff_cylindricalTestProfile W.H (W.C + 1)
  have h₁ : ContDiff ℝ ∞ W.incomingProfile :=
    contDiff_cylindricalTestProfile W.H (-W.C - 2)
  obtain ⟨B, hB, hbound⟩ := PlanarGraphContinuation.exists_primitive_bound
    h₀.continuous h₁.continuous (W.C + 3)
  refine ⟨3 * B, by positivity, ?_⟩
  intro A forward K b input output u r₀ r₁ hr
  have hb := contMDiff_nativeLowerBoundary u
  have hc := contDiff_movingBoundaryClock_stripParameter forward
  have hx : ContDiff ℝ 1 (fun r ↦ (stripMap u.map (r, 0)).1.1.re) :=
    (Complex.reCLM.contDiff.comp
      (contMDiff_iff_contDiff.mp (contMDiff_fst.comp (contMDiff_fst.comp hb)))).of_le
        (by simp)
  rw [selectedCollarArea_eq_fullArea, fullArea_eq_planar
    (sphereProductForm (RemainingDart edge)) h₀ h₁ hc hb]
  apply (PlanarGraphContinuation.abs_collarArea_le
    (h₀.of_le (by simp)) (h₁.of_le (by simp)) (hc.of_le (by simp)) hx hr hB.le
    (fun r _ ↦ ?_) (fun r _ ↦ ?_)
    (integral_abs_deriv_movingBoundaryClock_le_one forward r₀ r₁)).trans_eq
  · ring
  · have hs := movingBoundaryClock_mem_Icc forward (stripParameter r)
    rw [abs_of_nonneg hs.1]
    exact hs.2
  · apply hbound
    have hw := K.uniform_confinement b u (stripParameter r, chordStart)
    have hreal : |(u.map (stripParameter r, chordStart)).1.1.re| ≤ W.C + 3 := hw.1
    simpa only [Set.mem_Icc, stripMap, chordParameter, projIcc_left, chordStart] using
      (abs_le.mp hreal)

end JainFirst.Pairwise.NativeContinuationBoundaryCollar
