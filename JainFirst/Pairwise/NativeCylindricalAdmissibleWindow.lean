module

public import JainFirst.Pairwise.NativeCylindricalAdmissibleWindowGeometry
public import JainFirst.Pairwise.NativeContinuationConfinement
public import JainFirst.Pairwise.CobordismFixedBoundaryCrossIncomingFreeVisit
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Native confinement for the original cylindrical boundary geometry

All boundary and chord hypotheses of the general native confinement theorem
are discharged using the actual completed trace and its original moving
test graphs.  The remaining analytic premise is exactly the exterior
projection equation of the retained datum.  The companion family application
discharges that premise for every supported perturbation of `actualSharedData`.

The continuation theorem permits arbitrary original zero-H endpoint data,
domain-dependent interior perturbations, and any moving track with
interpolation values in `[0,1]`.  Its rectangle is
unchanged by the datum, the interpolation or the solution.  Construction and
regular selection of the full continuation family are separate assertions.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalAdmissible

open Floer GraphTrace NativeFloerConfinement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "IA" => ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) I
local notation "Ambient" => CobordismFixedBoundaryAmbient N
local notation "π" => cobordismFixedBoundary_planarProjection (N := N) (I := I)

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  (P' : Set ((UnitSphere × UnitSphere) × N)) (rest : Set N)
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) ((𝓡 2).prod (𝓡 2))) I)
    (CobordismFixedBoundaryAmbient N)}

/-- Full native ordinary strips, including both selected test graphs and
every intervening graph, obey the rectangle fixed from the original trace. -/
theorem native_strip_mem_commonWindow
    (A : StripData form) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hJ : ∀ (t : ℝ) (x : Ambient), x.1.1 ∉ commonWindow W →
      ∀ v : TangentSpace IA x,
        mvfderiv IA π x (A.complexStructure.tangentEndomorphism (t, x) v) =
          Complex.I * mvfderiv IA π x v)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    {input output : HamiltonianChord A
      (cobordismFixedBoundaryLower (movingProfile W r) P')
      (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output) :
    ∀ p, (u.map p).1.1 ∈ commonWindow W := by
  apply NativeFloerConfinement.native_strip_mem_window π u
    (windowRadius W) W.H (tailHeights W)
  · exact chord_mem_commonWindow W P' rest A hZero r input
  · exact chord_mem_commonWindow W P' rest A hZero r output
  · exact fun _ hx ↦ lower_track_bounds W P' hr hx
  · exact fun _ hx ↦ upper_track_bounds W rest hx
  · exact hJ
  · intro t x _
    rw [funext (hZero t), SmoothTwoForm.hamiltonianVectorField_const,
      Pi.zero_apply, map_zero]

/-- All native moving-boundary continuation strips obey the same explicit
rectangle.  Neither an end bound nor a boundary-tail condition is assumed:
they follow from the literal original zero-H chords and test graphs. -/
theorem native_continuation_mem_commonWindow
    (K : ContinuationData form)
    (hJ : ∀ (z : ℝ × ℝ) (x : Ambient), x.1.1 ∉ commonWindow W →
      ∀ v : TangentSpace IA x,
        mvfderiv IA π x (K.complexStructure.tangentEndomorphism (z, x) v) =
          Complex.I * mvfderiv IA π x v)
    (hX : ∀ (z : ℝ × ℝ) (x : Ambient), x.1.1 ∉ commonWindow W →
      mvfderiv IA π x
        (form.hamiltonianVectorField (fun y ↦ K.hamiltonian (z, y)) x) = 0)
    (track : ChordInterval → ChordInterval)
    (Ainput Aoutput : StripData form)
    (hInputZero : ∀ t x, Ainput.hamiltonian (t, x) = 0)
    (hOutputZero : ∀ t x, Aoutput.hamiltonian (t, x) = 0)
    {input : HamiltonianChord Ainput
      (cobordismFixedBoundaryLower (movingProfile W (track chordFinish)) P')
      (cobordismFixedBoundaryUpper hR rest)}
    {output : HamiltonianChord Aoutput
      (cobordismFixedBoundaryLower (movingProfile W (track chordStart)) P')
      (cobordismFixedBoundaryUpper hR rest)}
    (u : ContinuationStrip K
      (fun r ↦ cobordismFixedBoundaryLower (movingProfile W (track r)) P')
      (fun _ ↦ cobordismFixedBoundaryUpper hR rest) input.val output.val) :
    ∀ p, (u.map p).1.1 ∈ commonWindow W := by
  apply NativeContinuationConfinement.native_continuation_mem_window π u
    (windowRadius W) W.H (tailHeights W)
  · exact chord_mem_commonWindow W P' rest Ainput hInputZero _ input
  · exact chord_mem_commonWindow W P' rest Aoutput hOutputZero _ output
  · exact fun r _ hx ↦ lower_track_bounds W P' (track r).property hx
  · exact fun _ _ hx ↦ upper_track_bounds W rest hx
  · exact hJ
  · exact hX

/-- The same datum can be retained while its lower boundary moves through
the actual test graphs.  This specializes the full native continuation PDE,
without choosing any replacement datum or endpoint path. -/
theorem native_moving_mem_commonWindow
    (A : StripData form) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hJ : ∀ (t : ℝ) (x : Ambient), x.1.1 ∉ commonWindow W →
      ∀ v : TangentSpace IA x,
        mvfderiv IA π x (A.complexStructure.tangentEndomorphism (t, x) v) =
          Complex.I * mvfderiv IA π x v)
    (track : ChordInterval → ChordInterval)
    {input : HamiltonianChord A
      (cobordismFixedBoundaryLower (movingProfile W (track chordFinish)) P')
      (cobordismFixedBoundaryUpper hR rest)}
    {output : HamiltonianChord A
      (cobordismFixedBoundaryLower (movingProfile W (track chordStart)) P')
      (cobordismFixedBoundaryUpper hR rest)}
    (u : ContinuationStrip (ContinuationData.ofStripData A)
      (fun r ↦ cobordismFixedBoundaryLower (movingProfile W (track r)) P')
      (fun _ ↦ cobordismFixedBoundaryUpper hR rest) input.val output.val) :
    ∀ p, (u.map p).1.1 ∈ commonWindow W := by
  apply native_continuation_mem_commonWindow W P' rest
    (ContinuationData.ofStripData A) _ _
    track A A hZero hZero u
  · intro z x hx v
    simpa only [ContinuationData.ofStripData,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk] using hJ z.2 x hx v
  · intro z x _
    change mvfderiv IA π x
      (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (z.2, y)) x) = 0
    rw [funext (hZero z.2), SmoothTwoForm.hamiltonianVectorField_const,
      Pi.zero_apply, map_zero]

end JainFirst.Pairwise.NativeCylindricalAdmissible
