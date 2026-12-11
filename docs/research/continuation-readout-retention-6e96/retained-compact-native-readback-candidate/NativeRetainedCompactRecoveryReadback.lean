module

public import JainFirst.Pairwise.NativeRetainedCompactRecoveryTrace
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Exact point and germ readback for the same native recovery

The original native recovery certificate already recovers every sufficiently
close target point. Its exact physical-tube identity therefore gives point
readback without a source derivative or an open-strip assumption. Continuity
of the actual ambient displacement then gives the neighborhood identity for
that same recovery.

These lemmas consume the certificate retained by the stronger initial
construction; they select no replacement Q, tube, radius, frame or weight.
Uncompiled source. They supply exact geometric identities, not an operator
estimate or a completed inverse.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 180000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "R²" => (EuclideanSpace ℝ (Fin 2))

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "Fibre" => (D → R²)
local notation "Ambient" => (D → Vec3)
local notation "Features" => (CobordismFixedBoundaryFeatures (D → R²) (D → Vec3))
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere)}
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K₀ : ContinuationData form}
  {input₀ output₀ : C(ChordInterval, D → UnitSphere)}
  {v : ContinuationStrip K₀ (fun _ ↦ range j₀) (fun _ ↦ range j₁) input₀ output₀}
  {δ Rcut : ℝ} {C : FixedSphereProductReadout j₀ j₁ v δ Rcut}

/-- The original native certificate recovers a point in the exact original
physical tube whenever the actual ambient difference is sufficiently small. -/
theorem retainedCompactRecoveryCoordinates_nativeReadback
    (g : FixedSphereProductReadoutGeometry C)
    (Q : Features × Ambient → Fibre) (ρ : ℝ)
    (hRecover : ∀ (q : Square) (y : Target),
      incl y - incl (v.map q) ∈ ball (0 : Ambient) ρ →
        let x := Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix q,
          incl y - incl (v.map q))
        x ∈ ball (0 : Fibre) (min g.physicalCompactTube.radius C.tube.radius) ∧
          g.physicalCompactTube.tube (q, x) = y)
    (shift : ℝ) (e : Point → Ambient) (z : Point) (y : Target)
    (hPhysical : e z = incl y - incl (stripMap v.map (z + (shift, 0))))
    (hSmall : ‖e z‖ < ρ) :
    let ξ := retainedCompactRecoveryCoordinates g Q shift e
    ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
      C.tube.tube (z + (shift, 0), ξ z) = y := by
  let κ := cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix
  let q : Square :=
    (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2)
  have hy : incl y - incl (v.map q) ∈ ball (0 : Ambient) ρ := by
    apply mem_ball_zero_iff.mpr
    change ‖incl y - incl (stripMap v.map (z + (shift, 0)))‖ < ρ
    rw [← hPhysical]
    exact hSmall
  have hRec := hRecover q y hy
  change Q (κ q, e z) ∈ ball (0 : Fibre) C.tube.radius ∧
    C.tube.tube (z + (shift, 0), Q (κ q, e z)) = y
  rw [hPhysical]
  refine ⟨ball_subset_ball (min_le_right _ _) hRec.1, ?_⟩
  have hPull := C.tube.compactTube_pullback (z + (shift, 0))
    (Q (κ q, incl y - incl (v.map q)))
  rw [g.tube_compact_eq] at hPull
  exact hPull.symm.trans hRec.2

/-- Continuity and strict input smallness give the exact neighborhood
readback in the same original tube. Smoothness and source location are
unnecessary for this pointwise geometric identity. -/
theorem retainedCompactRecoveryCoordinates_nativeReadback_germ
    (g : FixedSphereProductReadoutGeometry C)
    (Q : Features × Ambient → Fibre) (ρ : ℝ)
    (hRecover : ∀ (q : Square) (y : Target),
      incl y - incl (v.map q) ∈ ball (0 : Ambient) ρ →
        let x := Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix q,
          incl y - incl (v.map q))
        x ∈ ball (0 : Fibre) (min g.physicalCompactTube.radius C.tube.radius) ∧
          g.physicalCompactTube.tube (q, x) = y)
    (shift : ℝ) (e : Point → Ambient) (y : Point → Target) (z : Point)
    (hPhysical : ∀ q, e q = incl (y q) - incl (stripMap v.map (q + (shift, 0))))
    (he : ContinuousAt e z) (hSmall : ‖e z‖ < ρ) :
    (fun q ↦ C.tube.tube (q + (shift, 0),
      retainedCompactRecoveryCoordinates g Q shift e q)) =ᶠ[𝓝 z] y := by
  filter_upwards [he.norm.eventually (Iio_mem_nhds hSmall)] with q hq
  exact (retainedCompactRecoveryCoordinates_nativeReadback
    g Q ρ hRecover shift e q (y q) (hPhysical q) hq).2

end JainFirst.Pairwise.NativeRelativeContinuationSection
