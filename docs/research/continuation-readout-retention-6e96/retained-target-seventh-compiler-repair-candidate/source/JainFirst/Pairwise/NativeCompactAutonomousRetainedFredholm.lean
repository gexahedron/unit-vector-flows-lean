module

public import JainFirst.Unconditional.RelativeContinuationFredholm.CompactSelected
public import JainFirst.Floer.V4.PairExistence.SpatialStripTubeRadiusRestriction
public import JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
public import JainFirst.Pairwise.CobordismFixedBoundaryVerticalFrameBounds
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompact
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripDomain
import all JainFirst.NativeInterface.V2.Strips
import all Mathlib.Geometry.Manifold.SmoothEmbedding
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# One original autonomous target with full realization and a Fredholm derivative

The target is chosen once at an initial existential choice point.  The
zero-neck relative datum is the complete original autonomous datum, not
merely a datum with the same solutions.  The original weight, both full
chords, named branes, Hamiltonian and almost complex structure are fixed.

The existing original spectral and endpoint-rate certificates construct
one retained compact section packet.  Its physical geometry supplies a
smaller coordinate radius with uniform two-sided frame bounds.  Only the
radius is restricted: the completed derivative, coefficients, background,
trace planes and physical tube remain those of that same packet.

No target Fredholm, target realization, inverse or surjectivity premise is
introduced.  This initial-choice theorem does not identify its output with
an independently selected or previously fixed endpoint tube.  Its use by
the breaking-frame consumer still requires choosing that consumer's target
from this returned tuple.  This isolated research source is uncompiled.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  NativeRelativeContinuation NativeRelativeContinuationSection
  NativeSelectedContinuationSection NativeSelectedContinuationFredholm
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.RelativeContinuationFredholm
open JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.ContinuationNearbyCoordinates (EndpointEndJets)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 12000000

local instance retainedAutonomousFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)

/-- Bind the existing finite-jet normed structures, without changing them. -/
private local instance retainedAutonomousJetNormedSpace
    (index : Type) [Fintype index] : NormedSpace ℝ (CompactReadoutJet index) := by
  let _ : NormedSpace ℝ (CompactReadoutFeature index) := by
    unfold CompactReadoutFeature CobordismFixedBoundaryFeatures
    infer_instance
  let _ : SMulCommClass ℝ ℝ (CompactReadoutFeature index) :=
    smulCommClass_self ℝ (CompactReadoutFeature index)
  let _ : Module ℝ (Point →L[ℝ] CompactReadoutFeature index) :=
    ContinuousLinearMap.module
  let _ : NormedSpace ℝ (Point →L[ℝ] CompactReadoutFeature index) :=
    ContinuousLinearMap.toNormedSpace
  exact Prod.normedSpace

private local instance retainedAutonomousJetFibreNormedSpace
    (index : Type) [Fintype index] :
    NormedSpace ℝ (CompactReadoutJet index × (index → R²)) :=
  Prod.normedSpace

private local instance retainedAutonomousStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

section FixedReadout

variable {D : Type} [Fintype D]
local notation "Target" => D → UnitSphere
local notation "Model" => sphereProductModel D
local notation "Fibre" => D → R²
local notation "Jet" => CompactReadoutJet D
local notation "Form" => sphereProductForm D

/-- The constant continuation embedding retains the whole original
nonlinear Hamiltonian residual, also for nonzero Hamiltonians. -/
private theorem continuationResidual_ofStripData
    (A : StripData Form) (f : C(Square, Target)) (z : Point) :
    continuationNativeResidual (ContinuationData.ofStripData A) f z =
      stripResidual A f z := by
  simp only [continuationNativeResidual, stripResidual,
    ContinuationData.ofStripData, continuationTimeDerivative, stripTimeDerivative,
    ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
    ContMDiffAlmostComplexStructureFamily.comp,
    ContMDiffAlmostComplexStructureFamily.ofContMDiff,
    ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk]

/-- Restricting only the radius preserves both actual finite coefficients
at each point of the smaller ball. Prove this directly for a supplied tube,
without unfolding a retained readout or its realization witnesses. -/
private theorem withSmallerRadius_continuationCoefficients
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (T : SpatialStripTube Model (M := Target) δ planes)
    (K : ContinuationData Form) (r : ℝ) (hr : 0 < r) (hrT : r ≤ T.radius)
    (z : Point) (x : Fibre) (hx : x ∈ ball 0 r) :
    (T.withSmallerRadius r hr hrT).continuationPrincipalInFrame K z x =
        T.continuationPrincipalInFrame K z x ∧
      (T.withSmallerRadius r hr hrT).continuationZerothResidualInFrame K z x =
        T.continuationZerothResidualInFrame K z x := by
  have hxT : x ∈ ball 0 T.radius := ball_subset_ball hrT hx
  constructor
  · simp only [SpatialStripTube.continuationPrincipalInFrame,
      SpatialStripTube.withSmallerRadius, dite_eq_left hx, dite_eq_left hxT]
  · simp only [SpatialStripTube.continuationZerothResidualInFrame,
      SpatialStripTube.withSmallerRadius, dite_eq_left hx, dite_eq_left hxT]

/-- Radius restriction transfers the supplied original-frame bound on its
literal smaller value ball. The same radius, physical map and frame are used. -/
private theorem withSmallerRadius_frameNorm
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (T : SpatialStripTube Model (M := Target) δ planes)
    (r : ℝ) (hr : 0 < r) (hrT : r ≤ T.radius) (B : ℝ)
    (hBounds : ∀ b, T.fullBoundedValue b ∈ ball 0 r →
      ∀ z ∈ Floer.closedStrip, ∀ w : TangentSpace Model (stripMap (T.map b) z),
        ‖T.frame b z w‖ ≤ B * ‖tangentSpaceCastModel Model (stripMap (T.map b) z) w‖ ∧
          ‖tangentSpaceCastModel Model (stripMap (T.map b) z) w‖ ≤ B * ‖T.frame b z w‖) :
    ∀ b ∈ (T.withSmallerRadius r hr hrT).region, ∀ z ∈ Floer.closedStrip,
      ∀ w : TangentSpace Model (stripMap ((T.withSmallerRadius r hr hrT).map b) z),
        ‖(T.withSmallerRadius r hr hrT).frame b z w‖ ≤
            B * ‖tangentSpaceCastModel Model
              (stripMap ((T.withSmallerRadius r hr hrT).map b) z) w‖ ∧
          ‖tangentSpaceCastModel Model
              (stripMap ((T.withSmallerRadius r hr hrT).map b) z) w‖ ≤
            B * ‖(T.withSmallerRadius r hr hrT).frame b z w‖ := by
  let S := T.withSmallerRadius r hr hrT
  intro b hb z hz w
  have hValue : T.fullBoundedValue b ∈ ball 0 r := by
    have hValueS : S.fullBoundedValue b ∈ ball 0 S.radius :=
      (congrArg (fun t ↦ b ∈ t) S.region_eq_fullBoundedValue_preimage).mp hb
    exact hValueS
  have hw := hBounds b hValue z hz (show Fibre from w)
  have hFrame := T.withSmallerRadius_frame_eq r hr hrT hb hz
  have hFrameNorm : ‖S.frame b z w‖ =
      ‖T.frame b z (show Fibre from w)‖ :=
    congrArg (fun e : Fibre ≃L[ℝ] Fibre ↦
      ‖e (tangentSpaceCastModel Model (stripMap (S.map b) z) w)‖) hFrame
  have hModelNorm :
      ‖tangentSpaceCastModel Model (stripMap (T.map b) z)
        (show Fibre from w)‖ =
          ‖tangentSpaceCastModel Model (stripMap (S.map b) z) w‖ := rfl
  rw [← hFrameNorm, hModelNorm] at hw
  exact hw

/-- Assemble the production realization clauses over an abstract original
tube and abstract finite coefficients. Specializing the source spaces here
keeps the large retained-readout projections out of this elaboration. -/
private theorem restrictedAutonomousRealization_of_clauses
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Model (M := Target) δ planes)
    (background : Point →ᵇ Jet) (U : Set Jet) (hU : IsOpen U)
    (G : Jet × Fibre → Fibre →L[ℝ] Fibre) (F : Jet × Fibre → Fibre)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 S.radius))
    (A : StripData Form) {L₀ L₁ : Set Target}
    (input output : HamiltonianChord A L₀ L₁)
    (low high : BraneData Model Target)
    (hL₀ : low.support = L₀) (hL₁ : high.support = L₁) (hδ : 0 < δ)
    (hbackground : background ∈ boundedCompositionDomain U)
    (hResidual : ∀ b ∈ S.core,
      (S.spatialSection background U hU G F hG hF b : Point → Fibre) =ᵐ[volume.restrict Floer.openStrip]
        fun z ↦ Real.exp (δ * |z.1|) • S.frame b z (stripResidual A (S.map b) z))
    (hLower : ∀ b ∈ S.core, ∀ s w,
      S.frame b (s, 0) w ∈ planes false s ↔
        low.TangentAt (stripMap (S.map b) (s, 0)) w)
    (hUpper : ∀ b ∈ S.core, ∀ s w,
      S.frame b (s, 1) w ∈ planes true s ↔
        high.TangentAt (stripMap (S.map b) (s, 1)) w)
    (hNorm : ∃ B : ℝ, 0 < B ∧ ∀ b ∈ S.region, ∀ z ∈ Floer.closedStrip,
      ∀ w : TangentSpace Model (stripMap (S.map b) z),
        ‖S.frame b z w‖ ≤ B * ‖tangentSpaceCastModel Model (stripMap (S.map b) z) w‖ ∧
          ‖tangentSpaceCastModel Model (stripMap (S.map b) z) w‖ ≤ B * ‖S.frame b z w‖) :
    (S.spatialSectionChart background U hU G F hG hF A input output).SectionRealized
      A input output low high := by
  exact S.spatialSectionChart_realized_of_residual
    background U hU G F hG hF A input output low high hL₀ hL₁ hδ
    hbackground hResidual hLower hUpper hNorm

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere)}
  {A : StripData (sphereProductForm D)} {K : ContinuationData (sphereProductForm D)}
  {L₀ L₁ : Set (D → UnitSphere)}
  {input output : HamiltonianChord A L₀ L₁}
  {v : ContinuationStrip K (fun _ ↦ range j₀) (fun _ ↦ range j₁)
    input.val output.val}
  {δ R : ℝ}

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The original continuation coefficient identities yield the exact full
Hamiltonian residual after restricting only this readout's radius. -/
private theorem restrictedAutonomousResidual
    (C : FixedSphereProductReadout j₀ j₁ v δ R)
    (hK : K = ContinuationData.ofStripData A)
    (G : Jet × Fibre → Fibre →L[ℝ] Fibre) (F : Jet × Fibre → Fibre)
    (hG : ContDiffOn ℝ ∞ G (C.backgroundDomain ×ˢ ball 0 C.tube.radius))
    (hF : ContDiffOn ℝ ∞ F (C.backgroundDomain ×ˢ ball 0 C.tube.radius))
    (hGnative : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball 0 C.tube.radius,
      G (C.background z, x) = C.tube.continuationPrincipalInFrame K z x)
    (hFnative : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball 0 C.tube.radius,
      F (C.background z, x) = C.tube.continuationZerothResidualInFrame K z x)
    (r : ℝ) (hr : 0 < r) (hrC : r ≤ C.tube.radius) :
    let S := C.tube.withSmallerRadius r hr hrC
    let hGs := hG.mono (prod_mono le_rfl (ball_subset_ball hrC))
    let hFs := hF.mono (prod_mono le_rfl (ball_subset_ball hrC))
    ∀ b ∈ S.core,
      (S.spatialSection C.background C.backgroundDomain C.backgroundDomain_open
        G F hGs hFs b : Point → Fibre) =ᵐ[volume.restrict Floer.openStrip]
        fun z ↦ Real.exp (δ * |z.1|) • S.frame b z (stripResidual A (S.map b) z) := by
  let S := C.tube.withSmallerRadius r hr hrC
  have hGs : ContDiffOn ℝ ∞ G (C.backgroundDomain ×ˢ ball 0 S.radius) :=
    hG.mono (prod_mono le_rfl (ball_subset_ball hrC))
  have hFs : ContDiffOn ℝ ∞ F (C.backgroundDomain ×ˢ ball 0 S.radius) :=
    hF.mono (prod_mono le_rfl (ball_subset_ball hrC))
  have hGnativeS : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball 0 S.radius,
      G (C.background z, x) = S.continuationPrincipalInFrame K z x := by
    intro z hz x hx
    have hxr : x ∈ ball (0 : Fibre) r := hx
    have hRestricted :=
      withSmallerRadius_continuationCoefficients C.tube K r hr hrC z x hxr
    exact (hGnative z hz x (ball_subset_ball hrC hxr)).trans hRestricted.1.symm
  have hFnativeS : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball 0 S.radius,
      F (C.background z, x) = S.continuationZerothResidualInFrame K z x := by
    intro z hz x hx
    have hxr : x ∈ ball (0 : Fibre) r := hx
    have hRestricted :=
      withSmallerRadius_continuationCoefficients C.tube K r hr hrC z x hxr
    exact (hFnative z hz x (ball_subset_ball hrC hxr)).trans hRestricted.2.symm
  have hMapZero : S.map 0 = v.map :=
    (C.tube.withSmallerRadius_map_eq r hr hrC S.zero_mem_region).trans C.map_zero
  have hCore := S.spatialSection_realized_of_continuationCoefficients K v hMapZero
    C.background C.backgroundDomain C.backgroundDomain_open G F hGs hFs
    C.background_mem hGnativeS hFnativeS
  have hResidual : ∀ b ∈ S.core,
      (S.spatialSection C.background C.backgroundDomain C.backgroundDomain_open
        G F hGs hFs b : Point → Fibre) =ᵐ[volume.restrict Floer.openStrip]
        fun z ↦ Real.exp (δ * |z.1|) • S.frame b z (stripResidual A (S.map b) z) := by
    intro b hb
    simpa only [hK, continuationResidual_ofStripData] using (hCore.2.2.1 b hb).2
  exact hResidual

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The same restricted physical tube keeps both original brane tangent
conditions on its smooth core. No replacement frame or brane is selected. -/
private theorem restrictedAutonomousTangents
    (C : FixedSphereProductReadout j₀ j₁ v δ R)
    (low high : BraneData Model Target)
    (hLowBrane : cobordismFixedBoundary_embeddingBrane j₀ = low)
    (hHighBrane : cobordismFixedBoundary_embeddingBrane j₁ = high)
    (r : ℝ) (hr : 0 < r) (hrC : r ≤ C.tube.radius) :
    let S := C.tube.withSmallerRadius r hr hrC
    (∀ b ∈ S.core, ∀ s w,
      S.frame b (s, 0) w ∈ C.planes false s ↔
        low.TangentAt (stripMap (S.map b) (s, 0)) w) ∧
    (∀ b ∈ S.core, ∀ s w,
      S.frame b (s, 1) w ∈ C.planes true s ↔
        high.TangentAt (stripMap (S.map b) (s, 1)) w) := by
  let S := C.tube.withSmallerRadius r hr hrC
  have hLower : ∀ b ∈ S.core, ∀ s w,
      S.frame b (s, 0) w ∈ C.planes false s ↔
        low.TangentAt (stripMap (S.map b) (s, 0)) w := by
    intro b hb s w
    have hbS : b ∈ S.region := S.core_subset_region hb
    have hbC : b ∈ C.tube.core := C.tube.withSmallerRadius_core_subset r hr hrC hb
    have hMap := C.tube.withSmallerRadius_map_eq r hr hrC hbS
    have hFrame := C.tube.withSmallerRadius_frame_eq r hr hrC hbS
      (z := (s, 0)) (by change (0 : ℝ) ∈ Icc 0 1; constructor <;> norm_num)
    change ((S.frame b (s, 0) : Fibre ≃L[ℝ] Fibre) (w : Fibre) ∈ C.planes false s ↔
      low.TangentAt (stripMap (S.map b) (s, 0)) (show Fibre from w))
    rw [hFrame, hMap, ← hLowBrane]
    exact C.lower_tangent b hbC s (show Fibre from w)
  have hUpper : ∀ b ∈ S.core, ∀ s w,
      S.frame b (s, 1) w ∈ C.planes true s ↔
        high.TangentAt (stripMap (S.map b) (s, 1)) w := by
    intro b hb s w
    have hbS : b ∈ S.region := S.core_subset_region hb
    have hbC : b ∈ C.tube.core := C.tube.withSmallerRadius_core_subset r hr hrC hb
    have hMap := C.tube.withSmallerRadius_map_eq r hr hrC hbS
    have hFrame := C.tube.withSmallerRadius_frame_eq r hr hrC hbS
      (z := (s, 1)) (by change (1 : ℝ) ∈ Icc 0 1; constructor <;> norm_num)
    change ((S.frame b (s, 1) : Fibre ≃L[ℝ] Fibre) (w : Fibre) ∈ C.planes true s ↔
      high.TangentAt (stripMap (S.map b) (s, 1)) (show Fibre from w))
    rw [hFrame, hMap, ← hHighBrane]
    exact C.upper_tangent b hbC s (show Fibre from w)
  exact ⟨hLower, hUpper⟩

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Choose the radius and two-sided norm certificate from the supplied
physical geometry before assembling any nonlinear section realization.
The same restricted tube supplies the whole certificate. -/
private theorem exists_restrictedAutonomousFrameNorm
    (C : FixedSphereProductReadout j₀ j₁ v δ R)
    (geometry : FixedSphereProductReadoutGeometry C) :
    ∃ (r : ℝ) (hr : 0 < r) (hrC : r ≤ C.tube.radius),
      let S := C.tube.withSmallerRadius r hr hrC
      ∃ B : ℝ, 0 < B ∧ ∀ b ∈ S.region, ∀ z ∈ Floer.closedStrip,
        ∀ w : TangentSpace Model (stripMap (S.map b) z),
          ‖S.frame b z w‖ ≤
              B * ‖tangentSpaceCastModel Model (stripMap (S.map b) z) w‖ ∧
            ‖tangentSpaceCastModel Model (stripMap (S.map b) z) w‖ ≤
              B * ‖S.frame b z w‖ := by
  have hi : ∀ (x : Target) (w : TangentSpace Model x),
      ‖mvfderiv Model (cobordismFixedBoundary_sphereProductInclusion D) x w‖ =
        ‖tangentSpaceCastModel Model x w‖ := by
    intro x w
    have he : ⇑(cobordismFixedBoundary_sphereProductInclusion D) =
        sphereProductInclusion D := by
      rw [cobordismFixedBoundary_sphereProductInclusion,
        SmoothEmbedding.coe_ofIsSmoothEmbedding]
    rw [he]
    exact norm_mvfderiv_sphereProductInclusion D x w
  obtain ⟨r, hr, hrC, B, hB, hBounds⟩ :=
    geometry.physicalCompactTube.exists_uniform_weightedFrameNorm
      hi C.tube geometry.tube_compact_eq
  refine ⟨r, hr, hrC, B, hB, ?_⟩
  exact withSmallerRadius_frameNorm C.tube r hr hrC B hBounds

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Physical geometry and the actual finite coefficient identities supply
all realization clauses on a smaller region of this very same readout. -/
private theorem exists_restrictedAutonomousRealization
    (C : FixedSphereProductReadout j₀ j₁ v δ R)
    (geometry : FixedSphereProductReadoutGeometry C)
    (low high : BraneData Model Target)
    (hLowBrane : cobordismFixedBoundary_embeddingBrane j₀ = low)
    (hHighBrane : cobordismFixedBoundary_embeddingBrane j₁ = high)
    (hL₀ : low.support = L₀) (hL₁ : high.support = L₁)
    (hK : K = ContinuationData.ofStripData A) (hδ : 0 < δ)
    (G : Jet × Fibre → Fibre →L[ℝ] Fibre) (F : Jet × Fibre → Fibre)
    (hG : ContDiffOn ℝ ∞ G (C.backgroundDomain ×ˢ ball 0 C.tube.radius))
    (hF : ContDiffOn ℝ ∞ F (C.backgroundDomain ×ˢ ball 0 C.tube.radius))
    (hGnative : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball 0 C.tube.radius,
      G (C.background z, x) = C.tube.continuationPrincipalInFrame K z x)
    (hFnative : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball 0 C.tube.radius,
      F (C.background z, x) = C.tube.continuationZerothResidualInFrame K z x) :
    ∃ (r : ℝ) (hr : 0 < r) (hrC : r ≤ C.tube.radius),
      ((C.tube.withSmallerRadius r hr hrC).spatialSectionChart
        C.background C.backgroundDomain C.backgroundDomain_open G F
        (hG.mono (prod_mono le_rfl (ball_subset_ball hrC)))
        (hF.mono (prod_mono le_rfl (ball_subset_ball hrC)))
        A input output).SectionRealized A input output low high := by
  obtain ⟨r, hr, hrC, hNorm⟩ :=
    exists_restrictedAutonomousFrameNorm C geometry
  let S := C.tube.withSmallerRadius r hr hrC
  have hGs : ContDiffOn ℝ ∞ G (C.backgroundDomain ×ˢ ball 0 S.radius) :=
    hG.mono (prod_mono le_rfl (ball_subset_ball hrC))
  have hFs : ContDiffOn ℝ ∞ F (C.backgroundDomain ×ˢ ball 0 S.radius) :=
    hF.mono (prod_mono le_rfl (ball_subset_ball hrC))
  refine ⟨r, hr, hrC, ?_⟩
  refine restrictedAutonomousRealization_of_clauses S
    C.background C.backgroundDomain C.backgroundDomain_open G F hGs hFs
    A input output low high hL₀ hL₁ hδ C.background_mem ?_ ?_ ?_ hNorm
  · exact restrictedAutonomousResidual C hK G F hG hF
      hGnative hFnative r hr hrC
  · exact (restrictedAutonomousTangents C low high hLowBrane hHighBrane r hr hrC).1
  · exact (restrictedAutonomousTangents C low high hLowBrane hHighBrane r hr hrC).2

end FixedReadout

section OriginalChoice

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Form" => sphereProductForm (Dart Edge)
local notation "Fibre" => Dart Edge → R²
local notation "Jet" => CompactReadoutJet (Dart Edge)
local notation "hω" => sphereProductForm_isSymplectic (Dart Edge)

/-- A single retained initial-choice target.  The full named branes,
original physical map, retained physical geometry and literal completed
operator equality are part of this predicate's conclusion. -/
def RetainedAutonomousTargetAt
    (low high : BraneData Model Target)
    {A B : StripData Form}
    (Qf : CompactContinuationFamily (E := Edge) A B)
    (Qr : CompactContinuationFamily (E := Edge) B A)
    (bf br c : HilbertParameters)
    {L₀ L₁ : Set Target} {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) (δ : ℝ) : Prop :=
  ∃ (j₀ : SmoothEmbedding low.model Model ∞ low.carrier Target)
    (j₁ : SmoothEmbedding high.model Model ∞ high.carrier Target)
    (v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    (P : RetainedCompactSectionConstruction Qf Qr bf br (0, c) j₀ j₁ v δ)
    (r : ℝ) (hr : 0 < r) (hrP : r ≤ P.reference.tube.radius),
    let T := P.reference.tube.withSmallerRadius r hr hrP
    let G : Jet × Fibre → Fibre →L[ℝ] Fibre := fun x ↦ P.principal ((0, c), x)
    let F : Jet × Fibre → Fibre := fun x ↦ P.zeroth ((0, c), x)
    let hG := (contDiffOn_coeff_freeze (0, c) P.principal_smooth).mono
      (prod_mono le_rfl (ball_subset_ball hrP))
    let hF := (contDiffOn_coeff_freeze (0, c) P.zeroth_smooth).mono
      (prod_mono le_rfl (ball_subset_ball hrP))
    selectedCompactRelativeData Qf Qr bf br 0 c = ContinuationData.ofStripData A ∧
    cobordismFixedBoundary_embeddingBrane j₀ = low ∧
    cobordismFixedBoundary_embeddingBrane j₁ = high ∧
    v.map = u.map ∧
    Nonempty (FixedSphereProductReadoutGeometry P.reference) ∧
    (T.spatialSectionChart P.reference.background P.reference.backgroundDomain
      P.reference.backgroundDomain_open G F hG hF A input output).SectionRealized
        A input output low high ∧
    T.map 0 = u.map ∧
    T.spatialLinearization P.reference.background P.reference.backgroundDomain
      P.reference.backgroundDomain_open G F hG hF = P.linearization ∧
    P.linearization.IsFredholm

/-- Choose one genuine target before it is retained by a consumer.  The
original endpoint weights and spectra are used at the supplied δ; no
new spectral cap, weight, physical solution or brane is selected. -/
theorem exists_originalAutonomousRetainedPacket
    (low high : BraneData Model Target)
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (hω).isNondegenerate.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : (hω).isNondegenerate.IsLagrangianEmbedding high.model high.embedding)
    {A B : StripData Form}
    (Qf : CompactContinuationFamily (E := Edge) A B)
    (Qr : CompactContinuationFamily (E := Edge) B A)
    (bf br c : HilbertParameters)
    {L₀ L₁ : Set Target} (hlow : low.support = L₀) (hhigh : high.support = L₁)
    {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output)
    {δ gapPlus gapMinus : ℝ}
    (hWeightPlus : AdmissibleWeight δ gapPlus)
    (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization A low high (chordFlow A 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization A low high (chordFlow A 0) output gapMinus)
    (hEndpoint : EndpointEndJets A L₀ L₁ δ) :
    RetainedAutonomousTargetAt low high Qf Qr bf br c u δ := by
  classical
  let K := selectedCompactRelativeData Qf Qr bf br 0 c
  have hK : K = ContinuationData.ofStripData A :=
    selectedCompactRelativeData_identity Qf Qr bf br c
  let v : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val :=
    { map := u.map
      atOutput := u.atOutput
      atInput := u.atInput
      atLower := u.atLower
      atUpper := u.atUpper
      smooth := u.smooth
      equation := by
        rw [hK]
        exact u.toContinuation.equation
      finiteEnergy := by
        rw [hK]
        exact u.toContinuation.finiteEnergy }
  have hEnd : ContinuationStripFullEndJets v δ :=
    compactRelative_fullEndJets_of_endpointSupplier Qf Qr bf br (0, c) hEndpoint v
  subst L₀
  subst L₁
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hLow.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hHigh.isSmoothEmbedding
  have hLowBrane : cobordismFixedBoundary_embeddingBrane j₀ = low := by
    cases low
    simp only [j₀, cobordismFixedBoundary_embeddingBrane, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hHighBrane : cobordismFixedBoundary_embeddingBrane j₁ = high := by
    cases high
    simp only [j₁, cobordismFixedBoundary_embeddingBrane, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hLowRange : range ⇑j₀ = low.support := by
    simp only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
  have hHighRange : range ⇑j₁ = high.support := by
    simp only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
  let input' : HamiltonianChord A (range j₀) (range j₁) :=
    ⟨input.val, hLowRange.symm ▸ input.property.1,
      hHighRange.symm ▸ input.property.2.1, input.property.2.2⟩
  let output' : HamiltonianChord A (range j₀) (range j₁) :=
    ⟨output.val, hLowRange.symm ▸ output.property.1,
      hHighRange.symm ▸ output.property.2.1, output.property.2.2⟩
  let v' : ContinuationStrip K (fun _ ↦ range ⇑j₀) (fun _ ↦ range ⇑j₁)
      input'.val output'.val :=
    { map := v.map
      atOutput := v.atOutput
      atInput := v.atInput
      atLower := fun t ↦ hLowRange.symm ▸ v.atLower t
      atUpper := fun t ↦ hHighRange.symm ▸ v.atUpper t
      smooth := v.smooth
      equation := v.equation
      finiteEnergy := v.finiteEnergy }
  have hEnd' : ContinuationStripFullEndJets v' δ := by
    simpa only [ContinuationStripFullEndJets, ContinuationEndJetsAt,
      ContinuationGlobalClosedStripJets, v'] using hEnd
  have hSpecPlus' : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow A 0) input' gapPlus := by
    rw [hLowBrane, hHighBrane]
    exact hSpecPlus
  have hSpecMinus' : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow A 0) output' gapMinus := by
    rw [hLowBrane, hHighBrane]
    exact hSpecMinus
  have hLow' : (hω).isNondegenerate.IsLagrangianEmbedding low.model
      (j₀ : low.carrier → Target) := by
    simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hLow
  have hHigh' : (hω).isNondegenerate.IsLagrangianEmbedding high.model
      (j₁ : high.carrier → Target) := by
    simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hHigh
  obtain ⟨_, P, _, ⟨geometry⟩, hFredholm, _, _⟩ :=
    exists_retainedCompactSectionConstruction_fredholm
      (Qf := Qf) (Qr := Qr) (bf := bf) (br := br) (p₀ := (0, c))
      hLow' hHigh' input' output' v' hWeightPlus hWeightMinus
      hSpecPlus' hSpecMinus' hEnd'
  let G : Jet × Fibre → Fibre →L[ℝ] Fibre := fun x ↦ P.principal ((0, c), x)
  let F : Jet × Fibre → Fibre := fun x ↦ P.zeroth ((0, c), x)
  have hG : ContDiffOn ℝ ∞ G (P.reference.backgroundDomain ×ˢ ball 0 P.reference.tube.radius) :=
    contDiffOn_coeff_freeze (0, c) P.principal_smooth
  have hF : ContDiffOn ℝ ∞ F (P.reference.backgroundDomain ×ˢ ball 0 P.reference.tube.radius) :=
    contDiffOn_coeff_freeze (0, c) P.zeroth_smooth
  have hp : (0, c) ∈ compactNeckNeighborhood (0 : ℝ) := by
    change (0 : ℝ) ∈ Ioo (0 - 1) (0 + 1)
    constructor <;> norm_num
  obtain ⟨r, hr, hrP, hReal⟩ :=
    exists_restrictedAutonomousRealization (input := input) (output := output)
      P.reference geometry low high hLowBrane hHighBrane rfl rfl hK
      hWeightPlus.1 G F hG hF
      (P.principal_native (0, c) hp) (P.zeroth_native (0, c) hp)
  let T := P.reference.tube.withSmallerRadius r hr hrP
  have hGs : ContDiffOn ℝ ∞ G (P.reference.backgroundDomain ×ˢ ball 0 T.radius) :=
    hG.mono (prod_mono le_rfl (ball_subset_ball hrP))
  have hFs : ContDiffOn ℝ ∞ F (P.reference.backgroundDomain ×ˢ ball 0 T.radius) :=
    hF.mono (prod_mono le_rfl (ball_subset_ball hrP))
  have hLinearization :
      T.spatialLinearization P.reference.background P.reference.backgroundDomain
        P.reference.backgroundDomain_open G F hGs hFs = P.linearization := by
    have hRestrict := P.reference.tube.withSmallerRadius_spatialLinearization r hr hrP
      P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
      G F hG hF P.reference.background_mem
    simpa only [RetainedCompactSectionConstruction.linearization] using hRestrict
  refine ⟨j₀, j₁, v', P, r, hr, hrP, hK, hLowBrane, hHighBrane,
    rfl, ⟨geometry⟩, hReal, ?_, hLinearization, hFredholm⟩
  exact (P.reference.tube.withSmallerRadius_map_eq r hr hrP T.zero_mem_region).trans
    P.reference.map_zero

/-- The same retained packet supplies the literal target tuple expected
by the arbitrary-Hamiltonian spatial-chart independence consumer. -/
theorem exists_originalAutonomousSectionRealized_fredholm
    (low high : BraneData Model Target)
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (hω).isNondegenerate.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : (hω).isNondegenerate.IsLagrangianEmbedding high.model high.embedding)
    {A B : StripData Form}
    (Qf : CompactContinuationFamily (E := Edge) A B)
    (Qr : CompactContinuationFamily (E := Edge) B A)
    (bf br c : HilbertParameters)
    {L₀ L₁ : Set Target} (hlow : low.support = L₀) (hhigh : high.support = L₁)
    {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output)
    {δ gapPlus gapMinus : ℝ}
    (hWeightPlus : AdmissibleWeight δ gapPlus)
    (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization A low high (chordFlow A 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization A low high (chordFlow A 0) output gapMinus)
    (hEndpoint : EndpointEndJets A L₀ L₁ δ) :
    ∃ (planes : Bool → ℝ → Submodule ℝ Fibre)
      (T : SpatialStripTube Model (M := Target) δ planes)
      (background : Point →ᵇ Jet) (U : Set Jet) (hU : IsOpen U)
      (G : Jet × Fibre → Fibre →L[ℝ] Fibre) (F : Jet × Fibre → Fibre)
      (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
      (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius)),
      background ∈ boundedCompositionDomain U ∧
      (T.spatialSectionChart background U hU G F hG hF A input output).SectionRealized
        A input output low high ∧
      T.map 0 = u.map ∧
      (T.spatialLinearization background U hU G F hG hF).IsFredholm := by
  obtain ⟨j₀, j₁, v, P, r, hr, hrP, _, _, _, _, _, hReal, hMap, hLinearization, hFredholm⟩ :=
    exists_originalAutonomousRetainedPacket low high hLow hHigh Qf Qr bf br c
      hlow hhigh u hWeightPlus hWeightMinus hSpecPlus hSpecMinus hEndpoint
  let T := P.reference.tube.withSmallerRadius r hr hrP
  let G : Jet × Fibre → Fibre →L[ℝ] Fibre := fun x ↦ P.principal ((0, c), x)
  let F : Jet × Fibre → Fibre := fun x ↦ P.zeroth ((0, c), x)
  let hG := (contDiffOn_coeff_freeze (0, c) P.principal_smooth).mono
    (prod_mono le_rfl (ball_subset_ball hrP))
  let hF := (contDiffOn_coeff_freeze (0, c) P.zeroth_smooth).mono
    (prod_mono le_rfl (ball_subset_ball hrP))
  refine ⟨P.reference.planes, T, P.reference.background, P.reference.backgroundDomain,
    P.reference.backgroundDomain_open, G, F, hG, hF, P.reference.background_mem,
    hReal, hMap, ?_⟩
  rw [hLinearization]
  exact hFredholm

end OriginalChoice

end JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget
