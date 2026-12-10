module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingAttachment
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected
public import JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# Moving relative sections on the actual retained cylindrical member

The original retained datum, buffered window, full endpoint paths, and
common weight determine the reference tube and the jointly smooth native
section.  The original endpoint certificates discharge full end jets, and
the original embeddings discharge the boundary geometry.  The residual
derivative includes the actual geometric map and inverse-frame motion.

The conclusion distinguishes exact core zeros from completed weak zeros;
it does not assert a completed native smooth atlas or its coverage.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.RelativeIdentityRegularity.Adoption

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 6000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

-- Use the original restricted and product norms explicitly, as in the generic
-- moving section. The supplier's private local bindings do not propagate here.
private local instance movingSelectedAttachmentStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance movingSelectedAttachmentStateParameterNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ ((StripW1p weight boundaryPlanes 4) × Parameter) :=
  Prod.normedSpace

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "TargetLp" => StripLp (E := Fibre) 4
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance movingSelectedAttachmentTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingSelectedAttachmentTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)
local notation "K₀" => compactSupport edge (originalMovedLower G hRef Up hUp a)

variable {forward : Bool}
  (Kplus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Kminus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bplus bminus : HilbertParameters) (p₀ : ℝ × (HilbertParameters × HilbertParameters))
  {input output : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip
    (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2)
    (lowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward p₀.1)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)

/-- The native section statement for the same selected moving relative
family.  Its chart carries both complete chords and exact trace geometry;
all displayed residuals use the literal original `translatedData`. -/
def RetainedMovingNativeSectionAt (δ : ℝ) : Prop :=
  ∃ (C : RetainedMovingReferenceReadout hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ)
    (Ψ : StripW1p δ C.planes 4 × Parameter → TargetLp)
    (L : StripW1p δ C.planes 4 →L[ℝ] TargetLp)
    (Bparam : Parameter →L[ℝ] TargetLp),
    @ContDiffOn ℝ _ (StripW1p δ C.planes 4 × Parameter) _
      (by
        letI : NormedSpace ℝ (StripW1p δ C.planes 4) :=
          Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p δ C.planes 4)
        exact Prod.normedSpace) TargetLp _ _ (∞ : ℕ∞ω)
      Ψ (C.tube.region ×ˢ (univ : Set Parameter)) ∧
    Ψ (0, p₀) = 0 ∧
    HasFDerivAt (fun b ↦ Ψ (b, p₀)) L 0 ∧
    HasFDerivAt Ψ (L.coprod Bparam) (0, p₀) ∧
    (∀ b : StripW1p δ C.planes 4, L b =ᵐ[ν] fun z ↦
      (b.val z).2.1 +
        (relativeMovingTube WB forward C.tube p₀.1 p₀.1).continuationPrincipalInFrame
          (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2) z 0 (b.val z).2.2 +
      fderiv ℝ ((relativeMovingTube WB forward C.tube p₀.1 p₀.1).continuationZerothResidualInFrame
        (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2) z) 0 (b.val z).1) ∧
    (∀ q : Parameter, Bparam q =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
      fderiv ℝ (fun r : Parameter ↦
        ((relativeMovingTube WB forward C.tube p₀.1 r.1).frame 0 z : Fibre ≃L[ℝ] Fibre)
          (continuationNativeResidual (translatedData Kplus.family Kminus.family bplus bminus r.1 r.2)
            ((relativeMovingTube WB forward C.tube p₀.1 r.1).map 0) z)) p₀ q) ∧
    (∀ b ∈ C.tube.core, ∀ q ∈ movingNeckNeighborhood p₀.1,
      ContMDiffOn 𝓘(ℝ, Point) Model ∞
        (stripMap ((relativeMovingTube WB forward C.tube p₀.1 q.1).map b)) Floer.closedStrip ∧
      Ψ (b, q) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        (relativeMovingTube WB forward C.tube p₀.1 q.1).frame b z
          (continuationNativeResidual (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2)
            ((relativeMovingTube WB forward C.tube p₀.1 q.1).map b) z)) ∧
    (∀ b ∈ C.tube.core, ∀ q ∈ movingNeckNeighborhood p₀.1,
      Ψ (b, q) = 0 ↔ ∀ z ∈ Floer.openStrip,
        continuationNativeResidual (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2)
          ((relativeMovingTube WB forward C.tube p₀.1 q.1).map b) z = 0) ∧
    (∀ b ∈ C.tube.region, ∀ q ∈ movingNeckNeighborhood p₀.1,
      Ψ (b, q) = 0 → ∀ᵐ z ∂ν, let ξ := C.tube.fullBoundedValue b z
        SpatialStripTube.coordinateWeakDerivative b z (1, 0) +
          (relativeMovingTube WB forward C.tube p₀.1 q.1).continuationPrincipalInFrame
            (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2) z ξ
              (SpatialStripTube.coordinateWeakDerivative b z (0, 1)) +
          (relativeMovingTube WB forward C.tube p₀.1 q.1).continuationZerothResidualInFrame
            (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2) z ξ = 0)

/-- Construct the actual selected moving section from the original
retained spectral-rate certificates, with no supplied reference chart,
coefficient formulas, smoothness proof, readback, or full-end-jet premise. -/
theorem exists_retainedMovingRelative_nativeContinuationSection
    {δ : ℝ} (hδ : 0 ≤ δ)
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ) :
    RetainedMovingNativeSectionAt hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ := by
  obtain ⟨P⟩ := genericChosen hQ W s p b
    Kplus Kminus bplus bminus p₀ u hδ outgoing incoming
  exact ⟨P.reference,P.sectionMap,P.stateDerivative,P.parameterDerivative,P.properties⟩

variable {δ : ℝ} (S : RetainedSelectionWindows hQ W p δ)
  (hStage : SelectedStageParameterRegular hQ W S s b)
  (hIncoming : forward = false → edge ∉ s) (hδ : 0 ≤ δ)
  (outgoing : EdgeMemberSpectralRateWeight hQ W s
    (contDiff_cylindricalTestProfile
      (NativeCylindricalAdmissible.bufferedWindow W).H
      ((NativeCylindricalAdmissible.bufferedWindow W).C + 1)) δ)
  (incoming : EdgeMemberSpectralRateWeight hQ W s
    (contDiff_cylindricalTestProfile
      (NativeCylindricalAdmissible.bufferedWindow W).H
      (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2)) δ)

/-- The actual local section choice on an already retained regular cylindrical
member. At zero neck this calls the prescribed-reference producer on the
original cylindrical certificate; at nonzero neck it uses the generic
producer. The full native property packet is retained for later atlas work.
The older generic theorem above remains available for arbitrary members. -/
def retainedMovingSection_at_regularMember :
    NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus p₀ u δ :=
  select_retainedStageSection hQ W s p b Kplus Kminus
    bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming

include S hStage hIncoming hδ outgoing incoming in
/-- The original section predicate is witnessed by the literal reference,
section and operators of this selected regular-member packet. -/
theorem retainedMovingSection_at_regularMember_native :
    RetainedMovingNativeSectionAt hQ W s p b Kplus Kminus bplus bminus p₀ u δ := by
  let P := retainedMovingSection_at_regularMember hQ W s p b
    Kplus Kminus bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming
  exact ⟨P.reference,P.sectionMap,P.stateDerivative,P.parameterDerivative,P.properties⟩

/-- The identity state derivative of the active selected regular-member
section is onto at the original weight. This compares the actual displayed
section, with no compatibility or target-Fredholm premise. -/
theorem retainedMovingSection_at_regularMember_identity_regular (hp₀ : p₀.1 = 0) :
    let P := retainedMovingSection_at_regularMember hQ W s p b
      Kplus Kminus bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming
    Surjective (fderiv ℝ
      (fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,p₀)) 0) :=
  selectedSection_identity_stateDerivative hQ W s p b Kplus Kminus
    bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming hp₀

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
