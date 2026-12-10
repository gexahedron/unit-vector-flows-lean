module

public import JainFirst.Unconditional.RelativeContinuationUniversal.GeometricFredholm
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingCoefficients
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected
import all Mathlib.Basic.Real.Basic
import all Mathlib.Basic.Complex.Basic
import all JainFirst.Native.SpatialRelativeSection
import all JainFirst.Analysis.RelativeJetSection
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# One retained coefficient construction with same-section conditional onto

The selected reference and its coefficient tuple determine a literal moving
relative section. At a positive neck, its full derivative is onto when the
derivative in the state and neck variables of that same section is Fredholm.

The reference and coefficient APIs are the exact merged PR #173 sources at
b9cd2770ab2b6aaa0ac107a113eb9b21ccc2a14c. One application of the selected
reference producer and one application of the coefficient producer retain
C/G/F together. The section below is a literal definition from that tuple; they are never selected as independent existential witnesses.

The native conclusions below reuse the existing smooth-core realization. The
only Fredholm obligation is the fixed-relative state-plus-real-neck derivative
of this identical section, inside the existential witness scope. No smooth
recovery, native atlas, geometric Fredholm fact, regular parameter or weight
is produced here.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationUniversal

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Pairwise.NativeRelativeContinuationUniversal
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 6000000
set_option pp.rawOnError true

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

-- Use the original restricted and product norms explicitly, as in the generic
-- moving section. The supplier's private local bindings do not propagate here.
private local instance retainedConsumerStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance retainedConsumerStateParameterNormedSpace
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

-- Specialize the supplier's canonical finite-jet structures to the retained
-- dart type before the coefficient packet elaborates its concrete product.
public local instance retainedConsumerReferenceJetNormedSpace :
    NormedSpace ℝ (ReferenceJet (RemainingDart edge)) := by
  let _ : NormedSpace ℝ (ReferenceFeature (RemainingDart edge)) := by
    unfold ReferenceFeature CobordismFixedBoundaryFeatures
    infer_instance
  let _ : SMulCommClass ℝ ℝ (ReferenceFeature (RemainingDart edge)) :=
    smulCommClass_self ℝ (ReferenceFeature (RemainingDart edge))
  let _ : Module ℝ (Point →L[ℝ] ReferenceFeature (RemainingDart edge)) :=
    ContinuousLinearMap.module
  let _ : NormedSpace ℝ (Point →L[ℝ] ReferenceFeature (RemainingDart edge)) :=
    ContinuousLinearMap.toNormedSpace
  exact Prod.normedSpace

public local instance retainedConsumerReferenceJetFibreNormedSpace :
    NormedSpace ℝ (ReferenceJet (RemainingDart edge) × Fibre) :=
  Prod.normedSpace

public local instance retainedConsumerCoefficientDomainNormedSpace :
    NormedSpace ℝ (Parameter × (ReferenceJet (RemainingDart edge) × Fibre)) :=
  Prod.normedSpace

local instance retainedConsumerTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance retainedConsumerTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W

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

/-- Retain one actual reference and the coefficients constructed for exactly
its tube, feature jet, domain, radius and original translated family. -/
structure RetainedMovingCoefficientPacket (δ : ℝ) where
  reference : RetainedMovingReferenceReadout hQ W s p b
    Kplus Kminus bplus bminus p₀ u δ
  principal : Parameter × (ReferenceJet RD × Fibre) → Fibre →L[ℝ] Fibre
  zeroth : Parameter × (ReferenceJet RD × Fibre) → Fibre
  principal_smooth : ContDiffOn ℝ ∞ principal
    (univ ×ˢ (reference.backgroundDomain ×ˢ ball (0 : Fibre) reference.tube.radius))
  zeroth_smooth : ContDiffOn ℝ ∞ zeroth
    (univ ×ˢ (reference.backgroundDomain ×ˢ ball (0 : Fibre) reference.tube.radius))
  principal_native : ∀ q ∈ movingNeckNeighborhood p₀.1, ∀ z ∈ openStrip,
    ∀ x ∈ ball (0 : Fibre) reference.tube.radius,
    principal (q, reference.background z, x) =
      (relativeMovingTube WB forward reference.tube p₀.1 q.1).continuationPrincipalInFrame
        (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2) z x
  zeroth_native : ∀ q ∈ movingNeckNeighborhood p₀.1, ∀ z ∈ openStrip,
    ∀ x ∈ ball (0 : Fibre) reference.tube.radius,
    zeroth (q, reference.background z, x) =
      (relativeMovingTube WB forward reference.tube p₀.1 q.1).continuationZerothResidualInFrame
        (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2) z x

namespace RetainedMovingCoefficientPacket

variable {hQ W s p b Kplus Kminus bplus bminus p₀ u} {δ : ℝ}
  (P : RetainedMovingCoefficientPacket hQ W s p b
    Kplus Kminus bplus bminus p₀ u δ)

/-- The section is defined from the retained tuple, not supplied as a separate
existential map whose identification would require another theorem. -/
def sectionMap : StripW1p δ P.reference.planes 4 × Parameter → TargetLp :=
  P.reference.tube.spatialRelativeSection
    P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
    p₀ P.principal P.zeroth P.principal_smooth P.zeroth_smooth (|p₀.1| + 3)

set_option diagnostics true in
/-- Consume the exact state-plus-neck Fredholm premise for this packet's
literal section. Both original Hilbert coordinates are fixed in the premise. -/
theorem section_onto_of_geometricFredholm (hT : 0 < p₀.1)
    (hGeo : (fderiv ℝ
      (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
        P.sectionMap (q.1, (q.2, p₀.2)))
      ((0 : StripW1p δ P.reference.planes 4), p₀.1)).IsFredholm) :
    Surjective (fderiv ℝ P.sectionMap ((0 : StripW1p δ P.reference.planes 4), p₀)) := by
  dsimp only [RetainedMovingCoefficientPacket.sectionMap] at hGeo ⊢
  have hOnto := retained_moving_section_surjective_of_geometricFredholm
    (δ := δ) (planes := P.reference.planes)
    (Z := ReferenceJet (RemainingDart edge)) hQ W
    Kplus Kminus bplus bminus P.reference.tube p₀ u P.reference.map_zero
    P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
    P.principal P.zeroth P.principal_smooth P.zeroth_smooth
    P.reference.background_mem P.principal_native P.zeroth_native hT hGeo
  exact hOnto

end RetainedMovingCoefficientPacket

/-- Construct one selected reference and one coefficient tuple. The native
realization and the conditional onto conclusion refer to its literal section.
No independently chosen existential section is identified with this one. -/
theorem exists_retained_coefficientPacket_native_and_conditionalOnto
    {δ : ℝ} (hδ : 0 ≤ δ)
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ)
    (hT : 0 < p₀.1) :
    ∃ P : RetainedMovingCoefficientPacket hQ W s p b
        Kplus Kminus bplus bminus p₀ u δ,
      @ContDiffOn ℝ _ (StripW1p δ P.reference.planes 4 × Parameter) _
        (by
          letI : NormedSpace ℝ (StripW1p δ P.reference.planes 4) :=
            Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p δ P.reference.planes 4)
          exact Prod.normedSpace) TargetLp _ _ (∞ : ℕ∞ω)
        P.sectionMap (P.reference.tube.region ×ˢ (univ : Set Parameter)) ∧
      P.sectionMap (0, p₀) = 0 ∧
      (∀ v ∈ P.reference.tube.core, ∀ q ∈ movingNeckNeighborhood p₀.1,
        ContMDiffOn 𝓘(ℝ, Point) Model ∞
          (stripMap ((relativeMovingTube WB forward P.reference.tube p₀.1 q.1).map v))
          Floer.closedStrip ∧
        P.sectionMap (v, q) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
          (relativeMovingTube WB forward P.reference.tube p₀.1 q.1).frame v z
            (continuationNativeResidual
              (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2)
              ((relativeMovingTube WB forward P.reference.tube p₀.1 q.1).map v) z)) ∧
      ((fderiv ℝ
        (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
          P.sectionMap (q.1, (q.2, p₀.2)))
        ((0 : StripW1p δ P.reference.planes 4), p₀.1)).IsFredholm →
        Surjective (fderiv ℝ P.sectionMap ((0 : StripW1p δ P.reference.planes 4), p₀))) := by
  obtain ⟨C⟩ := exists_retainedMovingReferenceReadout hQ W s p b
    Kplus Kminus bplus bminus p₀ u hδ outgoing incoming
  have hform : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)).isNondegenerate
  obtain ⟨Gcoef, Fcoef, hGcoef, hFcoef, hGnative, hFnative⟩ :=
    moving_coefficients_of_retained_readout WB forward hform
      Kplus.family Kminus.family bplus bminus C.tube p₀.1
      C.readout C.readout_smooth C.clock C.clock_smooth C.feature
      C.feature_smooth C.clock_eq C.readout_eq C.background C.backgroundDomain
      C.background_mem C.background_jet C.coefficientDomain
  let P : RetainedMovingCoefficientPacket hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ :=
    { reference := C
      principal := Gcoef
      zeroth := Fcoef
      principal_smooth := hGcoef
      zeroth_smooth := hFcoef
      principal_native := hGnative
      zeroth_native := hFnative }
  obtain ⟨hSmooth, _, hCore, _, _⟩ :=
    moving_section_realizes WB forward Kplus.family Kminus.family bplus bminus
      C.tube p₀ u C.map_zero C.background C.backgroundDomain C.backgroundDomain_open
      Gcoef Fcoef hGcoef hFcoef C.background_mem hGnative hFnative
  obtain ⟨hZero, _, _, _⟩ :=
    moving_section_jointAtCenter WB forward Kplus.family Kminus.family bplus bminus
      C.tube p₀ u C.map_zero C.background C.backgroundDomain C.backgroundDomain_open
      Gcoef Fcoef hGcoef hFcoef C.background_mem hGnative hFnative
  exact ⟨P, hSmooth, hZero, hCore, fun hGeo ↦ P.section_onto_of_geometricFredholm hT hGeo⟩

end JainFirst.Pairwise.NativeRelativeContinuationUniversal
