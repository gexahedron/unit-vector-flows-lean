module

public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingAttachment
public import JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients
import all JainFirst.Unconditional.RelativeContinuationFredholm.MovingAttachment
import all JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients
import all Mathlib.Basic.Real.Basic
import all Mathlib.Basic.Complex.Basic
import all JainFirst.Native.SpatialRelativeSection
import all JainFirst.Analysis.RelativeJetSection
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# One original retained coefficient packet with native and Fredholm attachments

This adapter makes one upstream choice from the existing
native/Fredholm construction. Its coefficient projection has exactly the original
universal packet type. Native properties, the state operator, the actual real-neck
derivative and positive-neck onto-ness all concern its literal sectionMap.

This does not prove a statement about an independently selected old packet, change
the zero-centred identity selector, construct a native atlas, or choose charts
continuously. Positive-centred local consumers must adopt this packet before
separating its properties.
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

open JainFirst.Unconditional.RelativeContinuationFredholm

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

-- Use the original restricted and product norms explicitly, as in the generic
-- moving section. The supplier's private local bindings do not propagate here.
private local instance samePacketStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance samePacketStateParameterNormedSpace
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
private local instance samePacketReferenceJetNormedSpace :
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

private local instance samePacketReferenceJetFibreNormedSpace :
    NormedSpace ℝ (ReferenceJet (RemainingDart edge) × Fibre) :=
  Prod.normedSpace

private local instance samePacketCoefficientDomainNormedSpace :
    NormedSpace ℝ (Parameter × (ReferenceJet (RemainingDart edge) × Fibre)) :=
  Prod.normedSpace

local instance samePacketTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance samePacketTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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

namespace RetainedMovingCoefficientPacket

variable {hQ W s p b Kplus Kminus bplus bminus p₀ u} {δ : ℝ}
  (P : RetainedMovingCoefficientPacket hQ W s p b
    Kplus Kminus bplus bminus p₀ u δ)

/-- The state operator with exactly this packet's reference and coefficient
functions. No additional operator or frame is selected. -/
def stateLinearization : StripW1p δ P.reference.planes 4 →L[ℝ] TargetLp :=
  P.reference.tube.spatialLinearization
    P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
    (fun x ↦ P.principal (p₀, x)) (fun x ↦ P.zeroth (p₀, x))
    (contDiffOn_coeff_freeze p₀ P.principal_smooth)
    (contDiffOn_coeff_freeze p₀ P.zeroth_smooth)

end RetainedMovingCoefficientPacket

/-- A strengthening of one original universal packet. The nine native clauses
are the unchanged full original predicate, at this packet's literal section and
state operator. The two Fredholm fields are outputs, never caller premises. -/
structure RetainedMovingNativeFredholmPacket (δ : ℝ) where
  coefficients : RetainedMovingCoefficientPacket hQ W s p b
    Kplus Kminus bplus bminus p₀ u δ
  parameterDerivative : Parameter →L[ℝ] TargetLp
  native : RetainedMovingNativeSectionFor hQ W s p b
    Kplus Kminus bplus bminus p₀ u coefficients.reference
    coefficients.sectionMap coefficients.stateLinearization parameterDerivative
  stateFredholm : coefficients.stateLinearization.IsFredholm
  geometricFredholm : (fderiv ℝ
    (fun q : StripW1p δ coefficients.reference.planes 4 × ℝ ↦
      coefficients.sectionMap (q.1, (q.2, p₀.2)))
    ((0 : StripW1p δ coefficients.reference.planes 4), p₀.1)).IsFredholm

/-- Package the single native/Fredholm tuple as the original universal packet.
This invokes the strong constructor once. No reference or coefficient producer
is invoked afterwards, and no equality of independent choices is asserted. -/
theorem exists_retainedMovingNativeFredholmPacket
    {δ : ℝ}
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ) :
    Nonempty (RetainedMovingNativeFredholmPacket hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ) := by
  obtain ⟨C, Gcoef, Fcoef, hG, hF, hGn, hFn, Bparam, hNative, hFred, hGeo⟩ :=
    exists_retainedMovingNativeSection_fredholm hQ W s p b
      Kplus Kminus bplus bminus p₀ u outgoing incoming
  let P : RetainedMovingCoefficientPacket hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ :=
    { reference := C
      principal := Gcoef
      zeroth := Fcoef
      principal_smooth := hG
      zeroth_smooth := hF
      principal_native := hGn
      zeroth_native := hFn }
  exact ⟨{ coefficients := P
           parameterDerivative := Bparam
           native := hNative
           stateFredholm := hFred
           geometricFredholm := hGeo }⟩

namespace RetainedMovingNativeFredholmPacket

variable {hQ W s p b Kplus Kminus bplus bminus p₀ u} {δ : ℝ}
  (A : RetainedMovingNativeFredholmPacket hQ W s p b
    Kplus Kminus bplus bminus p₀ u δ)

include A in
/-- Compatibility with the original native-section API is a projection from
this one packet. No new existential producer or choice is used. -/
theorem to_nativeSectionAt :
    RetainedMovingNativeSectionAt hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ := by
  exact ⟨A.coefficients.reference, A.coefficients.sectionMap,
    A.coefficients.stateLinearization, A.parameterDerivative, A.native⟩

/-- The original universal consumer's complete native/conditional conclusion,
now for the coefficient projection of this one strengthened packet. -/
theorem native_and_conditionalOnto (hT : 0 < p₀.1) :
    let P := A.coefficients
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
  rcases A.native with
    ⟨hSmooth, hZero, _hState, _hTotal, _hNativeState, _hNativeParameter,
      hCore, _hCoreZero, _hWeak⟩
  exact ⟨hSmooth, hZero, hCore,
    fun hGeo ↦ A.coefficients.section_onto_of_geometricFredholm hT hGeo⟩

/-- Onto-ness at a positive centre is obtained by discharging the existing
same-section consumer with this very packet's proven real-neck derivative. -/
theorem section_onto (hT : 0 < p₀.1) :
    Surjective (fderiv ℝ A.coefficients.sectionMap
      ((0 : StripW1p δ A.coefficients.reference.planes 4), p₀)) := by
  exact A.coefficients.section_onto_of_geometricFredholm hT A.geometricFredholm

end RetainedMovingNativeFredholmPacket

/-- The one upstream local choice for a positive-centred chart. The construction
also exists at zero, but it does not replace the original identity adoption.
All positive-centred native and universal applications project this same value. -/
def retainedMovingNativeFredholmPacket
    {δ : ℝ}
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ) :
    RetainedMovingNativeFredholmPacket hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ :=
  Classical.choice (exists_retainedMovingNativeFredholmPacket hQ W s p b
    Kplus Kminus bplus bminus p₀ u outgoing incoming)

/-- Executable positive-centred adoption: all nine native clauses, state
Fredholmness, the literal fixed-relative real-neck derivative and onto-ness
are conclusions about one chosen A and its one original packet P. -/
theorem retainedMovingNativeFredholmPacket_native_and_geometric_and_onto
    {δ : ℝ}
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ)
    (hT : 0 < p₀.1) :
    let A := retainedMovingNativeFredholmPacket hQ W s p b
      Kplus Kminus bplus bminus p₀ u outgoing incoming
    let P := A.coefficients
    RetainedMovingNativeSectionFor hQ W s p b
      Kplus Kminus bplus bminus p₀ u P.reference
      P.sectionMap P.stateLinearization A.parameterDerivative ∧
    P.stateLinearization.IsFredholm ∧
    (fderiv ℝ (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
      P.sectionMap (q.1, (q.2, p₀.2)))
      ((0 : StripW1p δ P.reference.planes 4), p₀.1)).IsFredholm ∧
    Surjective (fderiv ℝ P.sectionMap
      ((0 : StripW1p δ P.reference.planes 4), p₀)) := by
  let A := retainedMovingNativeFredholmPacket hQ W s p b
    Kplus Kminus bplus bminus p₀ u outgoing incoming
  exact ⟨A.native, A.stateFredholm, A.geometricFredholm, A.section_onto hT⟩

end JainFirst.Pairwise.NativeRelativeContinuationUniversal
