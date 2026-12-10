module

public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceAdoption
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingSelected
public import JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedMovingIdentity
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingAttachment
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected
public import JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.ContinuationCore

/-!
# Retained local sections with the original identity chart

One actual package retains the reference, section, state and parameter
derivatives, and all nine native property blocks. At neck zero it extracts
the original regular cylindrical certificate, builds Q, and invokes the
prescribed-reference producer. At nonzero neck it uses the generic producer.

The selected-attachment module exports this actual choice at each native
centre. The identity derivative belongs to that same retained local section.
Both branches now retain Fredholmness of that literal state derivative:
the zero branch uses its original cylindrical certificate and the generic
branch uses the actual relative Fredholm construction on one shared reference.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeIdentityRegularity.Adoption

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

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
local notation "Feature" => ReferenceFeature RD
local notation "Jet" => ReferenceJet RD

-- These are the original finite product structures of the retained readout.
private local instance identityFredholmFeatureNormedSpace : NormedSpace ℝ Feature := by
  unfold ReferenceFeature CobordismFixedBoundaryFeatures
  infer_instance
private local instance identityFredholmDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
private local instance identityFredholmJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
-- Register the same scalar projections for the two finite-dimensional targets.
public local instance identityFredholmDerivativeModule : Module ℝ (Point →L[ℝ] Feature) :=
  (identityFredholmDerivativeNormedSpace (edge := edge)).toModule
public local instance identityFredholmJetModule : Module ℝ Jet :=
  (identityFredholmJetNormedSpace (edge := edge)).toModule
private local instance identityFredholmJetFinite : FiniteDimensional ℝ Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact Module.Finite.prod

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

/-- One actual choice of all witnesses in the peer's original local section. -/
structure NativeSectionChosen (δ : ℝ) where
  reference : RetainedMovingReferenceReadout hQ W s p b
    Kplus Kminus bplus bminus p₀ u δ
  sectionMap : StripW1p δ reference.planes 4 × Parameter → TargetLp
  stateDerivative : StripW1p δ reference.planes 4 →L[ℝ] TargetLp
  parameterDerivative : Parameter →L[ℝ] TargetLp
  properties :
    @ContDiffOn ℝ _ (StripW1p δ reference.planes 4 × Parameter) _
      (by
        letI : NormedSpace ℝ (StripW1p δ reference.planes 4) :=
          Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p δ reference.planes 4)
        exact Prod.normedSpace) TargetLp _ _ (∞ : ℕ∞ω)
      sectionMap (reference.tube.region ×ˢ (univ : Set Parameter)) ∧
    sectionMap (0, p₀) = 0 ∧
    HasFDerivAt (fun b ↦ sectionMap (b, p₀)) stateDerivative 0 ∧
    HasFDerivAt sectionMap (stateDerivative.coprod parameterDerivative) (0, p₀) ∧
    (∀ b : StripW1p δ reference.planes 4, stateDerivative b =ᵐ[ν] fun z ↦
      (b.val z).2.1 +
        (relativeMovingTube WB forward reference.tube p₀.1 p₀.1).continuationPrincipalInFrame
          (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2) z 0 (b.val z).2.2 +
      fderiv ℝ ((relativeMovingTube WB forward reference.tube p₀.1 p₀.1).continuationZerothResidualInFrame
        (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2) z) 0 (b.val z).1) ∧
    (∀ q : Parameter, parameterDerivative q =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
      fderiv ℝ (fun r : Parameter ↦
        ((relativeMovingTube WB forward reference.tube p₀.1 r.1).frame 0 z : Fibre ≃L[ℝ] Fibre)
          (continuationNativeResidual (translatedData Kplus.family Kminus.family bplus bminus r.1 r.2)
            ((relativeMovingTube WB forward reference.tube p₀.1 r.1).map 0) z)) p₀ q) ∧
    (∀ b ∈ reference.tube.core, ∀ q ∈ movingNeckNeighborhood p₀.1,
      ContMDiffOn 𝓘(ℝ, Point) Model ∞
        (stripMap ((relativeMovingTube WB forward reference.tube p₀.1 q.1).map b)) Floer.closedStrip ∧
      sectionMap (b, q) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        (relativeMovingTube WB forward reference.tube p₀.1 q.1).frame b z
          (continuationNativeResidual (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2)
            ((relativeMovingTube WB forward reference.tube p₀.1 q.1).map b) z)) ∧
    (∀ b ∈ reference.tube.core, ∀ q ∈ movingNeckNeighborhood p₀.1,
      sectionMap (b, q) = 0 ↔ ∀ z ∈ Floer.openStrip,
        continuationNativeResidual (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2)
          ((relativeMovingTube WB forward reference.tube p₀.1 q.1).map b) z = 0) ∧
    (∀ b ∈ reference.tube.region, ∀ q ∈ movingNeckNeighborhood p₀.1,
      sectionMap (b, q) = 0 → ∀ᵐ z ∂ν, let ξ := reference.tube.fullBoundedValue b z
        SpatialStripTube.coordinateWeakDerivative b z (1, 0) +
          (relativeMovingTube WB forward reference.tube p₀.1 q.1).continuationPrincipalInFrame
            (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2) z ξ
              (SpatialStripTube.coordinateWeakDerivative b z (0, 1)) +
          (relativeMovingTube WB forward reference.tube p₀.1 q.1).continuationZerothResidualInFrame
            (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2) z ξ = 0)

  /-- The literal state derivative of this same section is Fredholm. -/
  stateFredholm : stateDerivative.IsFredholm

/-- The nonzero branch retains the complete native section on the same
reference supplied by the actual Fredholm construction. The prescribed-reference
producer may select its own finite presentation, but its displayed state formula
identifies its operator with the Fredholm operator on this identical completion. -/
theorem genericChosen {δ : ℝ} (hδ : 0 ≤ δ)
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ) :
    Nonempty (NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus p₀ u δ) := by
  clear hδ
  obtain ⟨C,Gcoef,Fcoef,hG,hF,hGn,hFn,_,_,_,hFred,_⟩ :=
    JainFirst.Unconditional.RelativeContinuationFredholm.exists_retainedMovingRelativeSection_fredholm
      hQ W s p b Kplus Kminus bplus bminus p₀ u outgoing incoming
  have hform : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)).isNondegenerate
  obtain ⟨Ψ,L,B,hProperties⟩ :=
    movingRelative_nativeContinuationSection_at_reference WB forward hform
      Kplus.family Kminus.family bplus bminus p₀
      (lowerEmbedding G φ edge P₀ (profile_smooth WB forward 0 chordStart))
      (upperEmbedding edge hR s) K₀ u C
  let L₀ := C.tube.spatialLinearization C.background C.backgroundDomain
    C.backgroundDomain_open (fun x ↦ Gcoef (p₀,x)) (fun x ↦ Fcoef (p₀,x))
    (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
  have hNative := moving_stateDerivative_native WB forward Kplus.family Kminus.family
    bplus bminus C.tube p₀ u C.map_zero C.background C.backgroundDomain
    C.backgroundDomain_open Gcoef Fcoef hG hF C.background_mem hGn hFn
  have hSame : L = L₀ := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    exact (hProperties.2.2.2.2.1 x).trans (hNative x).symm
  have hFredholm : L.IsFredholm := hSame.symm ▸ hFred
  exact ⟨⟨C,Ψ,L,B,hProperties,hFredholm⟩⟩

/-- Retag only equal boundary carriers. The complete chord map is literal. -/
def zeroNeckChord
    (x : HamiltonianChord Datum
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
      (upperBrane edge hR s).support) :
    HamiltonianChord Datum
      (cobordismFixedBoundaryLower (profile WB forward 0 chordStart) K₀)
      (cobordismFixedBoundaryUpper hR (remainingStage edge s)) :=
  ⟨x.val, by
    have hLower :
        NativeCylindricalSelectedComparison.movingLowerTrack
          G edge hRef Up hUp WB a forward chordStart =
        cobordismFixedBoundaryLower (profile WB forward 0 chordStart) K₀ := by
      simpa only [lowerTrack] using
        (lowerTrack_zero G edge hRef Up hUp WB a forward chordStart).symm
    exact ⟨hLower ▸ x.property.1,
      (upperBrane_support edge hR s) ▸ x.property.2.1,x.property.2.2⟩⟩

/-- Every native solution on the actual zero-neck tracks gives the same-map
ordinary strip and the same full chord paths. -/
def zeroNeckOrdinaryStrip
    (c : Λ × Λ)
    (u₀ : ContinuationStrip
      (translatedData Kplus.family Kminus.family bplus bminus 0 c)
      (lowerTrack G edge hRef Up hUp WB a forward 0)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val) :
    Strip Datum (zeroNeckChord hQ W s p b input)
      (zeroNeckChord hQ W s p b output) where
  map := u₀.map
  atOutput := u₀.atOutput
  atInput := u₀.atInput
  atLower t := by
    have hp : profile WB forward 0 t = profile WB forward 0 chordStart := by
      simp only [profile,compactClock_zero]
    simpa only [lowerTrack,hp] using u₀.atLower t
  atUpper t := by
    simpa only [upperBrane_support] using u₀.atUpper t
  smooth := u₀.smooth
  equation z hz := by
    change stripResidual Datum u₀.map z = 0
    rw [← identity_residual]
    have heq := u₀.equation z hz
    change continuationNativeResidual
      (translatedData Kplus.family Kminus.family bplus bminus 0 c) u₀.map z = 0 at heq
    simpa only [translatedData_zero] using heq
  finiteEnergy := by
    have hDensity :
        continuationDensity (ContinuationData.ofStripData Datum) u₀.map =
          stripDensity Datum u₀.map :=
      funext (identity_density Datum u₀.map)
    have hEnergy : IntegrableOn
        (continuationDensity (ContinuationData.ofStripData Datum) u₀.map) Floer.openStrip := by
      simpa only [translatedData_zero] using u₀.finiteEnergy
    rw [hDensity] at hEnergy
    exact hEnergy

/-- Actual zero-neck producer: obtain the original certificate once, construct
its finite Q, and use exactly that reference in the full peer producer.
The returned operator is identified with the original certified operator. -/
theorem zeroChosen
    (c : Λ × Λ)
    (u₀ : ContinuationStrip
      (translatedData Kplus.family Kminus.family bplus bminus 0 c)
      (lowerTrack G edge hRef Up hUp WB a forward 0)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
    {r η δ : ℝ}
    (sel : RetainedMemberSelection hQ W (profile_smooth WB forward 0 chordStart)
      p s b r η)
    (hReg : RetainedProfileRegular hQ W (profile_smooth WB forward 0 chordStart)
      p s b sel δ)
    (hδ : 0 ≤ δ) :
    ∃ P : NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus (0,c) u₀ δ,
      Surjective P.stateDerivative := by
  let v := zeroNeckOrdinaryStrip hQ W s p b Kplus Kminus bplus bminus c u₀
  let jLo := lowerEmbedding G φ edge P₀ (profile_smooth WB forward 0 chordStart)
  let jHi := upperEmbedding edge hR s
  let hRangeLo := lowerEmbedding_range G φ edge P₀
    (profile_smooth WB forward 0 chordStart)
  let hRangeHi := upperEmbedding_range edge hR s
  let F₀ := (CrossBlock.family RD jLo jHi hRangeLo hRangeHi sel v).frame
  let T₀ := (CrossBlock.family RD jLo jHi hRangeLo hRangeHi sel v).tube
  let hLo := CrossBlock.lower_mem_range RD jLo hRangeLo v
  let hHi := CrossBlock.upper_mem_range RD jHi hRangeHi v
  obtain ⟨C,hCertificate,hOnto⟩ := hReg.2.2 v
  obtain ⟨Q⟩ := exists_certifiedIdentityReference C
  have hjLo (t : ChordInterval) :
      range jLo = cobordismFixedBoundaryLower (profile WB forward 0 t) K₀ := by
    rw [lowerEmbedding_range]
    have hp : profile WB forward 0 chordStart = profile WB forward 0 t := by
      simp only [profile,compactClock_zero]
    rw [hp,originalMovedLower]
  let R₀ : RetainedMovingReferenceReadout hQ W s p b
      Kplus Kminus bplus bminus (0,c) u₀ δ :=
    certifiedReference_as_movingReference WB forward jLo jHi K₀ hjLo u₀
      F₀ T₀ hLo hHi C Q hδ
  have hform : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (NativeCylindricalAdmissible.form_isSymplectic RD).isNondegenerate
  obtain ⟨Ψ,L,B,hSmooth,hZero,hSlice,hJoint,hState,hParam,hCore,hCoreZero,hWeak⟩ :=
    movingRelative_nativeContinuationSection_at_reference WB forward hform
      Kplus.family Kminus.family bplus bminus (0,c) jLo jHi K₀ u₀ R₀
  have hDerivative :
      fderiv ℝ (fun x : StripW1p δ R₀.planes 4 ↦ Ψ (x,(0,c))) 0 = C.linearization :=
    certifiedMovingIdentity_stateDerivative v T₀ hLo hHi WB forward
      Kplus.family Kminus.family bplus bminus C Q Ψ hSmooth.continuousOn
      (fun x hx q hq ↦ (hCore x hx q hq).2)
      (retainedData_hamiltonian_zero hQ W s p b) c
  have hL : L = C.linearization := hSlice.fderiv.symm.trans hDerivative
  refine ⟨{
    reference := R₀
    sectionMap := Ψ
    stateDerivative := L
    parameterDerivative := B
    properties := ⟨hSmooth,hZero,hSlice,hJoint,hState,hParam,hCore,hCoreZero,hWeak⟩
    stateFredholm := hL.symm ▸ hCertificate.fredholm
  },?_⟩
  change Surjective L
  rw [hL]
  exact hOnto

/-- This choice really branches at zero neck; the generic reference picker
is used only in the nonzero branch. -/
theorem exists_identityCompatibleChosen
    {r η δ : ℝ}
    (sel : RetainedMemberSelection hQ W (profile_smooth WB forward 0 chordStart)
      p s b r η)
    (hReg : RetainedProfileRegular hQ W (profile_smooth WB forward 0 chordStart)
      p s b sel δ)
    (hδ : 0 ≤ δ)
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ) :
    ∃ P : NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus p₀ u δ,
      p₀.1 = 0 → Surjective P.stateDerivative := by
  rcases p₀ with ⟨τ,c⟩
  by_cases hτ : τ = 0
  · subst τ
    obtain ⟨P,hP⟩ :=
      zeroChosen hQ W s p b Kplus Kminus bplus bminus c u sel hReg hδ
    exact ⟨P,fun _ ↦ hP⟩
  · obtain ⟨P⟩ :=
      genericChosen hQ W s p b Kplus Kminus bplus bminus (τ,c) u
        hδ outgoing incoming
    exact ⟨P,fun h ↦ (hτ h).elim⟩

/-- Transport the original profile equality, retaining exactly S.outSelect
or S.inSelect, including its original radius and limit. -/
theorem exists_startingProfileRegular {δ : ℝ}
    (S : RetainedSelectionWindows hQ W p δ)
    (hStage : SelectedStageParameterRegular hQ W S s b)
    (hIncoming : forward = false → edge ∉ s) :
    ∃ (r η : ℝ)
      (sel : RetainedMemberSelection hQ W (profile_smooth WB forward 0 chordStart)
        p s b r η),
      RetainedProfileRegular hQ W (profile_smooth WB forward 0 chordStart)
        p s b sel δ := by
  have hTransport (f g : ℝ → ℝ)
      (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfg : f = g) :
      (∃ (r η : ℝ) (sel : RetainedMemberSelection hQ W hg p s b r η),
        RetainedProfileRegular hQ W hg p s b sel δ) →
      ∃ (r η : ℝ) (sel : RetainedMemberSelection hQ W hf p s b r η),
        RetainedProfileRegular hQ W hf p s b sel δ := by
    subst g
    exact fun h ↦ h
  cases forward
  · have hs : edge ∉ s := hIncoming rfl
    have hp : profile WB false 0 chordStart =
        cylindricalTestProfile (WB).H (-(WB).C - 2) := by
      funext x
      simp [profile,compactClock_zero,PlanarGraphContinuation.height,
        NativeCylindricalTestWindow.incomingProfile,cylindricalTestIncomingProfile]
    have hOriginal :
        ∃ (r η : ℝ)
          (sel : RetainedMemberSelection hQ W
            (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s b r η),
          RetainedProfileRegular hQ W
            (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s b sel δ :=
      ⟨S.inRadius s hs,S.inLimit s hs,S.inSelect s hs b,hStage.2 hs⟩
    exact hTransport _ _ (profile_smooth WB false 0 chordStart)
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) hp hOriginal
  · have hp : profile WB true 0 chordStart =
        cylindricalTestProfile (WB).H ((WB).C + 1) := by
      funext x
      simp [profile,compactClock_zero,PlanarGraphContinuation.height,
        NativeCylindricalTestWindow.outgoingProfile,cylindricalTestOutgoingProfile]
    have hOriginal :
        ∃ (r η : ℝ)
          (sel : RetainedMemberSelection hQ W
            (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s b r η),
          RetainedProfileRegular hQ W
            (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s b sel δ :=
      ⟨S.outRadius s,S.outLimit s,S.outSelect s b,hStage.1⟩
    exact hTransport _ _ (profile_smooth WB true 0 chordStart)
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) hp hOriginal

/-- Produce the original retained stage's actual joint-section witness,
using the original certified identity branch at zero. -/
theorem exists_retainedStageChoice {δ : ℝ}
    (S : RetainedSelectionWindows hQ W p δ)
    (hStage : SelectedStageParameterRegular hQ W S s b)
    (hIncoming : forward = false → edge ∉ s)
    (hδ : 0 ≤ δ)
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ) :
    ∃ P : NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus p₀ u δ,
      p₀.1 = 0 → Surjective P.stateDerivative := by
  obtain ⟨r,η,sel,hReg⟩ :=
    exists_startingProfileRegular hQ W s p b S hStage hIncoming
  exact exists_identityCompatibleChosen hQ W s p b Kplus Kminus
    bplus bminus p₀ u sel hReg hδ outgoing incoming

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

/-- Concrete retained selection. Consumers must use this selected packet
rather than invoke the independent existential producer again. -/
def select_retainedStageSection :
    NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus p₀ u δ :=
  Classical.choose (exists_retainedStageChoice hQ W s p b Kplus Kminus
    bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming)

/-- Onto-ness of the actual selected function's state derivative, with all
native zero/readout fields retained in that same packet. -/
theorem selectedSection_identity_stateDerivative (hp₀ : p₀.1 = 0) :
    let P := select_retainedStageSection hQ W s p b Kplus Kminus
      bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming
    Surjective (fderiv ℝ
      (fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,p₀)) 0) := by
  let P := select_retainedStageSection hQ W s p b Kplus Kminus
    bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming
  have hOnto : Surjective P.stateDerivative :=
    Classical.choose_spec (exists_retainedStageChoice hQ W s p b Kplus Kminus
      bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming) hp₀
  change Surjective (fderiv ℝ
    (fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,p₀)) 0)
  rw [P.properties.2.2.1.fderiv]
  exact hOnto

end JainFirst.Unconditional.RelativeIdentityRegularity.Adoption
