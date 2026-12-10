module

public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingSelected
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingAttachment
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected
public import JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-! The exact section witness required by the merged parameter-section API
is recovered from the same C/G/F construction that carries Fredholmness.
There is one existential selection; the native section, state operator
and real-neck derivative all use its literal coefficients and completion. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Pairwise
open JainFirst.NativeInterface
open JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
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

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 17000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

-- Use the original restricted and product norms explicitly, as in the generic
-- moving section. The supplier's private local bindings do not propagate here.
private local instance movingFredholmAttachmentStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance movingFredholmAttachmentStateParameterNormedSpace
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
local instance attachmentFredholmFeatureNormedSpace : NormedSpace ℝ Feature := by
  unfold ReferenceFeature CobordismFixedBoundaryFeatures
  infer_instance
local instance attachmentFredholmDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
-- Keep the same canonical Module structures visible to the finite-dimensional
-- instance targets, as at the one-end coefficient supplier.
local instance attachmentFredholmDerivativeModule : Module ℝ (Point →L[ℝ] Feature) :=
  (attachmentFredholmDerivativeNormedSpace (edge := edge)).toModule
local instance attachmentFredholmJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance attachmentFredholmJetModule : Module ℝ Jet :=
  (attachmentFredholmJetNormedSpace (edge := edge)).toModule
local instance attachmentFredholmJetFinite : FiniteDimensional ℝ Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact Module.Finite.prod

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance movingFredholmAttachmentTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingFredholmAttachmentTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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


/-- The full original native section contract with all four witnesses
fixed. This is the body of the merged RetainedMovingNativeSectionAt API;
the witnesses are explicit so later consumers cannot silently select
a different tube, section, derivative or parameter column. -/
def RetainedMovingNativeSectionFor {δ : ℝ}
    (C : RetainedMovingReferenceReadout hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ)
    (Ψ : StripW1p δ C.planes 4 × Parameter → TargetLp)
    (L : StripW1p δ C.planes 4 →L[ℝ] TargetLp)
    (Bparam : Parameter →L[ℝ] TargetLp) : Prop :=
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

/-- The original native contract and Fredholmness in one coefficient
packet. The section and both derivatives are literal expressions from
this same retained C/G/F tuple. -/
def RetainedMovingNativeFredholmSectionAt (δ : ℝ) : Prop :=
  ∃ (C : RetainedMovingReferenceReadout hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ)
      (G : Parameter × (Jet × Fibre) → Fibre →L[ℝ] Fibre)
      (F : Parameter × (Jet × Fibre) → Fibre)
      (hG : ContDiffOn ℝ ∞ G
        (univ ×ˢ (C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius)))
      (hF : ContDiffOn ℝ ∞ F
        (univ ×ˢ (C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius))),
      (∀ p ∈ movingNeckNeighborhood p₀.1, ∀ z ∈ openStrip,
        ∀ x ∈ ball (0 : Fibre) C.tube.radius,
          G (p,C.background z,x) =
            (relativeMovingTube WB forward C.tube p₀.1 p.1).continuationPrincipalInFrame
              (translatedData Kplus.family Kminus.family bplus bminus p.1 p.2) z x) ∧
      (∀ p ∈ movingNeckNeighborhood p₀.1, ∀ z ∈ openStrip,
        ∀ x ∈ ball (0 : Fibre) C.tube.radius,
          F (p,C.background z,x) =
            (relativeMovingTube WB forward C.tube p₀.1 p.1).continuationZerothResidualInFrame
              (translatedData Kplus.family Kminus.family bplus bminus p.1 p.2) z x) ∧
      let Ψ := C.tube.spatialRelativeSection C.background C.backgroundDomain
        C.backgroundDomain_open p₀ G F hG hF (|p₀.1| + 3)
      let L := C.tube.spatialLinearization C.background C.backgroundDomain
        C.backgroundDomain_open (fun x ↦ G (p₀,x)) (fun x ↦ F (p₀,x))
        (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
      ∃ Bparam : Parameter →L[ℝ] TargetLp,
        RetainedMovingNativeSectionFor hQ W s p b
          Kplus Kminus bplus bminus p₀ u C Ψ L Bparam ∧
        L.IsFredholm ∧
        (fderiv ℝ (fun q : StripW1p δ C.planes 4 × ℝ ↦ Ψ (q.1,(q.2,p₀.2)))
          ((0 : StripW1p δ C.planes 4),p₀.1)).IsFredholm

/-- Construct the original parameter-section witness and its Fredholm
derivatives together, at the retained endpoint weight. Every native
clause is supplied for the same C and the same literal spatial section. -/
theorem exists_retainedMovingNativeSection_fredholm
    {δ : ℝ}
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ) :
    RetainedMovingNativeFredholmSectionAt hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ := by
  obtain ⟨C,Gcoef,Fcoef,hG,hF,hGn,hFn,hSmooth,hZero,hL,hFred,hGeom,Bparam,hTotal,hParam,hCore⟩ :=
    exists_retainedMovingRelativeSection_fredholm hQ W s p b
      Kplus Kminus bplus bminus p₀ u outgoing incoming
  let Ψ := C.tube.spatialRelativeSection C.background C.backgroundDomain
    C.backgroundDomain_open p₀ Gcoef Fcoef hG hF (|p₀.1| + 3)
  let L := C.tube.spatialLinearization C.background C.backgroundDomain
    C.backgroundDomain_open (fun x ↦ Gcoef (p₀,x)) (fun x ↦ Fcoef (p₀,x))
    (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
  have hState := moving_stateDerivative_native WB forward Kplus.family Kminus.family
    bplus bminus C.tube p₀ u C.map_zero C.background C.backgroundDomain
    C.backgroundDomain_open Gcoef Fcoef hG hF C.background_mem hGn hFn
  have hFreeze := moving_coefficient_freeze WB forward Kplus.family Kminus.family
    bplus bminus C.tube p₀ C.background Fcoef hFn
  have hMap : (C.tube.postcomposeContinuationGauge
      (relativeContinuationTubeGauge WB forward p₀.1 p₀.1)).map 0 = u.map := by
    change (relativeMovingTube WB forward C.tube p₀.1 p₀.1).map 0 = u.map
    rw [relativeMovingTube_map_reference]
    exact C.map_zero
  have hNative : RetainedMovingNativeSectionFor hQ W s p b
      Kplus Kminus bplus bminus p₀ u C Ψ L Bparam := by
    refine ⟨hSmooth,hZero,hL,hTotal,hState,hParam,hCore,?_,?_⟩
    · intro v hv q hq
      exact C.tube.nativeRelativeContinuation_gauge_core_zero_iff_nativeEquation
        (fun r : Parameter ↦ translatedData Kplus.family Kminus.family bplus bminus r.1 r.2)
        p₀ (fun r : Parameter ↦ relativeContinuationTubeGauge WB forward p₀.1 r.1)
        u hMap C.background C.backgroundDomain C.backgroundDomain_open
        Gcoef Fcoef hG hF C.background_mem
        (movingNeckNeighborhood p₀.1) (movingNeckNeighborhood_mem_nhds p₀)
        hGn hFn (|p₀.1| + 3) hFreeze hv q hq
    · intro v hv q hq hzero
      exact C.tube.nativeRelativeContinuation_gauge_completed_zero_weakEquation
        (fun r : Parameter ↦ translatedData Kplus.family Kminus.family bplus bminus r.1 r.2)
        p₀ (fun r : Parameter ↦ relativeContinuationTubeGauge WB forward p₀.1 r.1)
        u hMap C.background C.backgroundDomain C.backgroundDomain_open
        Gcoef Fcoef hG hF C.background_mem
        (movingNeckNeighborhood p₀.1) (movingNeckNeighborhood_mem_nhds p₀)
        hGn hFn (|p₀.1| + 3) hFreeze hv q hq hzero
  exact ⟨C,Gcoef,Fcoef,hG,hF,hGn,hFn,Bparam,hNative,hFred,hGeom⟩

/-- Package the full native clauses while the four original witnesses are
abstract. Concrete coefficient expressions enter only after this conversion. -/
private theorem retainedMovingNativeSectionAt_of_fixedWitnesses
    {δ : ℝ}
    (C : RetainedMovingReferenceReadout hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ)
    (Ψ : StripW1p δ C.planes 4 × Parameter → TargetLp)
    (L : StripW1p δ C.planes 4 →L[ℝ] TargetLp)
    (Bparam : Parameter →L[ℝ] TargetLp)
    (hNative : RetainedMovingNativeSectionFor hQ W s p b
      Kplus Kminus bplus bminus p₀ u C Ψ L Bparam) :
    RetainedMovingNativeSectionAt hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ := by
  exact ⟨C,Ψ,L,Bparam,hNative⟩

/-- Forget only the added coefficients and Fredholm conclusions. The
original section API receives the same witnesses that were proved
Fredholm; this proof makes no second reference or section selection. -/
theorem retainedMovingNativeSection_of_fredholmConstruction
    {δ : ℝ}
    (h : RetainedMovingNativeFredholmSectionAt hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ) :
    RetainedMovingNativeSectionAt hQ W s p b
      Kplus Kminus bplus bminus p₀ u δ := by
  obtain ⟨C,Gcoef,Fcoef,hG,hF,_,_,Bparam,hNative,_,_⟩ := h
  let Ψ : StripW1p δ C.planes 4 × Parameter → TargetLp :=
    C.tube.spatialRelativeSection C.background C.backgroundDomain
      C.backgroundDomain_open p₀ Gcoef Fcoef hG hF (|p₀.1| + 3)
  let L : StripW1p δ C.planes 4 →L[ℝ] TargetLp :=
    C.tube.spatialLinearization C.background C.backgroundDomain C.backgroundDomain_open
      (fun x ↦ Gcoef (p₀,x)) (fun x ↦ Fcoef (p₀,x))
      (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
  exact retainedMovingNativeSectionAt_of_fixedWitnesses hQ W s p b
    Kplus Kminus bplus bminus p₀ u C Ψ L Bparam hNative

/-- Adopt the native and Fredholm construction as the exact retained coefficient
packet consumed by the positive-neck universal theorem. The reference, section,
state derivative and parameter column are selected together. This makes no
identification with an independently selected packet. -/
theorem exists_retainedMovingCoefficientPacket_native_fredholm_onto
    {δ : ℝ}
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ) :
    ∃ P : JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket
        hQ W s p b Kplus Kminus bplus bminus p₀ u δ,
      let L := P.reference.tube.spatialLinearization
        P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
        (fun x ↦ P.principal (p₀,x)) (fun x ↦ P.zeroth (p₀,x))
        (contDiffOn_coeff_freeze p₀ P.principal_smooth)
        (contDiffOn_coeff_freeze p₀ P.zeroth_smooth)
      ∃ Bparam : Parameter →L[ℝ] TargetLp,
        RetainedMovingNativeSectionFor hQ W s p b
          Kplus Kminus bplus bminus p₀ u P.reference P.sectionMap L Bparam ∧
        L.IsFredholm ∧
        (fderiv ℝ
          (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
            P.sectionMap (q.1,(q.2,p₀.2)))
          ((0 : StripW1p δ P.reference.planes 4),p₀.1)).IsFredholm ∧
        (0 < p₀.1 →
          Surjective (fderiv ℝ P.sectionMap
            ((0 : StripW1p δ P.reference.planes 4),p₀))) := by
  obtain ⟨C,Gcoef,Fcoef,hG,hF,hGn,hFn,Bparam,hNative,hFred,hGeom⟩ :=
    exists_retainedMovingNativeSection_fredholm hQ W s p b
      Kplus Kminus bplus bminus p₀ u outgoing incoming
  let P : JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket
      hQ W s p b Kplus Kminus bplus bminus p₀ u δ :=
    { reference := C
      principal := Gcoef
      zeroth := Fcoef
      principal_smooth := hG
      zeroth_smooth := hF
      principal_native := hGn
      zeroth_native := hFn }
  have hGeoP : (fderiv ℝ
      (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
        P.sectionMap (q.1,(q.2,p₀.2)))
      ((0 : StripW1p δ P.reference.planes 4),p₀.1)).IsFredholm := hGeom
  refine ⟨P,Bparam,hNative,hFred,hGeoP,?_⟩
  intro hT
  exact P.section_onto_of_geometricFredholm hT hGeoP

end JainFirst.Unconditional.RelativeContinuationFredholm
