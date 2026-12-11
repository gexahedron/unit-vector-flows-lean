module

public import JainFirst.Unconditional.RelativeContinuationFredholm.Moving
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingCoefficients
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingAttachment
public import JainFirst.Unconditional.RelativeContinuationFredholm.RawGeometry
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceTransport
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTracePair
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTraceEndpointReadout
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCommonDecayRate
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingActual
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMoving
import all Mathlib.Basic.Real.Basic
import all Mathlib.Basic.Complex.Basic
import all TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import all JainFirst.Native.SpatialRelativeSection

/-! Construction of the actual moving relative section and its Fredholm
state and state-plus-neck derivatives in one existential packet. The
readout, finite coefficients and end normalization are constructed from
the original solution and original spectral data. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Pairwise
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
open JainFirst.NativeInterface JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
open JainFirst.Pairwise.NativeRelativeContinuationSection
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
set_option synthInstance.maxHeartbeats 240000
set_option diagnostics true

variable {Index : Type} [Fintype Index]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Target" => CobordismFixedBoundaryAmbient (Index → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel Index))
local notation "Fibre" => ((ℂ × (R² × R²)) × (Index → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (Index → Vec3))
local notation "Feature" => ReferenceFeature Index
local notation "Jet" => ReferenceJet Index
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion Index
local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)
local notation "TargetLp" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "face" p => ite (p = true) chordFinish chordStart
local notation "tail" p => ite (p = true) (atTop : Filter ℝ) atBot
local notation "Width" => Icc (0 : ℝ) 1
local notation "Sclosed" => Floer.closedStrip

local instance relativeProductionFeatureNormedSpace : NormedSpace ℝ Feature := by
  unfold ReferenceFeature CobordismFixedBoundaryFeatures
  infer_instance
local instance relativeProductionDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
-- Keep the same canonical Module structures visible to the finite-dimensional
-- instance targets, as at the one-end coefficient supplier.
local instance relativeProductionDerivativeModule : Module ℝ (Point →L[ℝ] Feature) :=
  (relativeProductionDerivativeNormedSpace (Index := Index)).toModule
local instance relativeProductionJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance relativeProductionJetModule : Module ℝ Jet :=
  (relativeProductionJetNormedSpace (Index := Index)).toModule
local instance relativeProductionJetFinite : FiniteDimensional ℝ Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact Module.Finite.prod
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

-- Bind the original restricted and product norms throughout the public
-- contract, as in the native moving-section supplier.
local instance relativeProductionStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

local instance relativeProductionStateParameterNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4 × Parameter) :=
  Prod.normedSpace

local instance relativeProductionStateNeckNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4 × ℝ) :=
  Prod.normedSpace

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- One retained reference chart supplies the literal nonlinear relative
section, the native coefficients, and its actual Fredholm state and
state-plus-neck derivatives. No Fredholm hypothesis or separately selected
operator is supplied. The weight, full chords and original family stay
in the dependent type of this same reference chart. -/
theorem exists_actualRelativeMovingSection_fredholm
    {form : SmoothTwoForm I Target} (hω : form.IsSymplectic)
    {A : StripData form} {O K : Set Target}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (p₀ : Parameter)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (K₀ : Set ((UnitSphere × UnitSphere) × (Index → UnitSphere)))
    (hj₀ : ∀ c, range j₀ = cobordismFixedBoundaryLower (profile W forward 0 c) K₀)
    (hLower : ∀ c, (relativeReferenceBrane W forward (cobordismFixedBoundary_embeddingBrane j₀)
      p₀.1 chordStart c).support = cobordismFixedBoundaryLower (profile W forward p₀.1 c) K₀)
    (hUpper : ∀ c, (relativeReferenceBrane W forward (cobordismFixedBoundary_embeddingBrane j₁)
      p₀.1 chordFinish c).support = range j₁)
    (hLag₀ : ∀ c, hω.isNondegenerate.IsLagrangianEmbedding I₀
      (fun x : N₀ ↦ (relativeContinuationTubeGauge W forward 0 p₀.1).action (c,chordStart) (j₀ x)))
    (hLag₁ : ∀ c, hω.isNondegenerate.IsLagrangianEmbedding I₁
      (fun x : N₁ ↦ (relativeContinuationTubeGauge W forward 0 p₀.1).action (c,chordFinish) (j₁ x)))
    (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (input output : HamiltonianChord A (range j₀) (range j₁))
    (u : ContinuationStrip (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2)
      (fun c ↦ cobordismFixedBoundaryLower (profile W forward p₀.1 c) K₀)
      (fun _ ↦ range j₁) input.val output.val)
    {δ gapPlus gapMinus : ℝ}
    (hWeightPlus : AdmissibleWeight δ gapPlus) (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (fun _ x ↦ x) input gapPlus)
    (hSpecMinus : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (fun _ x ↦ x) output gapMinus)
    (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ (C : MovingReferenceReadout W forward j₀ j₁ K₀ p₀.1 u δ)
      (G : Parameter × (Jet × Fibre) → Fibre →L[ℝ] Fibre)
      (F : Parameter × (Jet × Fibre) → Fibre)
      (hG : ContDiffOn ℝ ∞ G
        (univ ×ˢ (C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius)))
      (hF : ContDiffOn ℝ ∞ F
        (univ ×ˢ (C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius))),
      (∀ p ∈ movingNeckNeighborhood p₀.1, ∀ z ∈ openStrip,
        ∀ x ∈ ball (0 : Fibre) C.tube.radius,
          G (p,C.background z,x) =
            (relativeMovingTube W forward C.tube p₀.1 p.1).continuationPrincipalInFrame
              (translatedData Kplus Kminus bplus bminus p.1 p.2) z x) ∧
      (∀ p ∈ movingNeckNeighborhood p₀.1, ∀ z ∈ openStrip,
        ∀ x ∈ ball (0 : Fibre) C.tube.radius,
          F (p,C.background z,x) =
            (relativeMovingTube W forward C.tube p₀.1 p.1).continuationZerothResidualInFrame
              (translatedData Kplus Kminus bplus bminus p.1 p.2) z x) ∧
      let Ψ := C.tube.spatialRelativeSection C.background C.backgroundDomain
        C.backgroundDomain_open p₀ G F hG hF (|p₀.1| + 3)
      let L := C.tube.spatialLinearization C.background C.backgroundDomain
        C.backgroundDomain_open (fun x ↦ G (p₀,x)) (fun x ↦ F (p₀,x))
        (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
      @ContDiffOn ℝ _ (StripW1p δ C.planes 4 × Parameter) _
        (by
          letI : NormedSpace ℝ (StripW1p δ C.planes 4) :=
            Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p δ C.planes 4)
          exact Prod.normedSpace) TargetLp _ _ (∞ : ℕ∞ω)
        Ψ (C.tube.region ×ˢ (univ : Set Parameter)) ∧
      Ψ (0,p₀) = 0 ∧
      HasFDerivAt (fun x ↦ Ψ (x,p₀)) L 0 ∧
      L.IsFredholm ∧
      (fderiv ℝ (fun q : StripW1p δ C.planes 4 × ℝ ↦ Ψ (q.1,(q.2,p₀.2)))
        ((0 : StripW1p δ C.planes 4),p₀.1)).IsFredholm ∧
      ∃ Bparam : Parameter →L[ℝ] TargetLp,
        HasFDerivAt Ψ (L.coprod Bparam) (0,p₀) ∧
        (∀ p : Parameter, Bparam p =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
          fderiv ℝ (fun q : Parameter ↦
            ((relativeMovingTube W forward C.tube p₀.1 q.1).frame 0 z : Fibre ≃L[ℝ] Fibre)
              (continuationNativeResidual
                (translatedData Kplus Kminus bplus bminus q.1 q.2)
                ((relativeMovingTube W forward C.tube p₀.1 q.1).map 0) z)) p₀ p) ∧
        (∀ x ∈ C.tube.core, ∀ p ∈ movingNeckNeighborhood p₀.1,
          ContMDiffOn 𝓘(ℝ,Point) I ∞
            (stripMap ((relativeMovingTube W forward C.tube p₀.1 p.1).map x)) Sclosed ∧
          Ψ (x,p) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
            (relativeMovingTube W forward C.tube p₀.1 p.1).frame x z
              (continuationNativeResidual
                (translatedData Kplus Kminus bplus bminus p.1 p.2)
                ((relativeMovingTube W forward C.tube p₀.1 p.1).map x) z)) := by
  trace "PR256-MP-D01 reference:begin"
  obtain ⟨C,hRotation,c,hc,hFeature,hClock,hReadout⟩ :=
    exists_movingReferenceReadout_withTransport W forward j₀ j₁ K₀ hj₀ p₀.1 u
      hWeightPlus.1.le hEnd
  trace "PR256-MP-D02 reference:end coefficients:begin"
  obtain ⟨G,F,hG,hF,⟨hGformula,hFformula⟩,hGn,hFn⟩ :=
    moving_coefficients_of_retained_readout_withFormulas W forward hω.isNondegenerate
      Kplus Kminus bplus bminus C.tube p₀.1 C.readout C.readout_smooth C.clock
      C.clock_smooth C.feature C.feature_smooth C.clock_eq C.readout_eq
      C.background C.backgroundDomain C.background_mem C.background_jet C.coefficientDomain
  trace "PR256-MP-D03 coefficients:end background:begin"
  have hBgSmooth : ContDiffOn ℝ ∞ (fun z ↦ C.background z) Sclosed :=
    (C.feature_smooth.prodMk
      (C.feature_smooth.fderivWithin (m := ∞) uniqueDiffOn_closedStrip (by simp))).congr
        C.background_jet
  trace "PR256-MP-D04 background:end sections-meta:begin"
  -- Name the literal public section and frozen state operator before
  -- converting the auxiliary coefficient record.  Their definitions keep
  -- the original retained C, G, F and all original completed-space data.
  let Ψ : StripW1p δ C.planes 4 × Parameter → TargetLp :=
    C.tube.spatialRelativeSection C.background C.backgroundDomain
      C.backgroundDomain_open p₀ G F hG hF (|p₀.1| + 3)
  let L : StripW1p δ C.planes 4 →L[ℝ] TargetLp :=
    C.tube.spatialLinearization C.background C.backgroundDomain
      C.backgroundDomain_open (fun x ↦ G (p₀,x)) (fun x ↦ F (p₀,x))
      (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
  let Meta : SpatialCoefficients (Z := Jet) C.tube :=
    { background := C.background
      domain := C.backgroundDomain
      domain_open := C.backgroundDomain_open
      background_mem := C.background_mem
      background_smooth := hBgSmooth
      principal := fun x ↦ G (p₀,x)
      zeroth := fun x ↦ F (p₀,x)
      principal_smooth := contDiffOn_coeff_freeze p₀ hG
      zeroth_smooth := contDiffOn_coeff_freeze p₀ hF }
  have hp₀ : p₀ ∈ movingNeckNeighborhood p₀.1 :=
    mem_of_mem_nhds (movingNeckNeighborhood_mem_nhds p₀)
  trace "PR256-MP-D05 sections-meta:end fredholm:begin"
  have hFredMeta : Meta.stateOperator.IsFredholm :=
    actualRelativeMovingState_isFredholm W forward hω Kplus Kminus bplus bminus p₀
      j₀ j₁ K₀ hLower hUpper hLag₀ hLag₁ hZero input output u
      hWeightPlus hWeightMinus hSpecPlus hSpecMinus hEnd C Meta
      (by dsimp only [Meta])
      hRotation c hc hFeature hClock hReadout (hGn p₀ hp₀)
      (by
        change (fun x ↦ G (p₀,x)) = _
        exact congrArg (fun H ↦ fun x ↦ H (p₀,x)) hGformula)
      (by
        change (fun x ↦ F (p₀,x)) = _
        exact congrArg (fun H ↦ fun x ↦ H (p₀,x)) hFformula)
  trace "PR256-MP-D06 fredholm:end operator-equality:begin"
  -- Reduce only the auxiliary record and its operator once; in particular,
  -- do not unfold the retained physical background while comparing them.
  have hMetaOperator : Meta.stateOperator = L := by
    dsimp only [SpatialCoefficients.stateOperator, Meta, L]
  have hFred : L.IsFredholm := hMetaOperator ▸ hFredMeta
  trace "PR256-MP-D07 operator-equality:end realizes:begin"
  obtain ⟨hSmooth,hL,hCore,_,_⟩ :=
    moving_section_realizes W forward Kplus Kminus bplus bminus C.tube p₀ u C.map_zero
      C.background C.backgroundDomain C.backgroundDomain_open G F hG hF C.background_mem hGn hFn
  trace "PR256-MP-D08 realizes:end joint:begin"
  obtain ⟨hZeroSection,Bparam,hTotal,hParam⟩ :=
    moving_section_jointAtCenter W forward Kplus Kminus bplus bminus C.tube p₀ u C.map_zero
      C.background C.backgroundDomain C.backgroundDomain_open G F hG hF C.background_mem hGn hFn
  trace "PR256-MP-D09 joint:end derivative-aliases:begin"
  have hStateDerivative :
      HasFDerivAt (fun x : StripW1p δ C.planes 4 ↦ Ψ (x,p₀)) L 0 := hL
  have hCenterZero : Ψ ((0 : StripW1p δ C.planes 4),p₀) = 0 := hZeroSection
  have hJointDerivative :
      HasFDerivAt Ψ (L.coprod Bparam) ((0 : StripW1p δ C.planes 4),p₀) := hTotal
  trace "PR256-MP-D10 derivative-aliases:end geometry:begin"
  have hGeom :
      (fderiv ℝ (fun q : StripW1p δ C.planes 4 × ℝ ↦ Ψ (q.1,(q.2,p₀.2)))
        ((0 : StripW1p δ C.planes 4),p₀.1)).IsFredholm :=
    moving_geometricDerivative_isFredholm W forward Kplus Kminus bplus bminus
      C.tube p₀ u C.map_zero C.background C.backgroundDomain C.backgroundDomain_open
      G F hG hF C.background_mem hGn hFn hFred
  trace "PR256-MP-D11 geometry:end tuple:begin"
  refine ⟨C,G,F,hG,hF,hGn,hFn,?_,?_,?_,?_,?_,Bparam,?_,?_,?_⟩
  · exact hSmooth
  · exact hCenterZero
  · exact hStateDerivative
  · exact hFred
  · exact hGeom
  · exact hJointDerivative
  · exact hParam
  · exact hCore
  trace "PR256-MP-D12 tuple:end"

end JainFirst.Unconditional.RelativeContinuationFredholm
