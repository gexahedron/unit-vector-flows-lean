module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceTransport
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingCoefficients
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingZero
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# Constructed sections for the original moving relative continuation family

The reference cylinder chart, its actual finite feature jet and domain are
constructed from the original solution.  The moving G/F coefficients follow
from its joint physical readout, at the same original weight and radius.
The final parameter derivative differentiates the whole original framed
residual, including physical map motion and inverse-frame motion.

The full-end-jet hypothesis remains explicit at the retained weight.  Core
zero equivalence and completed weak zero recognition do not assert smooth
recovery or coverage of all completed zeros by a native atlas.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeRelativeContinuationMoving
  NativeRelativeContinuationMoving.Reference

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {Index : Type} [Fintype Index]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (Index → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel Index))
local notation "Fibre" => ((ℂ × (R² × R²)) × (Index → R²))
local notation "TargetLp" => StripLp (E := Fibre) 4

-- Bind the existing restricted and product structures before elaboration expands
-- the concrete weighted state and finite first jet. These are the same canonical
-- instances used by the moving-section and reference-readout suppliers.
private local instance movingAttachmentStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance movingAttachmentStateParameterNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (index → R²))) :
    NormedSpace ℝ ((StripW1p weight boundaryPlanes 4) × Parameter) :=
  Prod.normedSpace

private local instance movingAttachmentReferenceJetNormedSpace
    (index : Type) [Fintype index] : NormedSpace ℝ (ReferenceJet index) := by
  let _ : NormedSpace ℝ (ReferenceFeature index) := by
    unfold ReferenceFeature CobordismFixedBoundaryFeatures
    infer_instance
  let _ : SMulCommClass ℝ ℝ (ReferenceFeature index) :=
    smulCommClass_self ℝ (ReferenceFeature index)
  let _ : Module ℝ (Point →L[ℝ] ReferenceFeature index) :=
    ContinuousLinearMap.module
  let _ : NormedSpace ℝ (Point →L[ℝ] ReferenceFeature index) :=
    ContinuousLinearMap.toNormedSpace
  exact Prod.normedSpace

private local instance movingAttachmentReferenceJetFibreNormedSpace
    (index : Type) [Fintype index] :
    NormedSpace ℝ (ReferenceJet index × ((ℂ × (R² × R²)) × (index → R²))) :=
  Prod.normedSpace

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

omit [I₀.Boundaryless] [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Construct the full native section on the caller's exact supplied reference.
No reference, frame, tube, weight or completed source is reselected. This
is the existing producer proof after its independent reference choice. -/
theorem movingRelative_nativeContinuationSection_at_reference
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
    {form : SmoothTwoForm Model Target} (hform : form.IsNondegenerate)
    {A : StripData form} {O K : Set Target}
    (Kplus Kminus : AdmissibleContinuationFamily
      (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (p₀ : Parameter)
    (j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target)
    (j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target)
    (K₀ : Set ((UnitSphere × UnitSphere) × (Index → UnitSphere)))
    {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2)
      (fun c ↦ cobordismFixedBoundaryLower (profile W forward p₀.1 c) K₀)
      (fun _ ↦ range j₁) input output)
    {δ : ℝ} (C : MovingReferenceReadout W forward j₀ j₁ K₀ p₀.1 u δ) :
    ∃ (Ψ : StripW1p δ C.planes 4 × Parameter → TargetLp)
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
          (relativeMovingTube W forward C.tube p₀.1 p₀.1).continuationPrincipalInFrame
            (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) z 0 (b.val z).2.2 +
        fderiv ℝ ((relativeMovingTube W forward C.tube p₀.1 p₀.1).continuationZerothResidualInFrame
          (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) z) 0 (b.val z).1) ∧
      (∀ p : Parameter, Bparam p =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun q : Parameter ↦
          ((relativeMovingTube W forward C.tube p₀.1 q.1).frame 0 z : Fibre ≃L[ℝ] Fibre)
            (continuationNativeResidual (translatedData Kplus Kminus bplus bminus q.1 q.2)
              ((relativeMovingTube W forward C.tube p₀.1 q.1).map 0) z)) p₀ p) ∧
      (∀ b ∈ C.tube.core, ∀ p ∈ movingNeckNeighborhood p₀.1,
        ContMDiffOn 𝓘(ℝ, Point) Model ∞
          (stripMap ((relativeMovingTube W forward C.tube p₀.1 p.1).map b)) Floer.closedStrip ∧
        Ψ (b, p) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
          (relativeMovingTube W forward C.tube p₀.1 p.1).frame b z
            (continuationNativeResidual (translatedData Kplus Kminus bplus bminus p.1 p.2)
              ((relativeMovingTube W forward C.tube p₀.1 p.1).map b) z)) ∧
      (∀ b ∈ C.tube.core, ∀ p ∈ movingNeckNeighborhood p₀.1,
        Ψ (b, p) = 0 ↔ ∀ z ∈ Floer.openStrip,
          continuationNativeResidual (translatedData Kplus Kminus bplus bminus p.1 p.2)
            ((relativeMovingTube W forward C.tube p₀.1 p.1).map b) z = 0) ∧
      (∀ b ∈ C.tube.region, ∀ p ∈ movingNeckNeighborhood p₀.1,
        Ψ (b, p) = 0 → ∀ᵐ z ∂ν, let ξ := C.tube.fullBoundedValue b z
          SpatialStripTube.coordinateWeakDerivative b z (1, 0) +
            (relativeMovingTube W forward C.tube p₀.1 p.1).continuationPrincipalInFrame
              (translatedData Kplus Kminus bplus bminus p.1 p.2) z ξ
                (SpatialStripTube.coordinateWeakDerivative b z (0, 1)) +
            (relativeMovingTube W forward C.tube p₀.1 p.1).continuationZerothResidualInFrame
              (translatedData Kplus Kminus bplus bminus p.1 p.2) z ξ = 0) := by
  obtain ⟨G, F, hG, hF, hGn, hFn⟩ :=
    moving_coefficients_of_retained_readout W forward hform Kplus Kminus bplus bminus
      C.tube p₀.1 C.readout C.readout_smooth C.clock C.clock_smooth C.feature
      C.feature_smooth C.clock_eq C.readout_eq C.background C.backgroundDomain
      C.background_mem C.background_jet C.coefficientDomain
  let Ψ := C.tube.spatialRelativeSection C.background C.backgroundDomain
    C.backgroundDomain_open p₀ G F hG hF (|p₀.1| + 3)
  let L := C.tube.spatialLinearization C.background C.backgroundDomain C.backgroundDomain_open
    (fun x ↦ G (p₀, x)) (fun x ↦ F (p₀, x))
    (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
  obtain ⟨hSmooth, hL, hCore, _, _⟩ :=
    moving_section_realizes W forward Kplus Kminus bplus bminus C.tube p₀ u C.map_zero
      C.background C.backgroundDomain C.backgroundDomain_open G F hG hF C.background_mem hGn hFn
  obtain ⟨hZero, Bparam, hTotal, hParam⟩ :=
    moving_section_jointAtCenter W forward Kplus Kminus bplus bminus C.tube p₀ u C.map_zero
      C.background C.backgroundDomain C.backgroundDomain_open G F hG hF C.background_mem hGn hFn
  have hState := moving_stateDerivative_native W forward Kplus Kminus bplus bminus
    C.tube p₀ u C.map_zero C.background C.backgroundDomain C.backgroundDomain_open
    G F hG hF C.background_mem hGn hFn
  have hFreeze := moving_coefficient_freeze W forward Kplus Kminus bplus bminus
    C.tube p₀ C.background F hFn
  have hMap : (C.tube.postcomposeContinuationGauge
      (relativeContinuationTubeGauge W forward p₀.1 p₀.1)).map 0 = u.map := by
    change (relativeMovingTube W forward C.tube p₀.1 p₀.1).map 0 = u.map
    rw [relativeMovingTube_map_reference]
    exact C.map_zero
  refine ⟨Ψ, L, Bparam, hSmooth, hZero, hL, hTotal, hState, hParam, hCore, ?_, ?_⟩
  · intro b hb p hp
    exact C.tube.nativeRelativeContinuation_gauge_core_zero_iff_nativeEquation
      (fun q : Parameter ↦ translatedData Kplus Kminus bplus bminus q.1 q.2)
      p₀ (fun q : Parameter ↦ relativeContinuationTubeGauge W forward p₀.1 q.1)
      u hMap C.background C.backgroundDomain C.backgroundDomain_open G F hG hF
      C.background_mem (movingNeckNeighborhood p₀.1) (movingNeckNeighborhood_mem_nhds p₀)
      hGn hFn (|p₀.1| + 3) hFreeze hb p hp
  · intro b hb p hp hzero
    exact C.tube.nativeRelativeContinuation_gauge_completed_zero_weakEquation
      (fun q : Parameter ↦ translatedData Kplus Kminus bplus bminus q.1 q.2)
      p₀ (fun q : Parameter ↦ relativeContinuationTubeGauge W forward p₀.1 q.1)
      u hMap C.background C.backgroundDomain C.backgroundDomain_open G F hG hF
      C.background_mem (movingNeckNeighborhood p₀.1) (movingNeckNeighborhood_mem_nhds p₀)
      hGn hFn (|p₀.1| + 3) hFreeze hb p hp hzero

/-- Construct the native reference tube and the full moving relative
section.  No finite-readout, coefficient-smoothness, coefficient-readback,
background-domain or section-realization input is assumed. -/
theorem exists_movingRelative_nativeContinuationSection
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
    {form : SmoothTwoForm Model Target} (hform : form.IsNondegenerate)
    {A : StripData form} {O K : Set Target}
    (Kplus Kminus : AdmissibleContinuationFamily
      (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (p₀ : Parameter)
    (j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target)
    (j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target)
    (K₀ : Set ((UnitSphere × UnitSphere) × (Index → UnitSphere)))
    (hj₀ : ∀ c, range j₀ = cobordismFixedBoundaryLower (profile W forward 0 c) K₀)
    {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2)
      (fun c ↦ cobordismFixedBoundaryLower (profile W forward p₀.1 c) K₀)
      (fun _ ↦ range j₁) input output)
    {δ : ℝ} (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ (C : MovingReferenceReadout W forward j₀ j₁ K₀ p₀.1 u δ)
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
          (relativeMovingTube W forward C.tube p₀.1 p₀.1).continuationPrincipalInFrame
            (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) z 0 (b.val z).2.2 +
        fderiv ℝ ((relativeMovingTube W forward C.tube p₀.1 p₀.1).continuationZerothResidualInFrame
          (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) z) 0 (b.val z).1) ∧
      (∀ p : Parameter, Bparam p =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun q : Parameter ↦
          ((relativeMovingTube W forward C.tube p₀.1 q.1).frame 0 z : Fibre ≃L[ℝ] Fibre)
            (continuationNativeResidual (translatedData Kplus Kminus bplus bminus q.1 q.2)
              ((relativeMovingTube W forward C.tube p₀.1 q.1).map 0) z)) p₀ p) ∧
      (∀ b ∈ C.tube.core, ∀ p ∈ movingNeckNeighborhood p₀.1,
        ContMDiffOn 𝓘(ℝ, Point) Model ∞
          (stripMap ((relativeMovingTube W forward C.tube p₀.1 p.1).map b)) Floer.closedStrip ∧
        Ψ (b, p) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
          (relativeMovingTube W forward C.tube p₀.1 p.1).frame b z
            (continuationNativeResidual (translatedData Kplus Kminus bplus bminus p.1 p.2)
              ((relativeMovingTube W forward C.tube p₀.1 p.1).map b) z)) ∧
      (∀ b ∈ C.tube.core, ∀ p ∈ movingNeckNeighborhood p₀.1,
        Ψ (b, p) = 0 ↔ ∀ z ∈ Floer.openStrip,
          continuationNativeResidual (translatedData Kplus Kminus bplus bminus p.1 p.2)
            ((relativeMovingTube W forward C.tube p₀.1 p.1).map b) z = 0) ∧
      (∀ b ∈ C.tube.region, ∀ p ∈ movingNeckNeighborhood p₀.1,
        Ψ (b, p) = 0 → ∀ᵐ z ∂ν, let ξ := C.tube.fullBoundedValue b z
          SpatialStripTube.coordinateWeakDerivative b z (1, 0) +
            (relativeMovingTube W forward C.tube p₀.1 p.1).continuationPrincipalInFrame
              (translatedData Kplus Kminus bplus bminus p.1 p.2) z ξ
                (SpatialStripTube.coordinateWeakDerivative b z (0, 1)) +
            (relativeMovingTube W forward C.tube p₀.1 p.1).continuationZerothResidualInFrame
              (translatedData Kplus Kminus bplus bminus p.1 p.2) z ξ = 0) := by
  obtain ⟨C⟩ := exists_movingReferenceReadout W forward j₀ j₁ K₀ hj₀ p₀.1 u hδ hEnd
  obtain ⟨Ψ,L,Bparam,hProperties⟩ :=
    movingRelative_nativeContinuationSection_at_reference W forward hform
      Kplus Kminus bplus bminus p₀ j₀ j₁ K₀ u C
  exact ⟨C,Ψ,L,Bparam,hProperties⟩

end JainFirst.Pairwise.NativeRelativeContinuationSection

