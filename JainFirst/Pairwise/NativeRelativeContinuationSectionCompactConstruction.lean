module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficients
public import JainFirst.Pairwise.NativeRelativeContinuationSectionFixedZero

/-!
# Construct the original compact relative section with its full provenance

The actual selected forward and reverse members, the reference solution,
the original fixed boundary embeddings, both full endpoint paths and the
weight are kept together.  One finite readout constructs one pair of
native coefficients.  The section and its state derivative are defined
literally from that pair, so no later existential elimination has to
identify independently chosen tubes, frames or operators.

The construction requires the original solution's full end jets.  It
constructs the tube, finite background, open coefficient domain, joint
coefficient smoothness and native readbacks; none of those is an input.
Every relative Hilbert parameter remains in the parameter space.

This research source is uncompiled and outside the active contribution
manifest.  It does not claim native-chart coverage, completed-zero smooth
recovery, Fredholmness, an index, or closure of the paper action.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 6000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × HilbertParameters
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

private local instance compactPacketStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance compactPacketStateParameterNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4 × Parameter) :=
  Prod.normedSpace

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Fibre" => Dart Edge → R²
local notation "Jet" => CompactReadoutJet (Dart Edge)
local notation "TargetLp" => StripLp (E := Fibre) 4

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}

/-- The construction-time packet keeps the same physical tube and the
actual G/F data.  Its section and linearization below are definitions of
this packet, not new witnesses chosen by a later consumer. -/
structure RetainedCompactSectionConstruction
    (Qf : CompactContinuationFamily (E := Edge) A B)
    (Qr : CompactContinuationFamily (E := Edge) B A)
    (bf br : HilbertParameters) (p₀ : ℝ × HilbertParameters)
    (j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere))
    (j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere))
    {input output : C(ChordInterval, Dart Edge → UnitSphere)}
    (u : ContinuationStrip
      (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    (δ : ℝ) where
  reference : FixedSphereProductReadout j₀ j₁ u δ (|p₀.1| + 2)
  principal : (ℝ × HilbertParameters) ×
    (CompactReadoutJet (Dart Edge) × (Dart Edge → R²)) →
      (Dart Edge → R²) →L[ℝ] (Dart Edge → R²)
  zeroth : (ℝ × HilbertParameters) ×
    (CompactReadoutJet (Dart Edge) × (Dart Edge → R²)) → (Dart Edge → R²)
  principal_smooth : ContDiffOn ℝ ∞ principal
    (univ ×ˢ (reference.backgroundDomain ×ˢ ball (0 : Dart Edge → R²) reference.tube.radius))
  zeroth_smooth : ContDiffOn ℝ ∞ zeroth
    (univ ×ˢ (reference.backgroundDomain ×ˢ ball (0 : Dart Edge → R²) reference.tube.radius))
  principal_native : ∀ q ∈ compactNeckNeighborhood p₀.1,
    ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : Dart Edge → R²) reference.tube.radius,
      principal (q, reference.background z, x) =
        reference.tube.continuationPrincipalInFrame
          (selectedCompactRelativeData Qf Qr bf br q.1 q.2) z x
  zeroth_native : ∀ q ∈ compactNeckNeighborhood p₀.1,
    ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : Dart Edge → R²) reference.tube.radius,
      zeroth (q, reference.background z, x) =
        reference.tube.continuationZerothResidualInFrame
          (selectedCompactRelativeData Qf Qr bf br q.1 q.2) z x

variable {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : Λ} {p₀ : Parameter}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {input output : C(ChordInterval, Dart Edge → UnitSphere)}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ : ℝ}

namespace RetainedCompactSectionConstruction

variable (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)

/-- The literal completed relative section built from the retained G/F. -/
def sectionMap : StripW1p δ P.reference.planes 4 × Parameter → TargetLp :=
  P.reference.tube.spatialRelativeSection
    P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
    p₀ P.principal P.zeroth P.principal_smooth P.zeroth_smooth (|p₀.1| + 2)

/-- The same frozen-state derivative, before any Fredholm hypothesis. -/
def linearization : StripW1p δ P.reference.planes 4 →L[ℝ] TargetLp :=
  P.reference.tube.spatialLinearization
    P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
    (fun x ↦ P.principal (p₀, x)) (fun x ↦ P.zeroth (p₀, x))
    (contDiffOn_coeff_freeze p₀ P.principal_smooth)
    (contDiffOn_coeff_freeze p₀ P.zeroth_smooth)

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Joint smoothness, the unchanged central zero, both exact differential
columns, and native zero recognition for the very same packet.  The
parameter column differentiates the full selected compact relative datum;
no Hilbert direction or parameter-dependent structure is frozen away. -/
theorem nativeSection :
    ∃ Bparam : Parameter →L[ℝ] TargetLp,
      ContDiffOn ℝ ∞ P.sectionMap
        (P.reference.tube.region ×ˢ (univ : Set Parameter)) ∧
      P.sectionMap (0, p₀) = 0 ∧
      HasFDerivAt (fun b ↦ P.sectionMap (b, p₀)) P.linearization 0 ∧
      HasFDerivAt P.sectionMap (P.linearization.coprod Bparam) (0, p₀) ∧
      (∀ b : StripW1p δ P.reference.planes 4, P.linearization b =ᵐ[ν] fun z ↦
        (b.val z).2.1 +
          P.reference.tube.continuationPrincipalInFrame
            (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) z 0 (b.val z).2.2 +
          fderiv ℝ (P.reference.tube.continuationZerothResidualInFrame
            (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) z) 0 (b.val z).1) ∧
      (∀ q : Parameter, Bparam q =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun r : Parameter ↦
          (P.reference.tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
            (continuationNativeResidual
              (selectedCompactRelativeData Qf Qr bf br r.1 r.2)
              (P.reference.tube.map 0) z)) p₀ q) ∧
      (∀ b ∈ P.reference.tube.core, ∀ q ∈ compactNeckNeighborhood p₀.1,
        ContMDiffOn 𝓘(ℝ, Point) Model ∞
          (stripMap (P.reference.tube.map b)) Floer.closedStrip ∧
        P.sectionMap (b, q) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
          P.reference.tube.frame b z
            (continuationNativeResidual (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
              (P.reference.tube.map b) z)) ∧
      (∀ b ∈ P.reference.tube.core, ∀ q ∈ compactNeckNeighborhood p₀.1,
        P.sectionMap (b, q) = 0 ↔ ∀ z ∈ Floer.openStrip,
          continuationNativeResidual (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
            (P.reference.tube.map b) z = 0) ∧
      (∀ b ∈ P.reference.tube.region, ∀ q ∈ compactNeckNeighborhood p₀.1,
        P.sectionMap (b, q) = 0 → ∀ᵐ z ∂ν, let ξ := P.reference.tube.fullBoundedValue b z
          SpatialStripTube.coordinateWeakDerivative b z (1, 0) +
            P.reference.tube.continuationPrincipalInFrame
              (selectedCompactRelativeData Qf Qr bf br q.1 q.2) z ξ
                (SpatialStripTube.coordinateWeakDerivative b z (0, 1)) +
            P.reference.tube.continuationZerothResidualInFrame
              (selectedCompactRelativeData Qf Qr bf br q.1 q.2) z ξ = 0) := by
  obtain ⟨hSmooth, hState, hCore, _, _⟩ :=
    compact_section_realizes Qf Qr bf br P.reference.tube p₀ u P.reference.map_zero
      P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
      P.principal P.zeroth P.principal_smooth P.zeroth_smooth P.reference.background_mem
      P.principal_native P.zeroth_native
  obtain ⟨hCenter, Bparam, hJoint, hParam⟩ :=
    compact_section_jointAtCenter Qf Qr bf br P.reference.tube p₀ u P.reference.map_zero
      P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
      P.principal P.zeroth P.principal_smooth P.zeroth_smooth P.reference.background_mem
      P.principal_native P.zeroth_native
  have hStateNative :=
    compact_stateDerivative_native Qf Qr bf br P.reference.tube p₀ u P.reference.map_zero
      P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
      P.principal P.zeroth P.principal_smooth P.zeroth_smooth P.reference.background_mem
      P.principal_native P.zeroth_native
  have hFreeze :=
    compact_coefficient_freeze Qf Qr bf br P.reference.tube p₀
      P.reference.background P.zeroth P.zeroth_native
  refine ⟨Bparam, hSmooth, hCenter, hState, hJoint, hStateNative, hParam, hCore, ?_, ?_⟩
  · intro b hb q hq
    exact P.reference.tube.nativeRelativeContinuation_core_zero_iff_nativeEquation
      (fun r : Parameter ↦ selectedCompactRelativeData Qf Qr bf br r.1 r.2)
      p₀ u P.reference.map_zero
      P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
      P.principal P.zeroth P.principal_smooth P.zeroth_smooth P.reference.background_mem
      (compactNeckNeighborhood p₀.1) (compactNeckNeighborhood_mem_nhds p₀)
      P.principal_native P.zeroth_native (|p₀.1| + 2) hFreeze hb q hq
  · intro b hb q hq hZero
    exact P.reference.tube.nativeRelativeContinuation_completed_zero_weakEquation
      (fun r : Parameter ↦ selectedCompactRelativeData Qf Qr bf br r.1 r.2)
      p₀ u P.reference.map_zero
      P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
      P.principal P.zeroth P.principal_smooth P.zeroth_smooth P.reference.background_mem
      (compactNeckNeighborhood p₀.1) (compactNeckNeighborhood_mem_nhds p₀)
      P.principal_native P.zeroth_native (|p₀.1| + 2) hFreeze hb q hq hZero

end RetainedCompactSectionConstruction

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Given one original reference readout, construct G/F once and preserve
that exact readout by reflexive equality.  No new tube or frame is chosen. -/
theorem exists_retainedCompactSectionConstruction_with_reference
    (C : FixedSphereProductReadout j₀ j₁ u δ (|p₀.1| + 2)) :
    ∃ P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ,
      P.reference = C := by
  obtain ⟨G, F, hG, hF, hGn, hFn⟩ :=
    compact_coefficients_of_retained_readout Qf Qr bf br C.tube p₀.1
      (cobordismFixedBoundary_sphereProductInclusion (Dart Edge)) C.normalize
      C.ambientDomain_open
      (cobordismFixedBoundary_sphereProductInclusion (Dart Edge)).contMDiff
      C.normalize_smooth C.inclusion_mem C.normalize_leftInverse
      C.readout C.readout_smooth C.clock C.clock_smooth
      C.feature C.feature_smooth C.clock_eq C.readout_eq
      C.background C.backgroundDomain C.background_mem C.background_jet C.coefficientDomain
  exact ⟨{
    reference := C
    principal := G
    zeroth := F
    principal_smooth := hG
    zeroth_smooth := hF
    principal_native := hGn
    zeroth_native := hFn }, rfl⟩

/-- Construct the same compact relative packet from the original native
solution and its full end jets.  The cutoff is chosen before C; C and G/F
are each selected once, and all subsequent operators are literal fields
and definitions of this single construction. -/
theorem exists_retainedCompactSectionConstruction
    (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ) :
    Nonempty (RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ) := by
  obtain ⟨C⟩ := exists_fixedSphereProductReadout j₀ j₁ u hδ hEnd
    (|p₀.1| + 2) (by positivity)
  obtain ⟨P, _⟩ := exists_retainedCompactSectionConstruction_with_reference
    (Qf := Qf) (Qr := Qr) (bf := bf) (br := br) (p₀ := p₀) (u := u) C
  exact ⟨P⟩

end JainFirst.Pairwise.NativeRelativeContinuationSection
