module

public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactLocal
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactAmbient
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment
public import JainFirst.Pairwise.CobordismFixedBoundaryVerticalFrameBounds
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.ContinuationCore

/-!
# Regularity of the compact section at zero neck length

Use the frame estimate on a smaller open region of the very same tube.
The derivative is that of the original section with both parameters
held fixed, at the common weight.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  NativeSelectedContinuationSection Native.StripAnalysis
  Unconditional.RelativeIdentityRegularity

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

private local instance compactIdentityStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

private local instance compactIdentityStateParameterNormedSpace (index : Type) [Fintype index]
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

variable {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : Λ} {p₀ : Parameter}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {L₀ L₁ : Set (Dart Edge → UnitSphere)}
  {input output : HamiltonianChord A L₀ L₁}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val}
  {δ : ℝ}

namespace RetainedCompactSectionConstruction

variable (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)

local notation "tube" => P.reference.tube
local notation "State" => StripW1p δ P.reference.planes 4

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The state slice has the original autonomous residual even at displaced
core states. The parameter c is arbitrary. -/
theorem identity_core_residual (hT : p₀.1 = 0)
    (b : State) (hb : b ∈ (tube).core) :
    P.sectionMap (b,p₀) =ᵐ[ν] fun w ↦ Real.exp (δ * |w.1|) •
      (tube).frame b w (stripResidual A ((tube).map b) w) := by
  obtain ⟨_,_,_,_,_,_,_,hCore,_⟩ := P.nativeSection
  have h := (hCore b hb p₀ (mem_of_mem_nhds (compactNeckNeighborhood_mem_nhds p₀))).2
  filter_upwards [h] with w hw
  refine hw.trans ?_
  have hEq : continuationNativeResidual (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) =
      stripResidual A := by
    rw [hT, selectedCompactRelativeData_identity]
    exact funext fun m ↦ funext (identity_residual A m)
  simp only [hEq]

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Regularity of the original strip, in any realized chart at the common
weight, transfers to the state block of this retained joint section. -/
theorem identity_state_surjective
    (H : FixedSphereProductReadoutGeometry P.reference)
    (hT : p₀.1 = 0) (hδ : 0 < δ)
    (lower upper : BraneData Model Target)
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hj₀ : cobordismFixedBoundary_embeddingBrane j₀ = lower)
    (hj₁ : cobordismFixedBoundary_embeddingBrane j₁ = upper)
    (v : Strip A input output) (hv : u.map = v.map)
    (hreg : ActualStripStateRegular lower upper δ v)
    (hFred : P.linearization.IsFredholm) :
    Surjective (fderiv ℝ (fun x : State ↦ P.sectionMap (x,p₀)) 0) := by
  let T := P.reference.tube
  let f : State → TargetLp := fun x ↦ P.sectionMap (x,p₀)
  obtain ⟨_,hSmooth,_,hD,_⟩ := P.nativeSection
  have hf : ContDiffOn ℝ ∞ f T.region :=
    hSmooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hx ↦ ⟨hx,mem_univ _⟩)
  obtain ⟨r,hr,_,K,hK,hB⟩ := H.physicalCompactTube.exists_uniform_weightedFrameNorm
    (by
      rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
      exact norm_mvfderiv_sphereProductInclusion (Dart Edge)) T H.tube_compact_eq
  let N := T.region ∩ T.fullBoundedValue ⁻¹' ball 0 r
  have hOpen : IsOpen N :=
    T.region_isOpen.inter (isOpen_ball.preimage T.fullBoundedValue.continuous)
  have h0 : (0 : State) ∈ N := by
    refine ⟨T.zero_mem_region,?_⟩
    change T.fullBoundedValue 0 ∈ ball 0 r
    rw [_root_.map_zero]
    exact mem_ball_self hr
  have hLow := P.reference.lower_tangent
  have hHigh := P.reference.upper_tangent
  rw [hj₀] at hLow
  rw [hj₁] at hHigh
  have hReal := local_spatial_realization A input output T
    lower upper hL₀ hL₁ hδ f hf (P.identity_core_residual hT) hLow hHigh
    N hOpen inter_subset_left ⟨K,hK,fun b hb ↦ hB b hb.2⟩
  obtain ⟨X,hX,hXs⟩ := compact_spatial_hamiltonian A
  have hDf : (fderiv ℝ f 0).IsFredholm := by
    rw [show fderiv ℝ f 0 = P.linearization from hD.fderiv]
    exact hFred
  exact local_spatial_surjective A input output T
    (sphereProductInclusion (Dart Edge)) (sphereProductInclusion_contMDiff (Dart Edge))
    (norm_mvfderiv_sphereProductInclusion (Dart Edge))
    (roundSpatialAmbientStructure (Dart Edge) A.complexStructure)
    (roundSpatialAmbientStructure_apply_inclusion (Dart Edge) A.complexStructure)
    (compact_spatial_structure A) X hX hXs lower upper v hreg f N inter_subset_left
    h0 hReal (P.reference.map_zero.trans hv) hDf

end RetainedCompactSectionConstruction
end JainFirst.Pairwise.NativeRelativeContinuationSection
