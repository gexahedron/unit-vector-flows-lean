module

public import JainFirst.Validation.CompactIdentitySameRetainedSection
public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianIntertwining
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-! Actual native weighted state symbol at zero neck. The first jet comes
from the supplied P and the exact ordinary base A; no chart is built.
Compiler not run. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactIdentityFace

open JainFirst.Pairwise Floer Floer.V4 NativeInterface.V2 Analysis
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.RelativeIdentityRegularity Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

local instance compactIdentityNativeSymbolFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {Edge : Type} [Fintype Edge]
local notation "D" => Dart Edge
local notation "Target" => D → UnitSphere
local notation "Model" => sphereProductModel D
local notation "Form" => sphereProductForm D
local notation "Fibre" => D → R²
local notation "Ambient" => D → Vec3
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData Form}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br c : HilbertParameters}
  {j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target}
  {j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target}
  {L₀ L₁ : Set Target} {input output : HamiltonianChord A L₀ L₁}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val}
  {δ : ℝ}


variable (P : RetainedCompactSectionConstruction Qf Qr bf br (0,c) j₀ j₁ u δ)

local notation "S" => P.reference.tube
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

/-- The actual shifted physical residual vanishes at the same reference;
the entire original Hamiltonian (not a zero-H approximation) is used. -/
theorem compactIdentity_shiftedPairResidual_zero {z : Point} (hz : z ∈ Floer.openStrip) :
    S.shiftedPairResidual (fun _ ↦ (0 : Fibre)) A z 0 = 0 := by
  have hR : continuationNativeResidual (selectedCompactRelativeData Qf Qr bf br 0 c)
      (S.map 0) z = 0 := by
    rw [P.reference.map_zero]
    exact u.equation z hz
  have hEq := S.continuationZerothResidualInFrame_eq_framed_origin
    (selectedCompactRelativeData Qf Qr bf br 0 c) hz
  rw [hR, map_zero, selectedCompactRelativeData_identity, identity_zeroth] at hEq
  simpa only [SpatialStripTube.shiftedPairResidual, fderivWithin_const,
    ContinuousLinearMap.zero_apply, map_zero, zero_add, add_zero] using hEq

/-- Literal weighted output of the supplied state derivative is the true
full-H first jet at displacement zero, acting on all three measured slots. -/
theorem compactIdentity_linearization_shiftedPairFirstJet_ae
    (b : StripW1p δ P.reference.planes 4) :
    P.linearization b =ᵐ[ν]
      fun z ↦ S.shiftedPairFirstJet A (fun _ ↦ (0 : Fibre)) z (b.val z) := by
  obtain ⟨_, _, _, _, _, hLin, _, _, _, _⟩ := P.nativeSection
  filter_upwards [hLin b, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z h _
  have hZ :
      S.continuationZerothResidualInFrame (ContinuationData.ofStripData A) z =
        S.pairZerothResidualInFrame A z :=
    funext (identity_zeroth S A z)
  rw [selectedCompactRelativeData_identity, identity_principal, hZ] at h
  simpa only [SpatialStripTube.shiftedPairFirstJet, SpatialStripTube.shiftedPairResidual,
    fderivWithin_const, ContinuousLinearMap.zero_apply, map_zero, zero_add, add_zero] using h

end JainFirst.Unconditional.CompactIdentityFace
