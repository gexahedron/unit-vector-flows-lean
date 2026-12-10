module

public import JainFirst.Pairwise.CobordismFixedBoundaryParameterizedStateReadout
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionDerivative
public import JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents
public import JainFirst.Pairwise.CobordismFixedBoundaryVerticalFrameBounds
public import JainFirst.Pairwise.CobordismFixedBoundaryFullAmbientNorm
public import JainFirst.Unconditional.CrossBlock.Interface
public import JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity
public import JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity
import all JainFirst.NativeInterface.V2.StripSectionChartRelative
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.NativeInterface.Sobolev

/-!
# Physical residual of the original certified cylindrical section

The original certified section has the literal physical strip residual on
its dense smooth core inside any value ball bounded by the supplied spatial
and compact tube radii.  This identification preserves the tube, frame,
completed section and weight.  The identity-slice comparison in
`CertifiedIdentity` uses it to recover the same certified state derivative.

The separate realized-chart and stage wrappers formerly in this module are
preserved as uncompiled research under
`docs/research/relative-identity-aa86/uncompiled/realized-wrappers-926a/`.
They are not used by the actual selected moving-section construction.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Pairwise Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "μ" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section CertifiedSection

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix)
  (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀)
  (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁)

local notation "Features" => CobordismFixedBoundaryFeatures E W
local notation "Jets" => CobordismFixedBoundarySpatialJets E W
local notation "planes" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁
local notation "State" => StripW1p δ planes 4

local instance : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
local instance : FiniteDimensional ℝ (Point →L[ℝ] Features) :=
  ContinuousLinearMap.finiteDimensional
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace E := FiniteDimensional.proper ℝ E

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The selected section has the literal original physical residual on every
smaller value ball.  Its tube, full original radius, frames and completed
section function are preserved. -/
theorem certifiedSection_residual_on_valueBall
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    {r : ℝ} (hrS : r ≤ C.S.radius) (hrT : r ≤ T.radius) :
    ∀ b ∈ C.S.core ∩ (C.S.fullBoundedValue ⁻¹' ball 0 r),
      (C.sectionMap b : Point → E) =ᵐ[μ] fun z ↦
        Real.exp (δ * |z.1|) • C.S.frame b z (stripResidual A (C.S.map b) z) := by
  intro b hb
  obtain ⟨ξ,hξ,hjet⟩ := C.S.core_realized hb.1
  have hMargin (z : Point) (hz : z ∈ closedStrip) : ξ z ∈ ball 0 T.radius := by
    rw [← C.S.fullBoundedValue_smooth ξ b hξ hjet hz]
    apply mem_ball_zero_iff.mpr
    exact (((C.S.fullBoundedValue b).norm_coe_le_norm z).trans_lt
      (mem_ball_zero_iff.mp hb.2)).trans_le hrT
  have hBase : ∀ z ∈ closedStrip, C.zerothResidual (C.background z,0) = 0 := by
    intro z hz
    rw [C.zerothResidual_eq]
    exact C.baseResidual_zero z hz
  have hCore := C.S.spatialSection_smoothCore C.background C.U C.U_open
    C.principal C.zerothResidual C.principal_smooth C.zerothResidual_smooth
    C.background_mem hBase ξ b (by
        rw [C.S.region_eq_fullBoundedValue_preimage]
        exact ball_subset_ball hrS hb.2) hξ hjet
  filter_upwards [hCore,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hFormula hz
  have hPhysical := C.supportedParameterizedStateResidual_eq_physical
    (fun _ : Unit ↦ A) u.smooth () hZero ξ b (by
        rw [C.S.region_eq_fullBoundedValue_preimage]
        exact ball_subset_ball hrS hb.2) hξ hjet hMargin hz
  rw [C.supportedParameterizedPrincipal_eq_referenceAt (fun _ : Unit ↦ A) ()
      (fun _ ↦ rfl),
    C.supportedParameterizedZerothResidual_eq_referenceAt (fun _ : Unit ↦ A) ()
      (fun _ ↦ rfl)] at hPhysical
  exact hFormula.trans (congrArg (Real.exp (δ * |z.1|) • ·) hPhysical)

end CertifiedSection

end JainFirst.Unconditional.RelativeIdentityRegularity
