module

public import JainFirst.Unconditional.RelativeHomotopyRegularity.Compact
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficients
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTubeValueSmooth
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# Original compact charts and native smooth-core recovery

The actual FixedSphereProductReadout produces the finite coefficients of
the same selectedCompactRelativeData, at the same tube and radius. Its
full end paths, fixed boundary supports and tangent trace identifications
assemble exactly the OriginalCompactChart used by selection.

The full end-jet constructor retains the readout witness as well as the
chart. A native map in that tube has a smooth original coordinate: the
retained coefficient domain supplies the vertical left inverse for the
existing parametric inverse-function theorem. The actual weighted jet
then places that coordinate in the represented smooth core. No compact
feature extension, compact-support condition, replacement chart, onto
operator, Fredholm operator or regular parameter is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeHomotopyRegularity

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.NativeInterface.V2
  JainFirst.Pairwise
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Pairwise.NativeSelectedContinuationSection
  JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {Edge : Type} [Fintype Edge]

local notation "Target" => (Dart Edge → UnitSphere)
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Fibre" => (Dart Edge → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (Dart Edge → Vec3)
local notation "Feature" => CompactReadoutFeature (Dart Edge)
local notation "FeatureJet" => CompactReadoutJet (Dart Edge)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × Λ
local notation "Point" => ℝ × ℝ
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart Edge)

private local instance compactConstructTargetManifold :
    IsManifold Model ∞ Target :=
  TauCeti.instIsManifoldPi
    (I := fun _ : Dart Edge ↦ 𝓡 2) (M := fun _ : Dart Edge ↦ UnitSphere)

private local instance compactConstructFeatureProper : ProperSpace Feature :=
  FiniteDimensional.proper ℝ Feature

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}
  (Qfirst : CompactContinuationFamily (E := Edge) A B)
  (Qsecond : CompactContinuationFamily (E := Edge) B A)
  (bfirst bsecond : Λ)
  (j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere))
  (j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere))
  (δ : ℝ)
  {input output : HamiltonianChord A (range j₀) (range j₁)}

private local instance compactConstructStateNormedSpace
    (planes : Bool → ℝ → Submodule ℝ Fibre) :
    NormedSpace ℝ (StripW1p δ planes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p δ planes 4)

section Construct

variable (p₀ : Parameter) (u : (ContinuationStrip
    (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output)))

/-- Produce the literal compact selection chart from the same original
readout, retaining the tube, trace planes, background and coefficient domain. -/
theorem exists_originalCompactChart_of_retainedReadout
    (C₀ : FixedSphereProductReadout j₀ j₁ u δ (|p₀.1| + 2)) :
    ∃ C : OriginalCompactChart Qfirst Qsecond bfirst bsecond j₀ j₁
        δ input output FeatureJet,
      C.centreParameter = p₀ ∧
      C.planes = C₀.planes ∧
      HEq C.tube C₀.tube ∧
      C.background = C₀.background ∧
      C.coefficientDomain = C₀.backgroundDomain ∧
      C.physicalMap 0 = u.map := by
  obtain ⟨principal, zeroth, hPrincipal, hZeroth, hPrincipalNative, hZerothNative⟩ :=
    compact_coefficients_of_retained_readout Qfirst Qsecond bfirst bsecond C₀.tube p₀.1
      incl C₀.normalize C₀.ambientDomain_open incl.contMDiff C₀.normalize_smooth
      C₀.inclusion_mem C₀.normalize_leftInverse C₀.readout C₀.readout_smooth
      C₀.clock C₀.clock_smooth C₀.feature C₀.feature_smooth C₀.clock_eq C₀.readout_eq
      C₀.background C₀.backgroundDomain C₀.background_mem C₀.background_jet C₀.coefficientDomain
  let C : OriginalCompactChart Qfirst Qsecond bfirst bsecond j₀ j₁
      δ input output FeatureJet := {
    centreParameter := p₀
    planes := C₀.planes
    tube := C₀.tube
    centre := u
    centre_map := C₀.map_zero
    full_ends := C₀.ends
    full_sides := C₀.sides
    lower_tangent := C₀.lower_tangent
    upper_tangent := C₀.upper_tangent
    background := C₀.background
    coefficientDomain := C₀.backgroundDomain
    coefficientDomain_open := C₀.backgroundDomain_open
    principal := principal
    zeroth := zeroth
    principal_smooth := hPrincipal
    zeroth_smooth := hZeroth
    background_mem := C₀.background_mem
    principal_native := hPrincipalNative
    zeroth_native := hZerothNative }
  exact ⟨C, rfl, rfl, HEq.rfl, rfl, rfl, C₀.map_zero⟩

/-- Construct both retained witnesses from the original native strip and
its full end jets at the same weight. No physical chart or coefficient
realization is assumed; the readout remains available for core recovery. -/
theorem exists_originalCompactChart_of_fullEndJets
    (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ (C₀ : FixedSphereProductReadout j₀ j₁ u δ (|p₀.1| + 2))
      (C : OriginalCompactChart Qfirst Qsecond bfirst bsecond j₀ j₁
        δ input output FeatureJet),
      C.centreParameter = p₀ ∧
      C.planes = C₀.planes ∧
      HEq C.tube C₀.tube ∧
      C.background = C₀.background ∧
      C.coefficientDomain = C₀.backgroundDomain ∧
      C.physicalMap 0 = u.map := by
  obtain ⟨C₀⟩ := exists_fixedSphereProductReadout j₀ j₁ u hδ hEnd
    (|p₀.1| + 2) (by positivity)
  obtain ⟨C, hC⟩ := exists_originalCompactChart_of_retainedReadout
    Qfirst Qsecond bfirst bsecond j₀ j₁ δ p₀ u C₀
  exact ⟨C₀, C, hC⟩

end Construct

/-- Any regional coordinate representing an actual native compact-family
strip belongs to the same represented smooth core. The retained finite
coefficient domain supplies the genuine vertical left inverse. -/
theorem retainedCompactReadout_core_of_native
    (p₀ : Parameter) (u₀ : (ContinuationStrip
        (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond p₀.1 p₀.2)
        (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output)))
    (C₀ : FixedSphereProductReadout j₀ j₁ u₀ δ (|p₀.1| + 2))
    (hδ : 0 ≤ δ) {τ : ℝ} {c : Λ}
    {x : StripW1p δ C₀.planes 4} (hx : x ∈ C₀.tube.region)
    (v : (ContinuationStrip
        (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond τ c)
        (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output))) (hMap : C₀.tube.map x = v.map) :
    x ∈ C₀.tube.core := by
  let ξ : Point → Fibre := C₀.tube.fullBoundedValue x
  let y : Point → Ambient := incl ∘ stripMap (C₀.tube.map x)
  have hSmooth : ContMDiffOn 𝓘(ℝ, Point) Model ∞
      (stripMap (C₀.tube.map x)) closedStrip := by
    rw [hMap]
    exact v.smooth
  have hy : ContDiffOn ℝ ∞ y closedStrip :=
    (incl.contMDiff.comp_contMDiffOn hSmooth).contDiffOn
  have hEq : EqOn y (fun z ↦ C₀.readout (C₀.feature z, ξ z)) closedStrip := by
    intro z hz
    have hzVal : ξ z ∈ ball (0 : Fibre) C₀.tube.radius :=
      C₀.tube.value_ball hx (closedStripValuePoint z)
    exact (congrArg incl (C₀.tube.stripMap_eq_tube_fullBoundedValue hx hz)).trans
      (C₀.readout_eq z hz _ hzVal).symm
  have hξ : ContDiffOn ℝ ∞ ξ closedStrip := by
    intro z hz
    have hzVal : ξ z ∈ ball (0 : Fibre) C₀.tube.radius :=
      C₀.tube.value_ball hx (closedStripValuePoint z)
    have hBg : C₀.background z ∈ C₀.backgroundDomain :=
      C₀.background_mem (subset_closure (mem_range_self z))
    have hDomain := C₀.coefficientDomain ⟨hBg, hzVal⟩
    have hVertical : Injective (vertical C₀.readout (C₀.feature z, ξ z)) := by
      have hI : Injective (vertical C₀.readout ((C₀.background z).1, ξ z)) := hDomain.1
      simpa only [C₀.background_jet z hz] using hI
    obtain ⟨L, hL⟩ :=
      ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional_domain hVertical
    refine contDiffWithinAt_of_parametricImage C₀.readout_smooth hz
      (C₀.feature_smooth z hz) (C₀.tube.fullBoundedValue x).continuous.continuousWithinAt
      (hy z hz) hEq L ?_
    intro w
    simpa only [vertical, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      using hL w
  exact C₀.tube.mem_core_of_fullBoundedValue_contDiffOn hδ hx hξ

namespace OriginalCompactChart

/-- Transfer native smooth-core recovery through the exact plane/tube
equalities returned by the constructor. The fixed physical tube does not
depend on the reference neck, so no equality of centre strips is needed. -/
theorem core_of_native_of_retainedReadout
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    (C : OriginalCompactChart Qfirst Qsecond bfirst bsecond j₀ j₁ δ input output Z)
    (p₀ : Parameter) (u₀ : (ContinuationStrip
        (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond p₀.1 p₀.2)
        (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output)))
    (C₀ : FixedSphereProductReadout j₀ j₁ u₀ δ (|p₀.1| + 2))
    (hPlanes : C.planes = C₀.planes) (hTube : HEq C.tube C₀.tube)
    (hδ : 0 ≤ δ) {τ : ℝ} {c : Λ}
    {x : StripW1p δ C.planes 4} (hx : x ∈ C.tube.region)
    (v : (ContinuationStrip
        (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond τ c)
        (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output))) (hMap : C.physicalMap x = v.map) :
    x ∈ C.tube.core := by
  let TubePack := Σ planes : Bool → ℝ → Submodule ℝ Fibre,
    SpatialStripTube Model (M := Target) δ planes
  let NativeCore (T : TubePack) : Prop :=
    ∀ (τ : ℝ) (c : Λ) (x : StripW1p δ T.1 4),
      x ∈ T.2.region → ∀ v : (ContinuationStrip
          (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond τ c)
          (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output)),
        T.2.map x = v.map → x ∈ T.2.core
  have hPack : (⟨C.planes, C.tube⟩ : TubePack) = ⟨C₀.planes, C₀.tube⟩ :=
    Sigma.ext hPlanes hTube
  have hCore₀ : NativeCore ⟨C₀.planes, C₀.tube⟩ := by
    intro τ c x hx v hMap
    exact retainedCompactReadout_core_of_native
      Qfirst Qsecond bfirst bsecond j₀ j₁ δ p₀ u₀ C₀ hδ hx v hMap
  have hCore : NativeCore ⟨C.planes, C.tube⟩ := by
    rw [hPack]
    exact hCore₀
  exact hCore τ c x hx v hMap

end OriginalCompactChart

/-- Upgrade compact regional native coverage to represented smooth-core
coverage, preserving every original index, coordinate and physical map. -/
theorem originalCompact_cover_core_of_retainedReadouts
    {J I : Type} (Z : J → Type)
    [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)]
    [∀ j, ProperSpace (Z j)]
    (charts : ∀ j, OriginalCompactChart Qfirst Qsecond bfirst bsecond
      j₀ j₁ δ input output (Z j))
    (p₀ : J → Parameter) (u₀ : ∀ j, (ContinuationStrip
        (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond ((p₀ j).1) ((p₀ j).2))
        (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output)))
    (readouts : ∀ j, FixedSphereProductReadout j₀ j₁ (u₀ j) δ (|(p₀ j).1| + 2))
    (hPlanes : ∀ j, (charts j).planes = (readouts j).planes)
    (hTube : ∀ j, HEq (charts j).tube (readouts j).tube)
    (selectedChart : I → J) (hδ : 0 ≤ δ)
    (hCover : ∀ τ, 0 < τ → ∀ c (v : (ContinuationStrip
        (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond τ c)
        (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output))),
      ∃ (i : I) (x : StripW1p δ (charts (selectedChart i)).planes 4),
        x ∈ (charts (selectedChart i)).tube.region ∧
        (τ, c) ∈ compactNeckNeighborhood (charts (selectedChart i)).centreParameter.1 ∧
        (charts (selectedChart i)).physicalMap x = v.map) :
    ∀ τ, 0 < τ → ∀ c (v : (ContinuationStrip
        (selectedCompactRelativeData Qfirst Qsecond bfirst bsecond τ c)
        (fun _ ↦ range j₀) (fun _ ↦ range j₁) (Subtype.val input) (Subtype.val output))),
      ∃ (i : I) (x : StripW1p δ (charts (selectedChart i)).planes 4),
        x ∈ (charts (selectedChart i)).tube.core ∧
        (τ, c) ∈ compactNeckNeighborhood (charts (selectedChart i)).centreParameter.1 ∧
        (charts (selectedChart i)).physicalMap x = v.map := by
  intro τ hτ c v
  obtain ⟨i, x, hx, hNeck, hMap⟩ := hCover τ hτ c v
  refine ⟨i, x, ?_, hNeck, hMap⟩
  exact OriginalCompactChart.core_of_native_of_retainedReadout
    Qfirst Qsecond bfirst bsecond j₀ j₁ δ (charts (selectedChart i))
    (p₀ (selectedChart i)) (u₀ (selectedChart i)) (readouts (selectedChart i))
    (hPlanes (selectedChart i)) (hTube (selectedChart i)) hδ hx v hMap

end JainFirst.Unconditional.RelativeHomotopyRegularity
