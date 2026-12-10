module

public import JainFirst.Unconditional.RelativeHomotopyRegularity.Original
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsReconstruction

/-!
# Native coordinates lie in the original represented smooth core

The tube core is the regional range of smooth represented weighted jets.
It does not require compact support. A native map represented in a retained
relative tube is smooth on the closed strip. The producer's actual compact
feature and smooth finite readout recover smoothness of its coordinate;
weak derivative uniqueness then recovers the complete weighted raw jet.

The final theorem upgrades regional native chart coverage to the core
coverage used by the relative selector. It retains the same chart, state,
neck, relative parameter and physical map. No Fredholm, onto or regularity
premise is used, and no new chart or cylindrical member is selected.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeHomotopyRegularity

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.NativeInterface.V2
  JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 4800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V Edge : Type} [Fintype V] [Fintype Edge] [DecidableEq Edge]
  {G : Graph V Edge} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : Edge}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart Edge → Vec3} {Uend : Set (Dart Edge → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Feature" => ReferenceFeature RD
local notation "Point" => ℝ × ℝ
local notation "Λ" => HilbertParameters
local notation "RelativeParameter" => Λ × Λ
local notation "Parameter" => ℝ × RelativeParameter
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart Edge)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion RD

local instance retainedCoreTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance retainedCoreTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily hRef Up hUp a Uend}
  (hQ : EndMembers G φ edge hRef Up hUp hR a Uend Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset Edge) (p b : Λ)

local notation "WB" => JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W

variable {forward : Bool}
  (Kfirst : Family G φ edge hRef Up hUp hR WB s a
    (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef Up hUp hR WB s a
    (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : Λ) (δ : ℝ)
  {input output : HamiltonianChord (retainedData hQ W p s b)
    (movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
    (upperBrane edge hR s).support}

private local instance coreStateNormedSpace
    (planes : Bool → ℝ → Submodule ℝ Fibre) :
    NormedSpace ℝ (StripW1p δ planes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p δ planes 4)

/-- A regional coordinate representing an actual native strip belongs to
the retained smooth core. This uses the actual finite readout at the same
neck; compact support of the coordinate is neither assumed nor concluded. -/
theorem retainedMovingReadout_core_of_native
    (p₀ : Parameter) (u₀ : (ContinuationStrip
      (translatedData (Family.family Kfirst) (Family.family Ksecond)
        bfirst bsecond (p₀.1) (p₀.2))
      (lowerTrack G edge hRef Up hUp WB a forward (p₀.1))
      (fun _ ↦ BraneData.support (upperBrane edge hR s))
      (Subtype.val input) (Subtype.val output)))
    (C₀ : RetainedMovingReferenceReadout hQ W s p b
      Kfirst Ksecond bfirst bsecond p₀ u₀ δ)
    (hδ : 0 ≤ δ) {τ : ℝ} {c : RelativeParameter}
    (hτ : (τ, c) ∈ movingNeckNeighborhood p₀.1)
    {x : StripW1p δ C₀.planes 4} (hx : x ∈ C₀.tube.region)
    (v : (ContinuationStrip
      (translatedData (Family.family Kfirst) (Family.family Ksecond)
        bfirst bsecond (τ) (c))
      (lowerTrack G edge hRef Up hUp WB a forward (τ))
      (fun _ ↦ BraneData.support (upperBrane edge hR s))
      (Subtype.val input) (Subtype.val output)))
    (hMap : (relativeMovingTube WB forward C₀.tube p₀.1 τ).map x = v.map) :
    x ∈ C₀.tube.core := by
  let S := relativeMovingTube WB forward C₀.tube p₀.1 τ
  let readout : Feature × Fibre → Ambient :=
    fun q ↦ relativePhysicalReadout WB forward p₀.1 C₀.clock C₀.readout (τ, q)
  have hFeature : ContDiffOn ℝ ∞ (stripMap C₀.compactFeature) closedStrip := by
    rw [← C₀.feature_eq_stripMap]
    exact C₀.feature_smooth
  have hReadout : ContDiff ℝ ∞ readout :=
    (contDiff_relativePhysicalReadout WB forward p₀.1
      C₀.clock_smooth C₀.readout_smooth).comp (contDiff_const.prodMk contDiff_id)
  have hRead : ∀ z ∈ closedStrip, ∀ y ∈ ball (0 : Fibre) S.radius,
      readout (stripMap C₀.compactFeature z, y) = incl (S.tube (z, y)) := by
    intro z hz y hy
    change relativePhysicalReadout WB forward p₀.1 C₀.clock C₀.readout
      (τ, (stripMap C₀.compactFeature z, y)) = _
    rw [← C₀.feature_eq_stripMap]
    exact relativePhysicalReadout_eq_tube WB forward p₀.1 hτ
      C₀.tube C₀.clock C₀.readout C₀.feature C₀.clock_eq C₀.readout_eq hz hy
  have hxS : x ∈ S.region := hx
  have hSmooth : ContMDiffOn 𝓘(ℝ, Point) Model ∞
      (stripMap (S.map x)) closedStrip := by
    change ContMDiffOn 𝓘(ℝ, Point) Model ∞
      (stripMap ((relativeMovingTube WB forward C₀.tube p₀.1 τ).map x)) closedStrip
    rw [hMap]
    exact v.smooth
  have hValue := S.continuation_value_smooth_of_physicalSmooth
    incl C₀.compactFeature hFeature readout hReadout hRead hxS hSmooth
  exact S.mem_core_of_fullBoundedValue_contDiffOn hδ hxS hValue

namespace OriginalMovingChart

/-- Transfer the derived core recovery to the exact original chart
assembled from the retained readout, using the stored trace-plane equality
and heterogeneous equality of its dependent tube. Only its reference
parameter must agree; equality of the native centre strips is unnecessary. -/
theorem core_of_native_of_retainedReadout
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    (C : OriginalMovingChart hQ W Kfirst Ksecond bfirst bsecond δ input output Z)
    (p₀ : Parameter) (u₀ : (ContinuationStrip
      (translatedData (Family.family Kfirst) (Family.family Ksecond)
        bfirst bsecond (p₀.1) (p₀.2))
      (lowerTrack G edge hRef Up hUp WB a forward (p₀.1))
      (fun _ ↦ BraneData.support (upperBrane edge hR s))
      (Subtype.val input) (Subtype.val output)))
    (C₀ : RetainedMovingReferenceReadout hQ W s p b
      Kfirst Ksecond bfirst bsecond p₀ u₀ δ)
    (hParameter : C.centreParameter = p₀)
    (hPlanes : C.planes = C₀.planes) (hTube : HEq C.tube C₀.tube)
    (hδ : 0 ≤ δ) {τ : ℝ} {c : RelativeParameter}
    (hτ : (τ, c) ∈ movingNeckNeighborhood C.centreParameter.1)
    {x : StripW1p δ C.planes 4} (hx : x ∈ C.tube.region)
    (v : (ContinuationStrip
      (translatedData (Family.family Kfirst) (Family.family Ksecond)
        bfirst bsecond (τ) (c))
      (lowerTrack G edge hRef Up hUp WB a forward (τ))
      (fun _ ↦ BraneData.support (upperBrane edge hR s))
      (Subtype.val input) (Subtype.val output))) (hMap : C.physicalMap τ x = v.map) :
    x ∈ C.tube.core := by
  subst p₀
  let TubePack := Σ planes : Bool → ℝ → Submodule ℝ Fibre,
    SpatialStripTube Model (M := Target) δ planes
  let NativeCore (T : TubePack) : Prop :=
    ∀ (τ : ℝ) (c : RelativeParameter) (x : StripW1p δ T.1 4),
      x ∈ T.2.region →
      (τ, c) ∈ movingNeckNeighborhood C.centreParameter.1 →
      ∀ v : (ContinuationStrip
        (translatedData (Family.family Kfirst) (Family.family Ksecond)
          bfirst bsecond (τ) (c))
        (lowerTrack G edge hRef Up hUp WB a forward (τ))
        (fun _ ↦ BraneData.support (upperBrane edge hR s))
        (Subtype.val input) (Subtype.val output)),
        (relativeMovingTube WB forward T.2 C.centreParameter.1 τ).map x = v.map →
        x ∈ T.2.core
  have hPack : (⟨C.planes, C.tube⟩ : TubePack) = ⟨C₀.planes, C₀.tube⟩ :=
    Sigma.ext hPlanes hTube
  have hCore₀ : NativeCore ⟨C₀.planes, C₀.tube⟩ := by
    intro τ c x hx hτ v hMap
    exact retainedMovingReadout_core_of_native hQ W s p b
      Kfirst Ksecond bfirst bsecond δ C.centreParameter u₀ C₀
      hδ hτ hx v hMap
  have hCore : NativeCore ⟨C.planes, C.tube⟩ := by
    rw [hPack]
    exact hCore₀
  exact hCore τ c x hx hτ v hMap

end OriginalMovingChart

/-- The native chart-cover predecessor may supply regional coordinates.
For charts retaining their genuine readouts, their smooth-core membership
is a consequence. The same index and state witness upgrade the cover. -/
theorem originalMoving_cover_core_of_retainedReadouts
    {J I : Type} (Z : J → Type)
    [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)]
    [∀ j, ProperSpace (Z j)]
    (charts : ∀ j, OriginalMovingChart hQ W Kfirst Ksecond
      bfirst bsecond δ input output (Z j))
    (p₀ : J → Parameter) (u₀ : ∀ j, (ContinuationStrip
      (translatedData (Family.family Kfirst) (Family.family Ksecond)
        bfirst bsecond ((p₀ j).1) ((p₀ j).2))
      (lowerTrack G edge hRef Up hUp WB a forward ((p₀ j).1))
      (fun _ ↦ BraneData.support (upperBrane edge hR s))
      (Subtype.val input) (Subtype.val output)))
    (readouts : ∀ j, RetainedMovingReferenceReadout hQ W s p b
      Kfirst Ksecond bfirst bsecond (p₀ j) (u₀ j) δ)
    (hParameter : ∀ j, (charts j).centreParameter = p₀ j)
    (hPlanes : ∀ j, (charts j).planes = (readouts j).planes)
    (hTube : ∀ j, HEq (charts j).tube (readouts j).tube)
    (selectedChart : I → J) (hδ : 0 ≤ δ)
    (hCover : ∀ τ, 0 < τ → ∀ c (v : (ContinuationStrip
      (translatedData (Family.family Kfirst) (Family.family Ksecond)
        bfirst bsecond (τ) (c))
      (lowerTrack G edge hRef Up hUp WB a forward (τ))
      (fun _ ↦ BraneData.support (upperBrane edge hR s))
      (Subtype.val input) (Subtype.val output))),
      ∃ (i : I) (x : StripW1p δ (charts (selectedChart i)).planes 4),
        x ∈ (charts (selectedChart i)).tube.region ∧
        (τ, c) ∈ movingNeckNeighborhood (charts (selectedChart i)).centreParameter.1 ∧
        (charts (selectedChart i)).physicalMap τ x = v.map) :
    ∀ τ, 0 < τ → ∀ c (v : (ContinuationStrip
      (translatedData (Family.family Kfirst) (Family.family Ksecond)
        bfirst bsecond (τ) (c))
      (lowerTrack G edge hRef Up hUp WB a forward (τ))
      (fun _ ↦ BraneData.support (upperBrane edge hR s))
      (Subtype.val input) (Subtype.val output))),
      ∃ (i : I) (x : StripW1p δ (charts (selectedChart i)).planes 4),
        x ∈ (charts (selectedChart i)).tube.core ∧
        (τ, c) ∈ movingNeckNeighborhood (charts (selectedChart i)).centreParameter.1 ∧
        (charts (selectedChart i)).physicalMap τ x = v.map := by
  intro τ hτ c v
  obtain ⟨i, x, hx, hNeck, hMap⟩ := hCover τ hτ c v
  refine ⟨i, x, ?_, hNeck, hMap⟩
  exact OriginalMovingChart.core_of_native_of_retainedReadout hQ W s p b
    Kfirst Ksecond bfirst bsecond δ (charts (selectedChart i))
    (p₀ (selectedChart i)) (u₀ (selectedChart i)) (readouts (selectedChart i))
    (hParameter (selectedChart i)) (hPlanes (selectedChart i)) (hTube (selectedChart i))
    hδ hNeck hx v hMap

end JainFirst.Unconditional.RelativeHomotopyRegularity

