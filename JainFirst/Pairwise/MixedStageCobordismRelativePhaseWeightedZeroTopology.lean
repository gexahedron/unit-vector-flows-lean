module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedBoundedReadback
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionOps
public import JainFirst.Floer.V4.PairExistence.SpatialStripCoefficientOperator
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import JainFirst.Analysis.FredholmValueEstimate
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.V2.StripSpaces
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionOps
import Mathlib.Topology.ContinuousMap.Compact

/-! Compact-open maps determine the original weighted Banach topology
on small completed zeros. The compactified mixed tube supplies the
genuine value reader. The exact nonlinear section uses only that value
in its operator coefficients, so a Fredholm estimate recovers the
weighted state without a priori weighted closeness. -/

public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 40000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ

private theorem phaseWeighted_embed_physical_of_readout
    {X Y M₁ Z : Type*} [TopologicalSpace X] [TopologicalSpace M₁] [NormedAddCommGroup Z]
    [Zero Y] (physical : X → M₁) (sec : X → Y) (V : X → Z) (K : Set X)
    (centre : M₁) (O : Set M₁) (R : M₁ → Z) (r : ℝ)
    (hO : IsOpen O) (h0 : centre ∈ O) (hR : ContinuousOn R O) (hR0 : R centre = 0)
    (hPhys : ContinuousOn physical K)
    (hRecover : ∀ b : X, b ∈ K → physical b ∈ O → R (physical b) = V b)
    (hr : 0 < r)
    (hEmbed : IsEmbedding (fun b : {b : X // V b ∈ ball (0 : Z) r ∧ sec b = 0} ↦ V b.val)) :
    ∃ U : Set M₁, IsOpen U ∧ centre ∈ U ∧
      IsEmbedding (fun b : {b : X // b ∈ K ∧ physical b ∈ U ∧ sec b = 0} ↦ physical b.val) := by
  let U := O ∩ R ⁻¹' ball (0 : Z) r
  have hU : IsOpen U := hR.isOpen_inter_preimage hO isOpen_ball
  have hU0 : centre ∈ U := ⟨h0, by
    change R centre ∈ ball (0 : Z) r
    rw [hR0]
    exact mem_ball_self hr⟩
  refine ⟨U,hU,hU0,?_⟩
  let S : Set X := {b | b ∈ K ∧ physical b ∈ U ∧ sec b = 0}
  let Z₀ : Set X := {b | V b ∈ ball (0 : Z) r ∧ sec b = 0}
  have hSub : S ⊆ Z₀ := fun b hb ↦ ⟨by
    rw [← hRecover b hb.1 hb.2.1.1]
    exact hb.2.1.2, hb.2.2⟩
  let lift (b : S) : U := ⟨physical b.val,b.property.2.1⟩
  have hLift : Continuous lift :=
    (hPhys.comp_continuous continuous_subtype_val (fun b : S ↦ b.property.1)).subtype_mk
      (fun b : S ↦ b.property.2.1)
  have hRead : Continuous (fun m : U ↦ R m.val) :=
    continuousOn_iff_continuous_domRestrict.1 (hR.mono inter_subset_left)
  have hComp : (fun m : U ↦ R m.val) ∘ lift = fun b : S ↦ V b.val := by
    funext b
    exact hRecover b.val b.property.1 b.property.2.1.1
  have hE : IsEmbedding ((fun m : U ↦ R m.val) ∘ lift) :=
    hComp.symm ▸ hEmbed.comp (IsEmbedding.inclusion hSub)
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hLift hRead hE)

local instance mixedStageCobordismRelativePhaseZeroTopologyP4 : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

private theorem phase_nativeValueOperator_facts
    {E₁ H₁ M₁ Z : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [ProperSpace E₁]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [MetricSpace M₁] [ChartedSpace H₁ M₁]
    {η : ℝ} {P : Bool → ℝ → Submodule ℝ E₁}
    (S : SpatialStripTube I₁ (M := M₁) η P) (bg : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (J : Z × E₁ → E₁ →L[ℝ] E₁) (f : Z × E₁ → E₁)
    (hJ : ContDiffOn ℝ ∞ J (U ×ˢ ball 0 S.radius))
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 S.radius))
    (hbg : bg ∈ boundedCompositionDomain U) :
    let B := S.spatialValueOperator bg U hU J f hJ hf
    ContinuousOn B (ball (0 : (Point →ᵇ E₁)) S.radius) ∧
      B 0 = S.spatialLinearization bg U hU J f hJ hf ∧
      ∀ b : StripW1p η P 4, S.spatialSection bg U hU J f hJ hf b =
        B (S.fullBoundedValue b) b := by
  dsimp only
  have hB := S.contDiffOn_spatialValueOperator bg U hU J f hJ hf hbg
  exact ⟨hB.continuousOn, S.spatialValueOperator_zero bg U hU J f hJ hf hbg,
    S.spatialSection_eq_spatialValueOperator bg U hU J f hJ hf⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(Square,M)} (F : CobordismFixedBoundaryAmbientFrame i u₀)
  (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix)
  {form : SmoothTwoForm I M} {A : StripData form}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "Maps" => C(Square,M)
local notation "Values" => (Point →ᵇ E)
local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

local notation "State" => StripW1p δ planes 4

local instance mixedStageCobordismRelativePhaseZeroTopologyFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E
local instance mixedStageCobordismRelativePhaseZeroTopologyOperatorFinite : FiniteDimensional ℝ (E →L[ℝ] W) :=
  ContinuousLinearMap.finiteDimensional
local instance mixedStageCobordismRelativePhaseZeroTopologyFeatureFinite : FiniteDimensional ℝ (Point →L[ℝ] Features) :=
  ContinuousLinearMap.finiteDimensional
local instance mixedStageCobordismRelativePhaseZeroTopologyJetsProper : ProperSpace Jets :=
  FiniteDimensional.proper ℝ Jets


variable (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

private def phaseWeightedValueOperator : Values → State →L[ℝ] StripLp (E := E) 4 :=
  C.S.spatialValueOperator (Z := Jets) C.background C.U C.U_open C.principal
    C.zerothResidual C.principal_smooth C.zerothResidual_smooth

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1800000 in
omit [I.Boundaryless] in
private theorem phaseWeightedValueOperator_facts :
    let B := phaseWeightedValueOperator F T C
    ContinuousOn B (ball (0 : Values) C.S.radius) ∧ B 0 = C.linearization ∧
      ∀ b : State, C.sectionMap b = B (C.S.fullBoundedValue b) b := by
  dsimp only
  unfold phaseWeightedValueOperator CobordismFixedBoundarySpatialSectionData.linearization
    CobordismFixedBoundarySpatialSectionData.sectionMap
  have H := phase_nativeValueOperator_facts (E₁ := E) (H₁ := H) (M₁ := M) (Z := Jets)
    (I₁ := I) (η := δ) (P := planes) C.S C.background C.U C.U_open
    C.principal C.zerothResidual C.principal_smooth C.zerothResidual_smooth C.background_mem
  exact H

omit [I.Boundaryless] in
private theorem phaseWeightedValue_embeds_sectionZeros
    (hδ : 0 ≤ δ) (hFred : C.linearization.IsFredholm) :
    ∃ r > (0 : ℝ),
      IsEmbedding (fun b : {b : State // C.S.fullBoundedValue b ∈ ball (0 : Values) r ∧ C.sectionMap b = 0} ↦
        C.S.fullBoundedValue b.val) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : CompleteSpace State := Submodule.topologicalClosure.completeSpace _
  obtain ⟨hB,hB0,hEq⟩ := phaseWeightedValueOperator_facts F T C
  obtain ⟨r, hr, _, hValue⟩ := exists_isEmbedding_value_on_small_zeroSet C.linearization
    C.S.fullBoundedValue hFred.isClosed_range hFred.finite_ker (C.S.fullBoundedValue_injective hδ).injOn
    (phaseWeightedValueOperator F T C) (ball (0 : Values) C.S.radius) isOpen_ball (mem_ball_self C.S.radius_pos)
    hB hB0
  let S : Set State := {b | C.S.fullBoundedValue b ∈ ball (0 : Values) r ∧ C.sectionMap b = 0}
  let Z : Set State := {b | C.S.fullBoundedValue b ∈ ball (0 : Values) r ∧
    phaseWeightedValueOperator F T C (C.S.fullBoundedValue b) b = 0}
  have hSub : S ⊆ Z := fun b hb ↦ ⟨hb.1, (hEq b).symm.trans hb.2⟩
  exact ⟨r,hr,hValue.comp (IsEmbedding.inclusion hSub)⟩

/-- Compact-open inverse continuity on the same completed weighted zeros
inside a genuine open ambient map neighbourhood, not a prior smallness
assumption in the weighted norm. -/
theorem exists_mixedStageCobordismRelativePhaseWeightedZeroTopology
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u₀) closedStrip)
    (hδ : 0 ≤ δ) (hFred : C.linearization.IsFredholm) :
    ∃ O : Set Maps, IsOpen O ∧ u₀ ∈ O ∧
      IsEmbedding (fun b : {b : State // b ∈ C.S.region ∧ C.S.map b ∈ O ∧ C.sectionMap b = 0} ↦
        C.S.map b.val) := by
  obtain ⟨r,hr,hValue⟩ := phaseWeightedValue_embeds_sectionZeros F T C hδ hFred
  obtain ⟨V,R,hV,hV0,hR,hR0,hRecover⟩ :=
    exists_mixedStageCobordismRelativePhase_continuousBoundedReadback F T C.S C.compactTube_eq hu
  exact phaseWeighted_embed_physical_of_readout C.S.map C.sectionMap C.S.fullBoundedValue C.S.region
    u₀ V R r hV hV0 hR hR0 C.S.continuousOn_map hRecover hr hValue

end JainFirst.Pairwise
