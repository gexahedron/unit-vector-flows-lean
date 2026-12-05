module

public import JainFirst.Pairwise.NativeSelectedStageInverseReadback
public import JainFirst.Analysis.FredholmValueEstimate
public import JainFirst.Floer.V4.PairExistence.SpatialStripCoefficientOperator
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.V2.StripSpaces

/-! Native map topology determines the original weighted topology on zeros
of the exact retained section. The linearization is only Fredholm. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

private theorem retained_embed_physical_of_readout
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

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Maps" => C(Square,Pt)
local notation "Values" => (Point →ᵇ Fibre)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "σ" => sphereProductForm D

local instance inverseTopologyExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- On one open neighbourhood of the original compactified map, its
full-region completed zeros embed in the native map space. Neither a
small weighted norm nor an inverse of the Fredholm derivative is assumed. -/
theorem exists_nativeZeroTopology {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (hδ : 0 ≤ δ) (hFred : C.linearization.IsFredholm) :
    ∃ O : Set Maps, IsOpen O ∧ u.map ∈ O ∧
      IsEmbedding (fun b : {b : StripW1p δ C.planes 4 //
        b ∈ C.chart.region ∧ C.chart.map b ∈ O ∧ C.chart.sectionMap b = 0} ↦ C.chart.map b.val) := by
  let State := StripW1p δ C.planes 4
  let : CompleteSpace State := Submodule.topologicalClosure.completeSpace _
  let principal := mixedStageCompatibleCoreSpatialPrincipal G φ axes
    (MixedStageCompatibleCoreMap.ofStrip G u) A.complexStructure
  let residual := mixedStageCompatibleCoreSpatialZerothResidual G φ axes
    (MixedStageCompatibleCoreMap.ofStrip G u) A.complexStructure
  let B : Values → State →L[ℝ] StripLp (E := Fibre) 4 :=
    C.tube.spatialValueOperator C.background C.domain C.domain_open principal residual
      C.principal_smooth C.residual_smooth
  have hB : ContinuousOn B (ball (0 : Values) C.tube.radius) :=
    (C.tube.contDiffOn_spatialValueOperator C.background C.domain C.domain_open principal residual
      C.principal_smooth C.residual_smooth C.background_mem).continuousOn
  have hB0 : B 0 = C.linearization :=
    C.tube.spatialValueOperator_zero C.background C.domain C.domain_open principal residual
      C.principal_smooth C.residual_smooth C.background_mem
  have hEq (b : State) : C.chart.sectionMap b = B (C.tube.fullBoundedValue b) b :=
    C.tube.spatialSection_eq_spatialValueOperator C.background C.domain C.domain_open principal residual
      C.principal_smooth C.residual_smooth b
  obtain ⟨r,hr,_,hValue⟩ := exists_isEmbedding_value_on_small_zeroSet C.linearization
    C.tube.fullBoundedValue hFred.isClosed_range hFred.finite_ker
    (C.tube.fullBoundedValue_injective hδ).injOn B (ball (0 : Values) C.tube.radius)
    isOpen_ball (mem_ball_self C.tube.radius_pos) hB hB0
  let S : Set State := {b | C.tube.fullBoundedValue b ∈ ball (0 : Values) r ∧ C.chart.sectionMap b = 0}
  let Z : Set State := {b | C.tube.fullBoundedValue b ∈ ball (0 : Values) r ∧
    B (C.tube.fullBoundedValue b) b = 0}
  have hSub : S ⊆ Z := fun b hb ↦ ⟨hb.1,(hEq b).symm.trans hb.2⟩
  have hEmbed : IsEmbedding (fun b : S ↦ C.tube.fullBoundedValue b.val) :=
    hValue.comp (IsEmbedding.inclusion hSub)
  obtain ⟨O,R,hO,h0,hR,hR0,hRecover⟩ := exists_continuousBoundedReadback G φ C
  exact retained_embed_physical_of_readout C.chart.map C.chart.sectionMap C.tube.fullBoundedValue
    C.chart.region u.map O R r hO h0 hR hR0 C.tube.continuousOn_map hRecover hr hEmbed

end JainFirst.Pairwise.NativeSelectedStageInverse
