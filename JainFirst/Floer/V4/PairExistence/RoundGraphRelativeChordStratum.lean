module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeJointCenter
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeCutoffTails
public import JainFirst.Floer.V4.PairExistence.RoundGraphPhysicalWeightedCarrier
public import JainFirst.Floer.V4.PairExistence.RoundGraphWeightedReadout
public import JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity
public import JainFirst.Analysis.SeparableHilbertParameters
import all JainFirst.Native.SmoothAmbientHilbertParameters
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity
import all JainFirst.Floer.Strip

/-! Countable Sard–Smale on the actual weighted parameter-and-strip carrier. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label} {Collar : Set (Dart E → UnitSphere)}
  (A : RoundGraphRelativeHilbertPair G φ X Y Collar)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ref" => roundGraphHeightPairData G φ X Y
local notation "i" => sphereProductInclusion D
local notation "L" Z => V2.decoratedLabels G Z
local notation "B" Z => NativeInterface.V2.graphBranes G φ (V2.decoration Z)
local notation "Λ" => HilbertParameters
local notation "μ" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (a : Λ) {input output : HamiltonianChord (A.data a) (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  (u : Strip (A.data a) input output) (δ : ℝ)

/-- All data needed to compare the actual current derivative in the
original off-center chart with a newly centered chart at the same solution. -/
structure RoundGraphRelativeStripRegular where
  referenceParameter : Λ
  referenceInput : HamiltonianChord (A.data referenceParameter) (L X) (L Y)
  referenceOutput : HamiltonianChord (A.data referenceParameter) (L X) (L Y)
  input_map : referenceInput.val = input.val
  output_map : referenceOutput.val = output.val
  reference : Strip (A.data referenceParameter) referenceInput referenceOutput
  chart : RoundGraphRelativeJointCenter G φ A referenceParameter reference δ
  coordinate : StripW1p δ (roundGraphSpatialPlanes G φ
    (HeightGraphStripMap.ofStrip G X Y reference) chart.transport) 4
  coordinate_core : coordinate ∈ chart.tube.core
  coordinate_region : coordinate ∈ chart.region
  actual_map : chart.tube.map coordinate = u.map
  equation_zero : chart.equation (coordinate, a) = 0
  derivative_onto : Surjective (fderiv ℝ
    (chart.tube.spatialSection chart.background chart.features chart.features_open
      (roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y reference) (A.data a).complexStructure)
      (roundGraphSpatialZerothResidual G φ (HeightGraphStripMap.ofStrip G X Y reference) (A.data a).complexStructure)
      (chart.gSmooth a) (chart.fSmooth a)) coordinate)

variable {a u δ}

/-- The stronger witness includes a genuine retyped native full-state chart
whose actual nonlinear residual has onto state derivative at the strip. -/
theorem RoundGraphRelativeStripRegular.actualStripStateRegular
    (r : RoundGraphRelativeStripRegular G φ A a u δ) :
    ActualStripStateRegular (B X) (B Y) δ u := by
  let c := r.chart.tube.spatialSectionChart r.chart.background r.chart.features r.chart.features_open
    (roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y r.reference)
      (A.data r.referenceParameter).complexStructure)
    (roundGraphSpatialZerothResidual G φ (HeightGraphStripMap.ofStrip G X Y r.reference)
      (A.data r.referenceParameter).complexStructure)
    (r.chart.gSmooth r.referenceParameter) (r.chart.fSmooth r.referenceParameter)
    (A.data r.referenceParameter) r.referenceInput r.referenceOutput
  let f := fun b ↦ r.chart.equation (b, a)
  let c' := c.withRelativeSection input output r.chart.region f
  have hSmooth : ContDiffOn ℝ ∞ f r.chart.region :=
    r.chart.equation_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ h ↦ ⟨h, mem_univ _⟩)
  have hReal := c.withRelativeSection_realized input output (B X) (B Y)
    r.chart.section_realized r.chart.region r.chart.region_open r.chart.region_subset f hSmooth
    (fun b hb ↦ r.chart.equation_literal b ⟨hb.2, hb.1⟩ a)
  refine ⟨c', hReal, r.coordinate, ⟨r.coordinate_core, r.coordinate_region⟩,
    r.actual_map, r.equation_zero, ?_⟩
  change Surjective (fderiv ℝ f r.coordinate)
  rw [r.chart.fderiv_fixedSpatial G φ A r.referenceParameter a r.coordinate_region]
  exact r.derivative_onto

variable (input₀ output₀ : HamiltonianChord (roundGraphHeightPairData G φ X Y)
  (V2.decoratedLabels G X) (V2.decoratedLabels G Y)) (δ : ℝ)

local notation "chord" p => roundGraphRelativeHilbertPair_chordEquiv G φ A p
local notation "Strips" p => Strip (A.data p) ((chord p) input₀) ((chord p) output₀)

/-- The dependent carrier keeps the same physical chord representatives for
every parameter. Only actual native nonstationary maps are members. -/
abbrev RoundGraphRelativeChordStratum :=
  Σ p : Λ, {u : Strips p // u.Nonstationary}

/-- The genericity argument uses actual weighted neighborhoods on one
fixed physical chord stratum, with no bounded-index restriction. -/
theorem residual_roundGraphRelative_regularChordStratum
    (hδ : 0 < δ) {rate : ℝ} (hRate : δ < rate) (ends : Bool → Point → Ambient)
    (hEnds : ∀ out, ContDiffOn ℝ ∞ (ends out) closedStrip)
    (hDecay : ∀ (a : Λ) (u : Strips a) (out : Bool) (k : ℕ),
      ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ w ∈ closedStrip,
        (if out then w.1 ≤ -R else R ≤ w.1) →
        ‖iteratedFDerivWithin ℝ k (i ∘ stripMap u.map - ends out) closedStrip w‖ ≤
          C * Real.exp (-rate * |w.1|))
    (hCenters : ∀ (a : Λ) (u : Strips a), u.Nonstationary →
      Nonempty (RoundGraphRelativeJointCenter G φ A a u δ)) :
    ∀ᶠ a in residual Λ, ∀ (u : Strips a), u.Nonstationary →
      Nonempty (RoundGraphRelativeStripRegular G φ A a u δ) := by
  let Carrier := RoundGraphRelativeChordStratum G φ A input₀ output₀
  let _ : SecondCountableTopology Λ := secondCountableTopology_hilbertParameters
  let param (z : Carrier) := z.1
  let maps (z : Carrier) := HeightGraphStripMap.ofStrip G X Y z.2.val
  obtain ⟨ref, hRef, hMem, hCarrier⟩ := exists_roundGraphPhysicalWeightedCarrier G param maps
    hRate ends hEnds (fun z ↦ hDecay z.1 z.2.val)
  let weighted (z : Carrier) := (hMem z).toLp (ambientStripJet i ref δ (maps z).map)
  let _ : TopologicalSpace Carrier := TopologicalSpace.induced (fun z ↦ (param z, weighted z)) inferInstance
  have hTopo : SecondCountableTopology Carrier := hCarrier.1
  let _ : SecondCountableTopology Carrier := hTopo
  have hParam : Continuous param := hCarrier.2.1
  have hWeight : Continuous weighted := hCarrier.2.2
  let Good (z : Carrier) := Nonempty (RoundGraphRelativeStripRegular G φ A z.1 z.2.val δ)
  have hLocal : ∀ z₀ : Carrier, ∃ N ∈ 𝓝 z₀, ∃ bad : Set Λ, IsNowhereDense bad ∧
      ∀ z ∈ N, ¬ Good z → param z ∈ bad := by
    intro z₀
    obtain ⟨C⟩ := hCenters z₀.1 z₀.2.val z₀.2.property
    obtain ⟨read, hRead₀, hRead, hNear⟩ := exists_roundGraphSpatial_weightedReadout G φ maps z₀
      C.transport hδ.le C.tube C.tube_literal C.background C.background_jet ref hRef hMem hWeight.continuousAt
    have hR : ∀ᶠ z in 𝓝 z₀, read z ∈ C.region :=
      hRead (C.region_open.mem_nhds (by rw [hRead₀]; exact C.zero_mem))
    have hZero : ∀ᶠ z in 𝓝 z₀, C.equation (read z, param z) = 0 := by
      filter_upwards [hR, hNear] with z hz hNearZ
      apply Lp.ext
      filter_upwards [C.equation_literal _ ⟨hz, hNearZ.1⟩ (param z), Lp.coeFn_zero Fibre 4 μ,
        ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with w hw h₀ hwS
      rw [hw, h₀]
      have he : stripResidual (A.data (param z)) (C.tube.map (read z)) w = 0 := by
        have hMap : C.tube.map (read z) = z.2.val.map := hNearZ.2
        rw [hMap]
        exact z.2.val.equation w hwS
      rw [he, map_zero, smul_zero, Pi.zero_apply]
    have hSmooth := C.equation_smooth.contDiffAt
      ((C.region_open.prod isOpen_univ).mem_nhds
        (show (read z₀, param z₀) ∈ C.region ×ˢ univ from ⟨hR.self_of_nhds, mem_univ _⟩))
    let W := StripW1p δ (roundGraphSpatialPlanes G φ (maps z₀) C.transport) 4
    let _ : CompleteSpace W := Submodule.topologicalClosure.completeSpace _
    apply exists_nativeRelative_badParameterNeighborhood param read C.equation 0 Good z₀
      hParam.continuousAt hRead hZero.self_of_nhds hSmooth
      (by rw [hRead₀]; exact C.left_fredholm) (by rw [hRead₀]; exact C.derivative_onto) hZero
    filter_upwards [hR, hNear, hZero] with z hRegion hNearZ hZeroZ
    intro hSurj
    have hInput : ((chord z₀.1) input₀).val = ((chord z.1) input₀).val :=
      (roundGraphRelativeHilbertPair_chordEquiv_val G φ A z₀.1 input₀).trans
        (roundGraphRelativeHilbertPair_chordEquiv_val G φ A z.1 input₀).symm
    have hOutput : ((chord z₀.1) output₀).val = ((chord z.1) output₀).val :=
      (roundGraphRelativeHilbertPair_chordEquiv_val G φ A z₀.1 output₀).trans
        (roundGraphRelativeHilbertPair_chordEquiv_val G φ A z.1 output₀).symm
    refine ⟨⟨z₀.1, (chord z₀.1) input₀, (chord z₀.1) output₀, hInput, hOutput, z₀.2.val, C,
      read z, hNearZ.1, hRegion, hNearZ.2, hZeroZ, ?_⟩⟩
    rw [← C.fderiv_fixedSpatial G φ A z₀.1 z.1 hRegion]
    exact hSurj
  filter_upwards [(residual_nativeRelative_good_of_local param Good hLocal).1] with a ha u hu
  exact ha ⟨a, ⟨u, hu⟩⟩ rfl

end JainFirst.Floer.V4
