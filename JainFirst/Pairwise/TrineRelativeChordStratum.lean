module

public import JainFirst.Pairwise.TrineRelativeJointCenter
public import JainFirst.Pairwise.TrineHeightWeightedCarrier
public import JainFirst.Pairwise.TrineSpatialOffCenterRegularity
public import JainFirst.Native.StripAnalysis.RelativeSardSmalePullback
public import JainFirst.Analysis.SeparableHilbertParameters
import all JainFirst.Floer.Strip
import all JainFirst.Native.SmoothAmbientHilbertParameters

/-! Countable Sard--Smale on the actual first-height parameter-and-strip carrier. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 160000

local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "J₀" => triangleProductStructure
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Genuine joint charts yield residual regularity on every actual
nonstationary strip in one fixed physical chord stratum. The stronger
conclusion retains the original off-center tube and actual current
spatial derivative for the subsequent change of center. -/
theorem exists_trineHeight_uniform_residual_regularChordStratum
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (data : Λ → StripData trineProductForm)
      (hH : ∀ a t x, (data a).hamiltonian (t, x) = firstSphereHeightHamiltonian ε x),
      (∀ a (b : Bool × Bool), ∃ U : Set TrineProduct, IsOpen U ∧
        globalArcEndPoint b.1 b.2 ∈ U ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U,
          ∀ w : TangentSpace Iₛ x,
            (data a).complexStructure.tangentEndomorphism (t, x) w = J₀ x w) →
      ∀ (input output : Bool × Bool) (δ : ℝ), 0 < δ → δ < γ →
      (∀ (a : Λ) (u : Strip (data a)
          (prescribedHeightChord (data a) ε (hH a) input.1 input.2)
          (prescribedHeightChord (data a) ε (hH a) output.1 output.2)),
        u.Nonstationary → Nonempty (TrineRelativeJointCenter data a u δ)) →
      ∀ᶠ a in residual Λ, ∀ (u : Strip (data a)
        (prescribedHeightChord (data a) ε (hH a) input.1 input.2)
        (prescribedHeightChord (data a) ε (hH a) output.1 output.2)),
        u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ) := by
  let _ : SecondCountableTopology Λ := secondCountableTopology_hilbertParameters
  obtain ⟨γ, hγ, hCarriers⟩ :=
    @exists_trineHeight_uniform_weightedCarrier HilbertParameters _ _ ε hε hπ
  refine ⟨γ, hγ, fun data hH hRound input output δ hδ hδγ hCenters ↦ ?_⟩
  let Z := TrineHeightParameterStrip data ε hH input output
  obtain ⟨reference, hRef, hMem, hCarrier⟩ :=
    hCarriers data hH hRound input output δ hδ hδγ
  let weighted (z : Z) := (hMem z).toLp (ambientStripJet trineSpatialInclusion reference δ z.2.map)
  let _ : TopologicalSpace Z := TopologicalSpace.induced (fun z : Z ↦ (z.1, weighted z)) inferInstance
  let _ : SecondCountableTopology Z := hCarrier.1
  let Carrier := {z : Z // z.2.Nonstationary}
  let _ : SecondCountableTopology Carrier :=
    secondCountableTopology_induced Carrier Z (fun z : Carrier ↦ z.val)
  let param (z : Carrier) := z.val.1
  have hParam : Continuous param := hCarrier.2.1.comp continuous_subtype_val
  let Good (z : Carrier) := Nonempty (TrineSpatialOffCenterRegularity z.val.2 δ)
  have hLocal : ∀ z₀ : Carrier, ∃ N ∈ 𝓝 z₀, ∃ bad : Set Λ, IsNowhereDense bad ∧
      ∀ z ∈ N, ¬ Good z → param z ∈ bad := by
    intro z₀
    obtain ⟨C⟩ := hCenters z₀.val.1 z₀.val.2 z₀.property
    obtain ⟨readFull, hReadFull₀, hReadFull, hNearFull⟩ := hCarrier.2.2 z₀.val
      C.transport C.background C.background_jet C.tube C.tube_literal
    let read (z : Carrier) := readFull z.val
    have hRead₀ : read z₀ = 0 := hReadFull₀
    have hRead : ContinuousAt read z₀ := hReadFull.comp continuous_subtype_val.continuousAt
    have hNear : ∀ᶠ z in 𝓝 z₀, read z ∈ C.tube.core ∧ C.tube.map (read z) = z.val.2.map :=
      continuous_subtype_val.continuousAt.eventually hNearFull
    have hRegion : ∀ᶠ z in 𝓝 z₀, read z ∈ C.region :=
      hRead (C.region_open.mem_nhds (by rw [hRead₀]; exact C.zero_mem))
    have hZero : ∀ᶠ z in 𝓝 z₀, C.equation (read z, param z) = 0 := by
      filter_upwards [hRegion, hNear] with z hz hNearZ
      apply Lp.ext
      filter_upwards [C.equation_literal _ ⟨hz, hNearZ.1⟩ (param z),
        Lp.coeFn_zero Fibre 4 μ,
        ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with w hw h₀ hwS
      rw [hw, h₀]
      have he : stripResidual (data (param z)) (C.tube.map (read z)) w = 0 := by
        rw [hNearZ.2]
        exact z.val.2.equation w hwS
      rw [he, map_zero, smul_zero, Pi.zero_apply]
    have hSmooth := C.equation_smooth.contDiffAt
      ((C.region_open.prod isOpen_univ).mem_nhds
        (show (read z₀, param z₀) ∈ C.region ×ˢ univ from
          ⟨hRegion.self_of_nhds, mem_univ _⟩))
    let W := StripW1p δ
      (trineSpatialPlanes z₀.val.2.map C.transport (trineSpatialStripEdges z₀.val.2)) 4
    let _ : CompleteSpace W := Submodule.topologicalClosure.completeSpace _
    apply exists_nativeRelative_badParameterNeighborhood param read C.equation 0 Good z₀
      hParam.continuousAt hRead hZero.self_of_nhds hSmooth
      (by rw [hRead₀]; exact C.left_fredholm)
      (by rw [hRead₀]; exact C.derivative_onto) hZero
    filter_upwards [hRegion, hNear] with z hz hNearZ
    intro hSurj
    refine ⟨{
      referenceData := data z₀.val.1
      referenceInput := prescribedHeightChord (data z₀.val.1) ε (hH z₀.val.1) input.1 input.2
      referenceOutput := prescribedHeightChord (data z₀.val.1) ε (hH z₀.val.1) output.1 output.2
      reference := z₀.val.2
      transport := C.transport
      tube := C.tube
      tube_literal := C.tube_literal
      background := C.background
      background_jet := C.background_jet
      features := C.features
      features_open := C.features_open
      background_mem := C.background_mem
      domain := C.domain
      coordinate := read z
      coordinate_core := hNearZ.1
      actual_map := hNearZ.2
      derivative_onto := ?_ }⟩
    rw [← C.fderiv_fixedSpatial (param z) hz]
    exact hSurj
  filter_upwards [(residual_nativeRelative_good_of_local param Good hLocal).1] with a ha u hu
  exact ha ⟨⟨a, u⟩, hu⟩ rfl

end JainFirst.Pairwise.TrineAmbient
