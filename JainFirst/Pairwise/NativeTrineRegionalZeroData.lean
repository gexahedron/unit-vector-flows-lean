module

public import JainFirst.Pairwise.TrineHeightGluingConvergence
public import JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole
import all JainFirst.NativeInterface.V2.Strips

/-!
# Regional zeros of the original local-trine restored equation

The physical tube, whole coefficients, nonzero centre offset and original
weighted state remain literal. A regional zero requires no right inverse,
inverse bound, decay estimate, weak-equation premise or native recovery.
Consequently the same interface applies to zeros constructed on a different
two-phase inverse slice without comparing that inverse with the old one.
The original inverse family remains the parameter naming the retained
geometric tubes and coefficients; its bound is never imposed on this zero.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) P Fibre ∞
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "Target" => StripLp (E := Fibre) 4
local notation "time" b => (ite (b = true) (1 : ℝ) 0)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Packet" => TrineGluingNonlinearTubeData L.component R.component ψ B
  I.left_alignment I.right_alignment I.middle_data I.whole_data
  I.radius I.neighbourhood I.chart_radius
local notation "Source" => (fun ℓ : ℝ ↦ StripW1p δ
  (chordSplicedPlanes D isSymplectic_trineProductForm.isNondegenerate ψ
    L.component.tube R.component.tube I.left_alignment I.right_alignment B ℓ) 4)
local notation "G" => trineSpatialGluingWholePrincipal
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "F" => trineSpatialGluingWholeResidual
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "background" => trineSpatialGluingWholeBackground
  L.representative R.representative L.transport R.transport
  L.component.background R.component.background

/-- A zero in the full original tube region, with only the exact restored
equation and its offset retained. Inverse and quantitative Newton data are
intentionally absent from the mathematical hypotheses. -/
structure TrineRegionalZeroData (ℓ : ℝ) where
  tube_data : Packet ℓ
  offset : Target
  offset_eq : (offset : Point → Fibre) =ᵐ[μ]
    (fun z ↦ Real.exp (δ * |z.1|) • F (background ℓ z, 0))
  correction : Source ℓ
  correction_region : correction ∈ tube_data.tube.region
  equation_zero : tube_data.tube.spatialOffsetSection (background ℓ)
    I.whole_data.domain I.whole_data.domain_isOpen G F
    tube_data.principal_smooth tube_data.residual_smooth offset correction = 0

variable {L R ψ B I}

/-- Forget inverse-dependent Newton metadata of a previously constructed
correction, preserving its exact tube, offset and state. -/
def TrineHeightGluingCorrectionData.toRegionalZero
    {rate K ρ ℓ : ℝ} (C : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ) :
    TrineRegionalZeroData L R ψ B I ℓ where
  tube_data := C.tube_data
  offset := C.offset
  offset_eq := C.offset_eq
  correction := C.correction
  correction_region := C.correction_region
  equation_zero := C.equation_zero

/-- The literal compactified physical map of the given completed state. -/
def TrineRegionalZeroData.physicalMap {ℓ : ℝ}
    (C : TrineRegionalZeroData L R ψ B I ℓ) : C(Square, P) :=
  C.tube_data.tube.map C.correction

/-- The map of the regional-zero adapter is the original correction map. -/
@[simp] theorem TrineHeightGluingCorrectionData.toRegionalZero_physicalMap
    {rate K ρ ℓ : ℝ} (C : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ) :
    C.toRegionalZero.physicalMap = C.physicalMap := rfl

/-- The original weighted completed zero supplies its physical weak
equation, rather than receiving that equation as a field. -/
theorem TrineRegionalZeroData.weak_equation {ℓ : ℝ}
    (C : TrineRegionalZeroData L R ψ B I ℓ) (hδ : 0 ≤ δ) :
    IsWeakCauchyRiemannOn 4 JainFirst.Native.StripAnalysis.complexClosedStrip
      (fun z w ↦ G (background ℓ (z.re, z.im), w))
      (fun z w ↦ -F (background ℓ (z.re, z.im), w))
      (fun z ↦ C.tube_data.tube.fullBoundedValue C.correction (z.re, z.im)) := by
  exact C.tube_data.tube.spatialOffsetSection_zero_isWeakCauchyRiemannOn
    _ _ _ _ _ C.tube_data.principal_smooth C.tube_data.residual_smooth
    C.offset C.offset_eq hδ C.tube_data.background_mem
    C.correction C.correction_region C.equation_zero

/-- Every regional zero retains the complete original output chord. -/
theorem TrineRegionalZeroData.physicalMap_at_output {ℓ : ℝ}
    (C : TrineRegionalZeroData L R ψ B I ℓ) (t : ChordInterval) :
    C.physicalMap (chordStart, t) = output.val t := by
  rw [physicalMap, C.tube_data.tube.map_at_start, C.tube_data.compact_literal,
    chordFlowSplicedCompactTube,
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_bot.symm, EReal.rec_bot,
    map_zero, ← L.component.tube.map_zero, L.component.map_zero]
  exact L.representative.atOutput t

/-- Every regional zero retains the complete original input chord. -/
theorem TrineRegionalZeroData.physicalMap_at_input {ℓ : ℝ}
    (C : TrineRegionalZeroData L R ψ B I ℓ) (t : ChordInterval) :
    C.physicalMap (chordFinish, t) = input.val t := by
  rw [physicalMap, C.tube_data.tube.map_at_finish, C.tube_data.compact_literal,
    chordFlowSplicedCompactTube,
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_top.symm, EReal.rec_top,
    map_zero, ← R.component.tube.map_zero, R.component.map_zero]
  exact R.representative.atInput t

/-- Both complete finite strip edges keep their original curved traces. -/
theorem TrineRegionalZeroData.physicalMap_trace {ℓ : ℝ}
    (C : TrineRegionalZeroData L R ψ B I ℓ) (hδ : 0 ≤ δ)
    (side : Bool) (s : ℝ) :
    stripMap C.physicalMap (s, time side) ∈ stripLabels globalTrine globalEquators side := by
  exact C.tube_data.tube.stripMap_mem_originalTrace_of_region hδ C.correction_region
    (stripLabels globalTrine globalEquators)
    (fun c r x hx hPlane ↦ C.tube_data.traces c r x
      (by simpa only [C.tube_data.radius_eq] using hx) hPlane) side s

/-- The actual brane conditions hold on the entire compact square,
including the corners of the original full chord paths. -/
theorem TrineRegionalZeroData.physicalMap_boundary {ℓ : ℝ}
    (C : TrineRegionalZeroData L R ψ B I ℓ) (hδ : 0 ≤ δ)
    (side : Bool) (c : ChordInterval) :
    C.physicalMap (c, if side then chordFinish else chordStart) ∈
      stripLabels globalTrine globalEquators side := by
  let t : ChordInterval := if side then chordFinish else chordStart
  have hE := stripEndHomeomorph.apply_symm_apply c
  generalize he : stripEndHomeomorph.symm c = q at hE
  cases q using EReal.rec with
  | bot =>
    rw [stripEndHomeomorph_bot] at hE
    rw [← hE, C.physicalMap_at_output]
    cases side
    · exact output.property.1
    · exact output.property.2.1
  | top =>
    rw [stripEndHomeomorph_top] at hE
    rw [← hE, C.physicalMap_at_input]
    cases side
    · exact input.property.1
    · exact input.property.2.1
  | coe s =>
    rw [stripEndHomeomorph_coe] at hE
    rw [← hE]
    have ht : chordParameter (time side) = t := by cases side <;> apply projIcc_of_mem
    simpa only [stripMap, ht, t] using C.physicalMap_trace hδ side s

end JainFirst.Pairwise.TrineAmbient
