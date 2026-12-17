module

public import JainFirst.Pairwise.CobordismFixedBoundaryCentreSymbol
import all JainFirst.Floer.StripCore

/-!
# Reweight the same actual fixed-boundary nonlinear section

Only the completed value class changes. The physical tube, finite
background, ambient retraction, true principal and zeroth-order
nonlinear residual are all kept exactly the same. In particular the
computed raw jet symbol is literally the same at every chosen weight.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Pairwise

open Floer
open NativeInterface.V2
open Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)
local notation "Jet" => (E × E × E)
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}

namespace CobordismFixedBoundarySpatialSectionData

variable (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

/-- Change only the weighted function space of the same native section.
The literal centre symbol and all coefficient inputs are independent of
this replacement of the completed value reader. -/
theorem exists_reweight (η : ℝ) (hη : 0 ≤ η) :
    ∃ C' : CobordismFixedBoundarySpatialSectionData A T η planes,
      C'.centreSymbol = C.centreSymbol ∧ C'.background = C.background ∧
      C'.principal = C.principal ∧ C'.zerothResidual = C.zerothResidual := by
  obtain ⟨value, hvalue, -⟩ := exists_growingStrip_vanishingRepresentative η hη planes
  let S' : SpatialStripTube I (M := M) η planes := {
    value := value
    value_smooth := hvalue
    radius := C.S.radius
    radius_pos := C.S.radius_pos
    tube := C.S.tube
    compactTube := C.S.compactTube
    compactTube_continuous := C.S.compactTube_continuous
    compactTube_pullback := C.S.compactTube_pullback
    tube_smooth := C.S.tube_smooth
    tube_injective := C.S.tube_injective
    tube_frame := C.S.tube_frame
    tube_frame_symm := C.S.tube_frame_symm }
  let C' : CobordismFixedBoundarySpatialSectionData A T η planes := {
    S := S'
    compactTube_eq := C.compactTube_eq
    centre := ContinuousMap.ext fun q ↦ (S'.map_zero q).trans
      ((C.S.map_zero q).symm.trans (DFunLike.congr_fun C.centre q))
    centreFrame := C.centreFrame
    O := C.O
    O_open := C.O_open
    ambientInclusion := C.ambientInclusion
    normalize := C.normalize
    normalize_smooth := C.normalize_smooth
    normalize_left := C.normalize_left
    background := C.background
    background_exact := C.background_exact
    U := C.U
    U_open := C.U_open
    background_mem := C.background_mem
    coefficientDomain := C.coefficientDomain
    principal := C.principal
    zerothResidual := C.zerothResidual
    principal_eq := C.principal_eq
    zerothResidual_eq := C.zerothResidual_eq
    principal_smooth := C.principal_smooth
    zerothResidual_smooth := C.zerothResidual_smooth
    baseResidual_zero := C.baseResidual_zero }
  refine ⟨C', ?_, rfl, rfl, rfl⟩
  apply Lp.ext
  filter_upwards [C'.centreSymbol_ae, C.centreSymbol_ae] with z h' h
  apply ContinuousLinearMap.ext
  intro q
  exact (h' q).trans (h q).symm

end CobordismFixedBoundarySpatialSectionData

end JainFirst.Pairwise
