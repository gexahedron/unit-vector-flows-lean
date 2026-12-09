module

public import JainFirst.Pairwise.NativeRestoredTrineEnergy
public import JainFirst.Pairwise.TrineHeightGluingConvergence
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialSpliceInteriorRealization
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip

/-!
# Native strips of the retained physical gluing corrections

Every completed correction of the original restored-offset equation is
recovered as a genuine smooth finite-energy strip. Its continuous map is
literally the already retained compactified physical map, including both
complete chord paths and both compact boundary edges. The datum, weight,
nonlinear family, offset, radius, correction and neck parameter are unchanged.

The constructor needs only positivity of the original weight. It does not
assume a recovery strip, energy of the correction, a smaller radius, a later
neck or a new choice of correction.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) TrineProduct Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  {I : TrineHeightGluingInverseFamily L R ψ B}
  {rate K ρ ℓ : ℝ}

/-- The retained literal physical map satisfies the original equation at
every interior point, with its generally nonzero centre offset retained. -/
theorem TrineHeightGluingCorrectionData.physicalMap_equation
    (C : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ) (hδ : 0 < δ) :
    ∀ z ∈ Floer.openStrip, stripResidual D C.physicalMap z = 0 := by
  exact (C.tube_data.tube.spatialOffsetSection_zero_actual_equation
    _ _ _ _ _ C.tube_data.principal_smooth C.tube_data.residual_smooth
    D hδ.le C.offset C.offset_eq C.tube_data.background_mem C.tube_data.background_smooth
    C.tube_data.coefficients_exact C.correction_region C.equation_zero).2.2

/-- The native smooth finite-energy strip of this exact correction. Its
map is defined to be the original compactified corrected map. -/
@[expose] def TrineHeightGluingCorrectionData.nativeStrip
    (C : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ) (hδ : 0 < δ) :
    Strip D input output where
  map := C.physicalMap
  atOutput := C.physicalMap_at_output
  atInput := C.physicalMap_at_input
  atLower := C.physicalMap_boundary hδ.le false
  atUpper := C.physicalMap_boundary hδ.le true
  smooth := NativeRestoredGluing.correction_smooth L R ψ B I hδ C
  equation := C.physicalMap_equation hδ
  finiteEnergy := NativeRestoredEnergy.correction_finiteEnergy L R ψ B I hδ C

/-- The recovered native strip has exactly the retained physical map on
the entire compactified square. -/
@[simp] theorem TrineHeightGluingCorrectionData.nativeStrip_map
    (C : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ) (hδ : 0 < δ) :
    (C.nativeStrip hδ).map = C.physicalMap := rfl

/-- Actual native recovery, without a supplied-native-strip premise. -/
theorem TrineHeightGluingCorrectionData.exists_nativeStrip
    (C : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ) (hδ : 0 < δ) :
    ∃ g : Strip D input output, g.map = C.physicalMap :=
  ⟨C.nativeStrip hδ, rfl⟩

end JainFirst.Pairwise.TrineAmbient
