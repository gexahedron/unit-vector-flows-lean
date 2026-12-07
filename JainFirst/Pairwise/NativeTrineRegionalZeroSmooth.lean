module

public import JainFirst.Pairwise.NativeTrineRegionalZeroData
public import JainFirst.Pairwise.NativeRestoredTrineBackground
public import JainFirst.Pairwise.NativeRestoredTrinePhysical
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceInteriorRealization
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole
import all JainFirst.NativeInterface.V2.Strips

/-!
# Physical equation and boundary smoothness of every regional trine zero

The original completed zero produces its weak equation. The actual curved
traces, whole physical coefficients and boundary bootstrap then make its
literal map smooth on the closed strip. No native strip, inverse, inverse
bound, smaller region or later neck is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2
open JainFirst.Analysis JainFirst.NativePairedCompletedZero NativeRestoredGluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

private theorem regional_support {ℓ : ℝ}
    (C : TrineRegionalZeroData L R ψ B I ℓ) (hδ : 0 < δ) (side : Bool) (s : ℝ) :
    stripMap C.physicalMap (s, if side then 1 else 0) ∈
      range (boundaryEmbedding side) := by
  let w : Point := (s, if side then 1 else 0)
  have hw : w ∈ Floer.closedStrip := by cases side <;> simp [w, Floer.closedStrip]
  have hp := C.tube_data.tube.value_mem_movingPlane_of_region hδ.le C.correction_region side s hw
  have hx := C.tube_data.tube.value_ball C.correction_region ⟨w, hw⟩
  rw [boundaryEmbedding_range]
  change stripMap (C.tube_data.tube.map C.correction) w ∈ _
  rw [C.tube_data.tube.stripMap_eq_tube C.correction_region hw]
  exact C.tube_data.traces side s _ (by simpa only [← C.tube_data.radius_eq] using hx) hp

private theorem regional_coefficient_product_smooth (ℓ : ℝ) {r : ℝ} :
    ContDiffOn ℝ ∞
      (fun q : Point × Fibre ↦
        (trineSpatialGluingWholeBackground L.representative R.representative
          L.transport R.transport L.component.background R.component.background ℓ q.1, q.2))
      (Floer.closedStrip ×ˢ ball (0 : Fibre) r) := by
  have hbg := retainedBackground_smooth L.representative R.representative L.transport R.transport
    L.component R.component ℓ
  have hfst : ContDiffOn ℝ ∞ (Prod.fst : Point × Fibre → Point)
      (Floer.closedStrip ×ˢ ball (0 : Fibre) r) := contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ ∞ (Prod.snd : Point × Fibre → Fibre)
      (Floer.closedStrip ×ˢ ball (0 : Fibre) r) := contDiff_snd.contDiffOn
  exact (hbg.comp hfst (fun _ hq ↦ hq.1)).prodMk hsnd

/-- Every regional zero satisfies the original equation at every interior
point, with the original generally nonzero centre offset retained. -/
theorem TrineRegionalZeroData.physicalMap_equation {ℓ : ℝ}
    (C : TrineRegionalZeroData L R ψ B I ℓ) (hδ : 0 < δ) :
    ∀ z ∈ Floer.openStrip, stripResidual D C.physicalMap z = 0 := by
  exact (C.tube_data.tube.spatialOffsetSection_zero_actual_equation
    _ _ _ _ _ C.tube_data.principal_smooth C.tube_data.residual_smooth
    D hδ.le C.offset C.offset_eq C.tube_data.background_mem C.tube_data.background_smooth
    C.tube_data.coefficients_exact C.correction_region C.equation_zero).2.2

/-- The literal original physical map is smooth on both strip edges and
the whole interior, for every zero in the full original tube region. -/
theorem TrineRegionalZeroData.smooth {ℓ : ℝ}
    (C : TrineRegionalZeroData L R ψ B I ℓ) (hδ : 0 < δ) :
    ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap C.physicalMap) Floer.closedStrip := by
  let background := trineSpatialGluingWholeBackground L.representative R.representative
    L.transport R.transport L.component.background R.component.background ℓ
  let principal := trineSpatialGluingWholePrincipal
    L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
  let lower := trineSpatialGluingWholeResidual
    L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
  have hfeatures : ContDiffOn ℝ ∞ (fun q : Point × Fibre ↦ (background q.1, q.2))
      (Floer.closedStrip ×ˢ ball (0 : Fibre) C.tube_data.tube.radius) :=
    regional_coefficient_product_smooth ℓ
  have hmaps : MapsTo (fun q : Point × Fibre ↦ (background q.1, q.2))
      (Floer.closedStrip ×ˢ ball (0 : Fibre) C.tube_data.tube.radius)
      (I.whole_data.domain ×ˢ ball (0 : Fibre) C.tube_data.tube.radius) :=
    fun q hq ↦ ⟨C.tube_data.background_mem (subset_closure (mem_range_self q.1)), hq.2⟩
  exact physical_weak_bootstrap C.tube_data.tube
    (fun w x ↦ principal (background w, x)) (fun w x ↦ lower (background w, x))
    (C.tube_data.principal_smooth.comp hfeatures hmaps)
    (C.tube_data.residual_smooth.comp hfeatures hmaps) C.tube_data.coefficients_exact
    C.correction C.correction_region (C.weak_equation hδ.le) (regional_support C hδ)

end JainFirst.Pairwise.TrineAmbient
