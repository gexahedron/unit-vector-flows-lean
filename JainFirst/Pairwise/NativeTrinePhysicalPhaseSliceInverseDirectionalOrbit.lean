module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlices
public import JainFirst.Pairwise.TrineHeightGluingInverseCoefficients
public import JainFirst.Native.StripAnalysis.StripDirectionalGauge
public import JainFirst.Native.StripAnalysis.StripFibreSpliceOperator

/-! Literal directional kernel directions produced from the two
original phase-normalized component orbits. The direction at each
end is transported from the original fixed weight, never selected
from an unrelated directional kernel. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => TrineArcFibre
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {i o : HamiltonianChord D globalTrine globalEquators}
  {q : IsolatedStrip i o} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q δ)

local notation "P" => trineSpatialPlanes L.representative.map L.transport
  (trineSpatialStripEdges L.representative)
local notation "G" => trineSpatialResidualPrincipal L.representative.map D
local notation "F" => trineSpatialResidualZeroth L.representative.map D

/-- The selected original centre coefficient is the linearization of
that very component, as an equality on its actual weighted source. -/
theorem original_componentJetOperator_eq_linearization :
    stripJetOperator δ P 4 L.coefficient =
      L.component.tube.spatialLinearization L.component.background L.component.features L.component.features_open G F
        L.component.principal_smooth L.component.zeroth_smooth := by
  rw [L.component.tube.spatialLinearization_eq_centreJetOperator]
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [stripJetOperator_ae δ P 4 L.coefficient x,
    stripJetOperator_ae δ P 4
      (L.component.tube.spatialCentreJetCoefficient L.component.background L.component.features L.component.features_open G F
        L.component.principal_smooth L.component.zeroth_smooth) x,
    L.component.tube.spatialCentreJetCoefficient_ae L.component.background L.component.features L.component.features_open G F
      L.component.principal_smooth L.component.zeroth_smooth L.component.background_mem,
    L.coefficient_literal,
    ae_restrict_mem ((isOpen_Ioo.preimage continuous_snd).measurableSet :
      MeasurableSet Floer.openStrip)] with z hz hz' hCentre hLiteral hInterior
  rw [hz, hz', hCentre, hLiteral, L.component.background_jet z (Ioo_subset_Icc_self hInterior)]
  rfl

theorem original_componentJetOperator_orbit :
    stripJetOperator δ P 4 L.coefficient L.component.orbit = 0 := by
  rw [original_componentJetOperator_eq_linearization L]
  have h : L.component.orbit ∈
      (L.component.tube.spatialLinearization L.component.background L.component.features L.component.features_open G F
        L.component.principal_smooth L.component.zeroth_smooth).ker := by
    rw [L.component.kernel]
    exact Submodule.subset_span (by simp)
  exact h

/-- Directional kernel vector at the original allowed endpoint sign.
The trace plane and both first-jet slots are transported by the
existing exact multiplication by exp(a*s). -/
def directionalOrbit (a : ℝ) (ha : |a| ≤ δ) : StripW1p 0 P 4 :=
  stripDirectionalSource δ 0 a (by simpa only [sub_zero] using ha) P 4 L.component.orbit

theorem directionalOrbit_kernel (a : ℝ) (ha : |a| ≤ δ) :
    stripJetOperator 0 P 4 (stripDirectionalSymbol L.coefficient a)
      (directionalOrbit L a ha) = 0 := by
  have ha' : |a| ≤ δ - 0 := by simpa only [sub_zero] using ha
  have hA : ∀ᵐ z ∂ν, ∀ v : Fibre, L.coefficient z (0, v, 0) = v := by
    filter_upwards [L.coefficient_literal] with z hz v
    simpa only [map_zero, add_zero] using hz (0, v, 0)
  have he := DFunLike.congr_fun
    (stripJetOperator_directional δ 0 a ha' P 4 L.coefficient hA) L.component.orbit
  change stripJetOperator 0 P 4 (stripDirectionalSymbol L.coefficient a)
      (directionalOrbit L a ha) =
    stripDirectionalTarget (E := Fibre) δ 0 a ha' 4 (stripJetOperator δ P 4 L.coefficient L.component.orbit) at he
  rw [original_componentJetOperator_orbit L, map_zero] at he
  exact he

theorem directionalOrbit_ne_zero (a : ℝ) (ha : |a| ≤ δ) :
    directionalOrbit L a ha ≠ 0 := by
  have ha' : |a| ≤ δ - 0 := by simpa only [sub_zero] using ha
  intro h
  apply L.component.orbit_ne_zero
  apply stripDirectionalSource_injective δ 0 a ha' P 4
  exact h.trans (map_zero _).symm

theorem norm_directionalOrbit_le (a : ℝ) (ha : |a| ≤ δ) :
    ‖directionalOrbit L a ha‖ ≤ (1 + |a|) * ‖L.component.orbit‖ := by
  have ha' : |a| ≤ δ - 0 := by simpa only [sub_zero] using ha
  let U := stripDirectionalSource δ 0 a ha' P 4
  exact (U.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_stripDirectionalSource_le δ 0 a ha' P 4) (norm_nonneg _))

/-- The exact zero-weight value slot of this direction, for computing
the selected physical phase responses on the plateaus. -/
theorem directionalOrbit_value_ae (a : ℝ) (ha : |a| ≤ δ) :
    (fun z ↦ ((directionalOrbit L a ha).val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (a * z.1) •
        trineSpatialNativeTranslationField L.representative L.transport z := by
  have ha' : |a| ≤ δ - 0 := by simpa only [sub_zero] using ha
  filter_upwards [stripDirectionalSource_ae δ 0 a ha' P 4 L.component.orbit, L.component.orbit_physical,
    ae_restrict_mem ((isOpen_Ioo.preimage continuous_snd).measurableSet :
      MeasurableSet Floer.openStrip)] with z hz hOrbit hOpen
  have hh := congrArg (fun j : Fibre × Fibre × Fibre ↦ j.1) hz
  have hj := congrArg (fun j : Fibre × Fibre × Fibre ↦ j.1) hOrbit
  change ((directionalOrbit L a ha).val z).1 =
    stripDirectionalRatio δ 0 a z • (L.component.orbit.val z).1 at hh
  change (L.component.orbit.val z).1 = Real.exp (δ * |z.1|) •
    ((L.component.tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
      (mfderiv 𝓘(ℝ, Point) _ (stripMap L.representative.map) z (1, 0))) at hj
  rw [hh, hj, trineSpatialNativeTranslationField_eq_mfderiv
    L.representative L.transport L.component.tube L.component.tube_literal hOpen, smul_smul]
  congr 1
  rw [stripDirectionalRatio, ← Real.exp_add]
  congr 1
  ring

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
