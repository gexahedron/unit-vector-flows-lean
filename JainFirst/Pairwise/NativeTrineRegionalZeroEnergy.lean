module

public import JainFirst.Pairwise.NativeTrineRegionalZeroSmooth
public import JainFirst.Pairwise.NativeRestoredTrineExteriorEnergy
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceInteriorRealization
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialChordFibreSplice
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.Strip
import all Mathlib.Basic.Real.Basic

/-!
# Actual finite energy of every regional restored-offset zero

The original positive weighted jet controls the displacement and its true
longitudinal derivative in L². On both actual exteriors the literal tube is
the corresponding shifted component tube. Its reference-subtracted formula
has L² longitudinal derivative. Closed-strip physical smoothness controls the
compact neck. The original equation then gives integrability of the original
physical density, for every regional zero. There is no inverse-bound, weak-equation or energy
assumption on that zero.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 NativeRestoredEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) TrineProduct Fibre ∞
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ds" => ((1, 0) : Point)
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate isSymplectic_trineProductForm

local instance regionalZeroEnergyExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem regional_aligned_value_and_velocity
    (ξ : Point →ᵇ Fibre) (e : Fibre ≃L[ℝ] Fibre)
    (hξ : ContDiffOn ℝ ∞ (ξ : Point → Fibre) Floer.openStrip)
    (hv : MemLp (ξ : Point → Fibre) 2 ν)
    (hs : MemLp (fun z ↦ fderiv ℝ (ξ : Point → Fibre) z ds) 2 ν) :
    ContDiffOn ℝ ∞ (fun z ↦ e (ξ z)) Floer.openStrip ∧
      MemLp (fun z ↦ e (ξ z)) 2 ν ∧
      MemLp (fun z ↦ fderiv ℝ (fun w ↦ e (ξ w)) z ds) 2 ν := by
  refine ⟨e.toContinuousLinearMap.contDiff.comp_contDiffOn hξ,
    e.toContinuousLinearMap.comp_memLp' hv, ?_⟩
  apply MemLp.ae_eq ?_ (e.toContinuousLinearMap.comp_memLp' hs)
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
  have hd := (hξ.differentiableOn (by simp)).differentiableAt
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
  exact (DFunLike.congr_fun
    (e.toContinuousLinearMap.hasFDerivAt.comp z hd.hasFDerivAt).fderiv ds).symm

private theorem regional_aligned_value_bound
    (ξ : Point →ᵇ Fibre) (e : Fibre ≃L[ℝ] Fibre) (z : Point) :
    ‖e (ξ z)‖ ≤ ‖e.toContinuousLinearMap‖ * ‖ξ‖ :=
  (e.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (ξ.norm_coe_le_norm z) (norm_nonneg _))

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  {I : TrineHeightGluingInverseFamily L R ψ B}

/-- Every zero in the full original tube region has finite original physical
energy. The same positive weight, generally nonzero offset, tube radius,
state and neck are retained; no inverse or inverse bound for this zero is
required. The original inverse family only names the retained geometry. -/
theorem TrineRegionalZeroData.finiteEnergy {ℓ : ℝ}
    (c : TrineRegionalZeroData L R ψ B I ℓ) (hδ : 0 < δ) :
    IntegrableOn (stripDensity D c.physicalMap) Floer.openStrip := by
  have hi :
      ContDiffOn ℝ ∞
        (c.tube_data.tube.fullBoundedValue c.correction : Point → Fibre) Floer.openStrip ∧
      ContMDiffOn 𝓘(ℝ, Point) I₃ ∞
        (stripMap (c.tube_data.tube.map c.correction)) Floer.openStrip ∧
      ∀ z ∈ Floer.openStrip, stripResidual D (c.tube_data.tube.map c.correction) z = 0 := by
    exact c.tube_data.tube.spatialOffsetSection_zero_actual_equation
      _ _ _ _ _ c.tube_data.principal_smooth c.tube_data.residual_smooth
      D hδ.le c.offset c.offset_eq c.tube_data.background_mem c.tube_data.background_smooth
      c.tube_data.coefficients_exact c.correction_region c.equation_zero
  let ξ : Point →ᵇ Fibre := c.tube_data.tube.fullBoundedValue c.correction
  have hξ : ContDiffOn ℝ ∞ (ξ : Point → Fibre) Floer.openStrip := hi.1
  obtain ⟨hv, hs⟩ := completed_open_value_and_velocity_memLp_two
    c.tube_data.tube hδ c.correction hξ
  have hL := regional_aligned_value_and_velocity ξ I.left_alignment hξ hv hs
  have hR := regional_aligned_value_and_velocity ξ I.right_alignment hξ hv hs
  let f : Point → (Fin 3 → Vec3) := fun z ↦ trineSpatialResidualAmbient L.representative.map
    (trineSpatialResidualFeatureMap L.representative.map L.transport (z + (ℓ, 0)),
      I.left_alignment (ξ z))
  let g : Point → (Fin 3 → Vec3) := fun z ↦ trineSpatialResidualAmbient R.representative.map
    (trineSpatialResidualFeatureMap R.representative.map R.transport (z + (-ℓ, 0)),
      I.right_alignment (ξ z))
  have hf : MemLp (fun z ↦ fderiv ℝ f z ds) 2 ν :=
    component_shifted_ambient_longitudinal_memLp_two L.representative L.transport
      L.component ℓ _ hL.1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun z _ ↦ regional_aligned_value_bound ξ I.left_alignment z) hL.2.1 hL.2.2
  have hg : MemLp (fun z ↦ fderiv ℝ g z ds) 2 ν :=
    component_shifted_ambient_longitudinal_memLp_two R.representative R.transport
      R.component (-ℓ) _ hR.1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun z _ ↦ regional_aligned_value_bound ξ I.right_alignment z) hR.2.1 hR.2.2
  have hq := c.smooth hδ
  have hγ : ContDiffOn ℝ ∞
      (trineSpatialInclusion ∘ stripMap (c.tube_data.tube.map c.correction)) Floer.closedStrip :=
    (contMDiff_trineSpatialInclusion.comp_contMDiffOn hq).contDiffOn
  have hleft : ∀ z ∈ Floer.closedStrip, z.1 ≤ -1 →
      (trineSpatialInclusion ∘ stripMap (c.tube_data.tube.map c.correction)) z = f z := by
    intro z hz hzs
    change trineSpatialInclusion (stripMap (c.tube_data.tube.map c.correction) z) = _
    rw [c.tube_data.tube.stripMap_eq_tube_fullBoundedValue c.correction_region hz,
      c.tube_data.literal ⟨hz, mem_univ _⟩, chordFlowSplicedTube_left _ hσ _ _ _ _ _ _ _ hzs]
    exact (trineSpatialResidualAmbient_eq_tube L.representative L.transport
      L.component.tube L.component.tube_literal (z + (ℓ, 0))
      (I.left_alignment (ξ z))).symm
  have hright : ∀ z ∈ Floer.closedStrip, 1 ≤ z.1 →
      (trineSpatialInclusion ∘ stripMap (c.tube_data.tube.map c.correction)) z = g z := by
    intro z hz hzs
    change trineSpatialInclusion (stripMap (c.tube_data.tube.map c.correction) z) = _
    rw [c.tube_data.tube.stripMap_eq_tube_fullBoundedValue c.correction_region hz,
      c.tube_data.literal ⟨hz, mem_univ _⟩, chordFlowSplicedTube_right _ hσ _ _ _ _ _ _ _ hzs]
    convert (trineSpatialResidualAmbient_eq_tube R.representative R.transport
      R.component.tube R.component.tube_literal (z + (-ℓ, 0))
      (I.right_alignment (ξ z))).symm using 1;
      simp only [ξ, sub_eq_add_neg, Prod.neg_mk, neg_zero]
  have hds := memLp_longitudinal_of_exterior_comparison _ f g hγ hf hg hleft hright
  exact trine_stripFiniteEnergy_of_longitudinal_memLp _ hq hi.2.2 hds

end JainFirst.Pairwise.TrineAmbient
