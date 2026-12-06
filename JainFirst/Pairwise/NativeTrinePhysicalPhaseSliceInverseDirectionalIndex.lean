module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseDirectionalOrbit
public import JainFirst.Native.StripAnalysis.StripDirectionalParametrix
public import JainFirst.Pairwise.CobordismFixedBoundaryUniformWeightIndex
import all JainFirst.Native.BlockF2WeightGauge

/-!
The actual directional component path has constant Fredholm index
throughout the original retained radius. A second fixed-domain affine
path connects the original growing weight to zero, provided its
Fredholmness on the already selected closed interval is established.
No weight or component is changed in either argument.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 Native.StripAnalysis
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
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
local notation "Dir" => fun a : ℝ ↦ stripJetOperator 0 P 4 (stripDirectionalSymbol L.coefficient a)

/-- The Fredholm index of each retained directional model is the index
of the very same component at zero directional parameter. -/
theorem directional_index_eq_original_zero (a : ℝ) (ha : |a| ≤ L.directional_radius) :
    (Dir a).index = (stripJetOperator 0 P 4 L.coefficient).index := by
  let T := stripJetOperator 0 P 4 L.coefficient
  let V := stripGrowingValueL 0 P 4
  let : CompleteSpace (StripW1p 0 P 4) := Submodule.topologicalClosure.completeSpace _
  apply ContinuousLinearMap.index_eq_of_segment
  intro t
  let b := (1 - (t : ℝ)) * a
  have ht₀ : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  have hb : |b| ≤ L.directional_radius := by
    change |(1 - (t : ℝ)) * a| ≤ L.directional_radius
    rw [abs_mul, abs_of_nonneg ht₀]
    have ht : (1 - (t : ℝ)) * |a| ≤ |a| := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (sub_le_self 1 t.property.1) (abs_nonneg a)
    exact ht.trans ha
  have hAffine :
      (1 - (t : ℝ)) • Dir a + (t : ℝ) • T = Dir b := by
    change (1 - (t : ℝ)) • stripJetOperator 0 P 4 (stripDirectionalSymbol L.coefficient a) +
      (t : ℝ) • T = stripJetOperator 0 P 4 (stripDirectionalSymbol L.coefficient b)
    rw [stripJetOperator_directional_eq_sub, stripJetOperator_directional_eq_sub]
    change (1 - (t : ℝ)) • (T - a • V) + (t : ℝ) • T = T - b • V
    dsimp only [b]
    module
  rw [hAffine]
  exact (L.directional_inverse b hb).1

private theorem retained_weightCorrection_smul (b : ℝ) :
    stripWeightCorrection 0 b P 4 = b • stripWeightCorrection 0 1 P 4 := by
  ext1 x
  apply Lp.ext
  rw [smul_apply]
  filter_upwards [stripWeightCorrection_ae 0 b P 4 x,
    stripWeightCorrection_ae 0 1 P 4 x,
    Lp.coeFn_smul b (stripWeightCorrection 0 1 P 4 x)] with z hz h₁ hs
  rw [hz, hs, Pi.smul_apply, h₁]
  simp only [stripWeightLogDerivative, one_mul, smul_smul]

/-- Index transport on the original closed interval, without widening
or reselecting it. Only Fredholmness along this path remains to be
read back from the retained two-ended spectral calculation. -/
theorem growing_index_eq_original_zero_of_retainedFredholm
    (hδ : 0 ≤ δ)
    (hFred : ∀ b : ℝ, b ∈ Icc (0 : ℝ) δ →
      (stripJetOperator b P 4 L.coefficient).IsFredholm) :
    (stripJetOperator δ P 4 L.coefficient).index =
      (stripJetOperator 0 P 4 L.coefficient).index := by
  let X (b : ℝ) := stripJetOperator b P 4 L.coefficient
  let E (b : ℝ) := X 0 - b • stripWeightCorrection 0 1 P 4
  let : CompleteSpace (StripW1p 0 P 4) := Submodule.topologicalClosure.completeSpace _
  have hA : ∀ᵐ z ∂ν, ∀ v : Fibre, L.coefficient z (0, v, 0) = v := by
    filter_upwards [L.coefficient_literal] with z hz v
    simpa only [map_zero, add_zero] using hz (0, v, 0)
  have hGauge (b : ℝ) :
      (E b).comp (stripWeightGauge b 0 P 4).toContinuousLinearMap =
        (stripWeightTargetGauge (V := Fibre) b 4).toContinuousLinearMap.comp (X b) := by
    have H := stripJetOperator_weightGauge b 0 P 4 L.coefficient hA
    rw [sub_zero, retained_weightCorrection_smul L] at H
    exact H
  have hEF (b : ℝ) (hb : b ∈ Icc (0 : ℝ) δ) : (E b).IsFredholm :=
    (ContinuousLinearMap.isFredholm_iff_of_comp_eq (stripWeightGauge b 0 P 4)
      (stripWeightTargetGauge (V := Fibre) b 4) (hGauge b).symm).mp (hFred b hb)
  have hWeight : (X δ).index = (E δ).index := by
    calc
      (X δ).index =
        ((stripWeightTargetGauge (V := Fibre) δ 4).toContinuousLinearMap.comp (X δ)).index :=
        ((X δ).index_equiv_comp (stripWeightTargetGauge (V := Fibre) δ 4)).symm
      _ = ((E δ).comp (stripWeightGauge δ 0 P 4).toContinuousLinearMap).index :=
        congrArg ContinuousLinearMap.index (hGauge δ).symm
      _ = (E δ).index := (E δ).index_comp_equiv (stripWeightGauge δ 0 P 4)
  refine hWeight.trans ?_
  apply ContinuousLinearMap.index_eq_of_segment (E δ) (X 0)
  intro t
  let b := (1 - (t : ℝ)) * δ
  have hb : b ∈ Icc (0 : ℝ) δ := by
    refine ⟨mul_nonneg (sub_nonneg.mpr t.property.2) hδ, ?_⟩
    simpa only [b, one_mul] using mul_le_mul_of_nonneg_right (sub_le_self 1 t.property.1) hδ
  have hAffine : (1 - (t : ℝ)) • E δ + (t : ℝ) • X 0 = E b := by
    dsimp only [E, b]
    module
  rw [hAffine]
  exact hEF b hb

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
