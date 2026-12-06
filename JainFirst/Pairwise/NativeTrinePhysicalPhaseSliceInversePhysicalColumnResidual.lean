module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInversePhysicalPatch
import all JainFirst.Pairwise.TrineHeightGluingLocalModels
import all JainFirst.Native.BlockF2WeightGauge

/-! Exact residual of an original cut translation orbit in the literal
weighted centre derivative, using the checked forward cutoff defect. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 Native.StripAnalysis
open JainFirst.Analysis JainFirst.Native.Slice.Block JainFirst.StripGluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "Point" => ℝ × ℝ
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Target" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Whole" => TrineGluingWholeFeatures
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) Target Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "Y" => StripLp (E := Fibre) 4
local instance : ProperSpace Whole := FiniteDimensional.proper ℝ Whole

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "eL" => I.left_alignment
local notation "eR" => I.right_alignment
local notation "Packet" => TrineGluingNonlinearTubeData
  L.component R.component ψ B eL eR I.middle_data I.whole_data
    I.radius I.neighbourhood I.chart_radius
local notation "Planes" => chordSplicedPlanes D hσ ψ L.component.tube R.component.tube eL eR B
local notation "LocalPlanes" => trineHeightGluingLocalPlanes L R B
local notation "N" => trineHeightGluingLocalCoefficients L R ψ
local notation "shift" => fun ℓ : ℝ ↦ (![ℓ, 0, -ℓ] : Fin 3 → ℝ)

theorem norm_retained_patchedOrbit_residual {ℓ K η : ℝ} (C : Packet ℓ)
    (W : RetainedPhaseInversePatches L R ψ B I C K η)
    (hη : 0 ≤ η) (j : Fin 3) (v : StripW1p 0 (LocalPlanes j) 4)
    (hv : stripJetOperator 0 (LocalPlanes j) 4 (N j) v = 0) :
    ‖stripJetOperator δ (Planes ℓ) 4 C.coefficient
      (stripWeightGauge 0 δ (Planes ℓ) 4 (nativeFibrePatch 4 (shift ℓ j) (W.patch j) v))‖ ≤
      Real.exp |δ| * (η * ‖v‖) := by
  let T := stripWeightTargetGauge (V := Fibre) δ 4
  let Tb := stripWeightTargetGauge (V := Fibre) (-δ) 4
  let G := stripWeightGauge δ 0 (Planes ℓ) 4
  let G₀ := stripWeightGauge 0 δ (Planes ℓ) 4
  let U : StripW1p 0 (LocalPlanes j) 4 →L[ℝ] StripW1p 0 (Planes ℓ) 4 :=
    nativeFibrePatch (P := LocalPlanes j) (Q := Planes ℓ) 4 (shift ℓ j) (W.patch j)
  let V : Y →L[ℝ] Y := nativeFibreMerge (P := LocalPlanes j) (Q := Planes ℓ) 4 (shift ℓ j) (W.patch j)
  let M := stripSmoothWeightSpliceSymbol C.coefficient δ
  let D₀ : StripW1p 0 (Planes ℓ) 4 →L[ℝ] Y := stripJetOperator 0 (Planes ℓ) 4 M
  let Dδ : StripW1p δ (Planes ℓ) 4 →L[ℝ] Y := stripJetOperator δ (Planes ℓ) 4 C.coefficient
  let A : StripW1p 0 (LocalPlanes j) 4 →L[ℝ] Y := stripJetOperator 0 (LocalPlanes j) 4 (N j)
  let H : StripW1p 0 (LocalPlanes j) 4 →L[ℝ] Y := D₀.comp U - V.comp A
  have hGauge : D₀.comp G.toContinuousLinearMap = T.toContinuousLinearMap.comp Dδ :=
    stripJetOperator_smoothWeightSplice_gauge (Planes ℓ) 4 C.coefficient δ C.coefficient_ds
  have hPoint : D₀ (G (G₀ (U v))) = T (Dδ (G₀ (U v))) :=
    DFunLike.congr_fun hGauge (G₀ (U v))
  have hGG : G (G₀ (U v)) = U v := G.apply_symm_apply (U v)
  have hTT : Tb (T (Dδ (G₀ (U v)))) = Dδ (G₀ (U v)) := T.symm_apply_apply _
  have hTransfer : Dδ (G₀ (U v)) = Tb (D₀ (U v)) :=
    hTT.symm.trans ((congrArg (fun y : Y ↦ Tb y) hPoint.symm).trans
      (congrArg (fun w : StripW1p 0 (Planes ℓ) 4 ↦ Tb (D₀ w)) hGG))
  have hB : ‖H‖ ≤ η := norm_nativeFibre_spliceCommutator_le
    (P := LocalPlanes j) (Q := Planes ℓ) 4 (shift ℓ j) (W.patch j) M (N j) hη (W.forward j)
  have hv₀ : A v = 0 := hv
  have he : H v = D₀ (U v) := by
    change D₀ (U v) - V (A v) = D₀ (U v)
    simp only [hv₀, map_zero, sub_zero]
  have hSmall : ‖D₀ (U v)‖ ≤ η * ‖v‖ := by
    calc
      _ = ‖H v‖ := congrArg (fun y : Y ↦ ‖y‖) he.symm
      _ ≤ ‖H‖ * ‖v‖ := H.le_opNorm v
      _ ≤ _ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  have hNorm : ‖Tb.toContinuousLinearMap‖ ≤ Real.exp |δ| := by
    simpa only [Tb, abs_neg] using norm_stripWeightTargetGauge_le (E := Fibre) (-δ) 4
  calc
    _ = ‖Tb (D₀ (U v))‖ := congrArg (fun y : Y ↦ ‖y‖) hTransfer
    _ ≤ ‖Tb.toContinuousLinearMap‖ * ‖D₀ (U v)‖ := Tb.toContinuousLinearMap.le_opNorm _
    _ ≤ _ := mul_le_mul hNorm hSmall (norm_nonneg _) (Real.exp_nonneg _)

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
