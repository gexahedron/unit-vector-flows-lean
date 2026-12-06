module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInversePhysicalColumnAlgebra
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInversePhysicalColumnResidual
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseIntegratedResponse
import all JainFirst.Pairwise.TrineHeightGluingLocalModels

/-! The two exact physical translation columns, with uniform norm, small
actual centre residual, and controlled normalized two-phase response. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 Native.StripAnalysis
open JainFirst.Analysis JainFirst.Native.Slice.Block JainFirst.StripGluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "Point" => ℝ × ℝ
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Whole" => TrineGluingWholeFeatures
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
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

/-- The selected original physical left and right tests, and exact original
patched translation orbits give uniformly controlled literal columns. -/
theorem exists_retainedPhaseInverse_physicalColumns
    {r₀ r₁ ℓ K η R₀ : ℝ} (C : Packet ℓ)
    (W : RetainedPhaseInversePatches L R ψ B I C K η)
    (KL : OriginalComponentPhase L r₀) (KR : OriginalComponentPhase R r₁)
    (hδ : 0 ≤ δ) (hℓ : 0 < ℓ) (hη : 0 ≤ η)
    (hαL : |-δ| ≤ δ) (hαR : |δ| ≤ δ) (hR₀ : 2 * R₀ ≤ ℓ)
    (hKL : ∀ z ∈ tsupport KL.test.cutoff, |z.1| ≤ R₀)
    (hKR : ∀ z ∈ tsupport KR.test.cutoff, |z.1| ≤ R₀) :
    let A₀ := Real.exp (δ * ℓ) • KL.test.sourceFunctional hδ ℓ eL
    let A₁ := Real.exp (δ * ℓ) • KR.test.sourceFunctional hδ (-ℓ) eR
    let Dδ := stripJetOperator δ (Planes ℓ) 4 C.coefficient
    let M := ‖directionalOrbit L (-δ) hαL‖ + ‖directionalOrbit R δ hαR‖
    let m := (∫ z, |componentPhaseDensity L KL z| ∂ν) +
      (∫ z, |componentPhaseDensity R KR z| ∂ν)
    ∃ U : Point →L[ℝ] StripW1p δ (Planes ℓ) 4,
      ‖U‖ ≤ (Real.exp |δ| * (1 + |δ|)) * K * M ∧
      ‖Dδ.comp U‖ ≤ Real.exp |δ| * (η * M) ∧
      ‖(A₀.prod A₁).comp U - ContinuousLinearMap.id ℝ Point‖ ≤ (δ / ℓ) * m := by
  let G := stripWeightGauge 0 δ (Planes ℓ) 4
  let o₀ := directionalOrbit L (-δ) hαL
  let o₁ := directionalOrbit R δ hαR
  let v₀ := G (nativeFibrePatch 4 ℓ (W.patch 0) o₀)
  let v₁ := G (nativeFibrePatch 4 (-ℓ) (W.patch 2) o₁)
  let U := physicalTwoColumns v₀ v₁
  refine ⟨U, ?_, ?_, ?_⟩
  · have hG : ‖G.toContinuousLinearMap‖ ≤ Real.exp |δ| * (1 + |δ|) := by
      simpa only [zero_sub, abs_neg] using norm_stripWeightGauge_le 0 δ (Planes ℓ) 4
    have hV (j : Fin 3) (o' : StripW1p 0 (LocalPlanes j) 4) :
        ‖G (nativeFibrePatch 4 (shift ℓ j) (W.patch j) o')‖ ≤
          (Real.exp |δ| * (1 + |δ|)) * (K * ‖o'‖) := by
      have hN := (norm_nativeFibrePatch_le 4 (shift ℓ j) (W.patch j)).trans (W.patch_bound j)
      exact (G.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul hG (((nativeFibrePatch 4 (shift ℓ j) (W.patch j)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hN (norm_nonneg _))) (norm_nonneg _) (by positivity))
    exact (norm_physicalTwoColumns_le v₀ v₁).trans
      ((add_le_add (hV 0 o₀) (hV 2 o₁)).trans_eq (by ring))
  · exact (norm_comp_physicalTwoColumns_le _ v₀ v₁).trans
      ((add_le_add
        (norm_retained_patchedOrbit_residual L R ψ B I C W hη 0 o₀
          (directionalOrbit_kernel L (-δ) hαL))
        (norm_retained_patchedOrbit_residual L R ψ B I C W hη 2 o₁
          (directionalOrbit_kernel R δ hαR))).trans_eq (by ring))
  · let m₀ := ∫ z, |componentPhaseDensity L KL z| ∂ν
    let m₁ := ∫ z, |componentPhaseDensity R KR z| ∂ν
    have hm₀ : 0 ≤ m₀ := integral_nonneg (fun _ ↦ abs_nonneg _)
    have hm₁ : 0 ≤ m₁ := integral_nonneg (fun _ ↦ abs_nonneg _)
    have hM : 0 ≤ δ / ℓ := div_nonneg hδ hℓ.le
    have hB₀ (z : Point) :
        (W.patch 0).toFun z = threeStripSourceWeight ℓ 0 z.1 • (eL).symm.toContinuousLinearMap :=
      congrFun (W.patch_eq 0) z
    have hB₁ (z : Point) :
        (W.patch 2).toFun z = threeStripSourceWeight ℓ 2 z.1 • (eR).symm.toContinuousLinearMap :=
      congrFun (W.patch_eq 2) z
    apply norm_physicalTwoColumns_phase_error_le _ _ _ _ (mul_nonneg hM (add_nonneg hm₀ hm₁))
    · exact (left_canonical_patched_phase_error L KL hδ hℓ hR₀ hKL eL
        (W.patch 0) hαL (fun z _ ↦ hB₀ z)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm₁) hM)
    · exact (right_canonical_patched_phase_error R KR hδ hℓ hR₀ hKR eR
        (W.patch 2) hαR (fun z _ ↦ hB₁ z)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm₀) hM)
    · change Real.exp (δ * ℓ) * KR.test.sourceFunctional hδ (-ℓ) eR v₀ = 0
      have hCross : KR.test.sourceFunctional hδ (-ℓ) eR v₀ = 0 :=
        left_canonical_patched_right_phase_zero L KR.test hδ hℓ hR₀ hKR eL eR
          (W.patch 0) hαL hB₀
      exact (congrArg (fun x : ℝ ↦ Real.exp (δ * ℓ) * x) hCross).trans (mul_zero _)
    · change Real.exp (δ * ℓ) * KL.test.sourceFunctional hδ ℓ eL v₁ = 0
      have hCross : KL.test.sourceFunctional hδ ℓ eL v₁ = 0 :=
        right_canonical_patched_left_phase_zero R KL.test hδ hℓ hR₀ hKL eL eR
          (W.patch 2) hαR hB₁
      exact (congrArg (fun x : ℝ ↦ Real.exp (δ * ℓ) * x) hCross).trans (mul_zero _)

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
