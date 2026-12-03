module

public import JainFirst.Floer.RoundDiscProductEquatorLiftedChart
import all JainFirst.Floer.RoundDiscProductEquatorLiftedChart
import all JainFirst.Floer.RoundDiscProductTrineEquatorTrace

/-! The derivative of the literal marked evaluation in the actual native
circle's extended chart is onto on the true constant-factor kernel. -/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 115000

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

local notation "V" => EuclideanSpace ℝ (Fin 1)
local notation "Iℝ" => 𝓘(ℝ)
local notation "Iᵥ" => 𝓘(ℝ, V)

/-- The actual native extended chart does not lose the invertible real
marked derivative of the prescribed smooth circle-valued lift. -/
theorem exists_roundDiscEquatorCircleCurve_extChart_derivative (a : Circle) :
    ∃ B : ℝ ≃L[ℝ] V, HasFDerivAt (fun s : ℝ ↦
      extChartAt (𝓡 1) a (roundDiscEquatorCircleCurve a s) - extChartAt (𝓡 1) a a)
      B.toContinuousLinearMap 0 := by
  obtain ⟨D, hD⟩ := exists_roundDiscEquatorCircleCurve_derivative a
  let c := roundDiscEquatorCircleCurve a
  let χ := extChartAt (𝓡 1) a
  have hχ : HasMFDerivAt (𝓡 1) Iᵥ χ (c 0) (ContinuousLinearMap.id ℝ V) := by
    change HasMFDerivAt (𝓡 1) Iᵥ χ (roundDiscEquatorCircleCurve a 0) (ContinuousLinearMap.id ℝ V)
    rw [roundDiscEquatorCircleCurve_zero]
    have h := (mdifferentiableAt_extChartAt (I := 𝓡 1) (mem_chart_source _ a)).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h
    exact h
  let B : ℝ ≃L[ℝ] V := ((tangentSpaceCastModel Iℝ (0 : ℝ)).symm.trans D).trans
    (tangentSpaceCastModel (𝓡 1) (c 0))
  refine ⟨B, ?_⟩
  apply ((hχ.comp 0 hD).hasFDerivAt.sub_const (χ a)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro s
  rfl

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "W" => RoundDiscEquatorNativeGraph (q := q)

/-- The genuine marked lift, its literal `extChartAt` derivative, and its
actual surjectivity on the original real completed residual kernel. -/
theorem exists_roundDiscEquatorNativeLiftedEvaluation (hq : 2 < q) (a : Circle) :
    ∃ (U : Set W) (eval : W → V), IsOpen U ∧ 0 ∈ U ∧ eval 0 = 0 ∧
      (∀ x ∈ U, ∃ y : Circle, (roundDiscSphereEquatorPoint y).val = roundDiscEquatorNativeMap hq a x 1 ∧
        y ∈ (extChartAt (𝓡 1) a).source ∧ eval x = extChartAt (𝓡 1) a y - extChartAt (𝓡 1) a a) ∧
      HasFDerivAt eval (fderiv ℝ eval 0) 0 ∧
      ∀ v : V, ∃ x : W, roundDiscEquatorNativeResidual x = 0 ∧ fderiv ℝ eval 0 x = v := by
  let χ := extChartAt (𝓡 1) a
  let R := roundDiscEquatorNativeMarkedRead hq
  let F : W → Circle := roundDiscEquatorCircleCurve a ∘ R
  let eval (x : W) := χ (F x) - χ a
  let U := F ⁻¹' χ.source
  have hF0 : F 0 = a := by
    change roundDiscEquatorCircleCurve a (R 0) = a
    rw [R.map_zero, roundDiscEquatorCircleCurve_zero]
  have hU : IsOpen U := (isOpen_extChartAt_source a).preimage
    ((contMDiff_roundDiscEquatorCircleCurve a).continuous.comp R.continuous)
  have h0 : (0 : W) ∈ U := by
    change F 0 ∈ χ.source
    rw [hF0]
    exact mem_extChartAt_source a
  obtain ⟨D, hD⟩ := exists_roundDiscEquatorCircleCurve_extChart_derivative a
  have hD' : HasFDerivAt (fun s : ℝ ↦ χ (roundDiscEquatorCircleCurve a s) - χ a)
      D.toContinuousLinearMap (R 0) := by rwa [R.map_zero]
  have he : HasFDerivAt eval (D.toContinuousLinearMap.comp R) 0 := hD'.comp 0 R.hasFDerivAt
  have hEval0 : eval 0 = 0 := by change χ (F 0) - χ a = 0; rw [hF0, sub_self]
  refine ⟨U, eval, hU, h0, hEval0, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨F x, roundDiscEquatorNativeMarkedRead_lift hq a x, hx, rfl⟩
  · simpa only [he.fderiv] using he
  · intro v
    let L := roundDiscEquatorNativeKernelEquiv hq
    let x := L.symm (D.symm v)
    refine ⟨x.val, x.property, ?_⟩
    rw [he.fderiv]
    change D (R x.val) = v
    rw [roundDiscEquatorNativeMarkedRead_ker hq x, L.apply_symm_apply, D.apply_symm_apply]

end JainFirst.NativeInterface.V2
