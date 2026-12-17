module

public import JainFirst.Native.StripAnalysis.StripChartLocalInverse
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback.Chart

import all JainFirst.Analysis.SpatialChartMixedDifferential

/-! The differential of the moving output frame contributes the actual residual on the overlap. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Jet" => (V × V × V)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν
local notation "Endo" => (V →L[ℝ] V)


open JainFirst.Analysis JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback

/-- Linearize before imposing any zero condition on the centre. Both first
derivatives of the transition disappear after composing the two jet maps. -/
theorem middle_operator_formula (Φ : Point × V → V) (J : V → Endo)
    (z : Point) (A Z Z₀ : Endo)
    (hΦ : ContDiffAt ℝ 2 Φ (z,0))
    (hJ : DifferentiableAt ℝ J (Φ (z,0)))
    (hi : ∀ᶠ w in 𝓝 z, (chartFibreFDeriv Φ w 0).IsInvertible)
    (hA : ∀ v, A v = (chartFibreFDeriv Φ z 0).inverse
      (J (Φ (z,0)) (chartFibreFDeriv Φ z 0 v)))
    (hZ₀ : Z₀ = fderiv ℝ (fun x ↦ (chartFibreFDeriv Φ z x).inverse
      (spatialChartCRResidual Φ J (1,0) (0,1) z x)) 0)
    (j : Jet) :
    let G := fun w ↦ chartFibreFDeriv Φ w 0
    let B := fun w ↦ (G w).inverse
    let D := fderiv ℝ (fun x ↦ (chartFibreFDeriv Φ z x).inverse) 0
    let y := Φ (z,0)
    let k := stripFibreJetField B z j
    k.2.1 + A k.2.2 + Z k.1 =
      B z (j.2.1 + J y j.2.2 + fderiv ℝ J y j.1 (chartBaseFDeriv Φ z 0 (0,1))) +
      D (B z j.1) (spatialChartCRResidual Φ J (1,0) (0,1) z 0) +
      (Z-Z₀) (B z j.1) := by
  intro G B D y k
  have hI : (G z).IsInvertible := mem_of_mem_nhds hi
  have hg : DifferentiableAt ℝ G z := by
    exact (hasFDerivAt_chartFibreFDeriv_base hΦ).differentiableAt
  have hinv := (stripFibreJetField_inverse_at hg hi).2 j
  have h₀ : G z k.1 = j.1 := congrArg Prod.fst hinv
  have hs : G z k.2.1 + fderiv ℝ G z (1,0) k.1 = j.2.1 := congrArg (fun x : Jet ↦ x.2.1) hinv
  have ht : G z k.2.2 + fderiv ℝ G z (0,1) k.1 = j.2.2 := congrArg (fun x : Jet ↦ x.2.2) hinv
  have hZ : Z₀ k.1 = B z (fderiv ℝ J y (G z k.1) (chartBaseFDeriv Φ z 0 (0,1)) +
      fderiv ℝ G z (1,0) k.1 + J y (fderiv ℝ G z (0,1) k.1)) +
      D k.1 (spatialChartCRResidual Φ J (1,0) (0,1) z 0) := by
    rw [hZ₀]
    exact fderiv_spatialChartCRResidual_in_inverseFrame_add hΦ hJ hI (1,0) (0,1) k.1
  have hA' : A k.2.2 = B z (J y (G z k.2.2)) := hA k.2.2
  have hb : B z (G z k.2.1) = k.2.1 := hI.inverse_apply_self _
  have hx : B z j.1 = k.1 := rfl
  rw [hA',hx,sub_apply,hZ,h₀,← hs,← ht]
  simp only [map_add,hb]
  abel

end JainFirst.Native.StripAnalysis
