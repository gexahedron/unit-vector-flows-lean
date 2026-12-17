module

public import JainFirst.Floer.RoundDiscProductEquatorNativeTube
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.RoundDiscProductConstantFredholm
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-! Read the actual constant factor Fredholm equation in the sphere's real model. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 110000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "W" => RoundDiscEquatorNativeGraph (q := q)
local notation "e" => roundDiscEquatorModelLinear
local notation "G" => roundDiscEquatorNativeEquiv (q := q)
local notation "D" => compactDiscResidualL (p := (q : ℝ≥0∞)) roundDiscConstantPlanes

private theorem roundDiscEquatorTarget_inverse {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X ≃L[ℝ] Y) (u : Lp X q μ) :
    L.symm.toContinuousLinearMap.compLpL q μ (L.toContinuousLinearMap.compLpL q μ u) = u := by
  apply Lp.ext
  filter_upwards [L.toContinuousLinearMap.coeFn_compLpL u,
    L.symm.toContinuousLinearMap.coeFn_compLpL (L.toContinuousLinearMap.compLpL q μ u)] with z hz hw
  rw [hw, hz]
  exact L.symm_apply_apply _

/-- The actual Lp readout in the oriented complex coordinate. -/
def roundDiscEquatorTargetEquiv : Lp F q μ ≃L[ℝ] Lp ℂ q μ :=
  ContinuousLinearEquiv.equivOfInverse ((e).toContinuousLinearMap.compLpL q μ)
    ((e).symm.toContinuousLinearMap.compLpL q μ) (roundDiscEquatorTarget_inverse e)
    (roundDiscEquatorTarget_inverse (e).symm)

local notation "T" => roundDiscEquatorTargetEquiv (q := q)

/-- The original round sphere Cartesian residual in its genuine real model. -/
def roundDiscEquatorNativeResidual : W →L[ℝ] Lp F q μ :=
  (T).symm.toContinuousLinearMap.comp ((D).comp (G).toContinuousLinearMap)

theorem roundDiscEquatorNativeResidual_zero_iff (x : W) :
    roundDiscEquatorNativeResidual x = 0 ↔ D (G x) = 0 := by
  change (T).symm (D (G x)) = 0 ↔ _
  rw [← (T).symm.map_zero, (T).symm.injective.eq_iff]

/-- Index one on the actual native sphere carrier, with actual Lp surjectivity. -/
theorem roundDiscEquatorNativeResidual_regular (hq : 2 < q) :
    (roundDiscEquatorNativeResidual (q := q)).IsFredholm ∧
      (roundDiscEquatorNativeResidual (q := q)).index = 1 ∧
      Surjective (roundDiscEquatorNativeResidual (q := q)) := by
  obtain ⟨hF, hI, hS⟩ := roundDiscConstantResidual_regular hq
  refine ⟨(hF.comp_equiv G).equiv_comp (T).symm, ?_, ?_⟩
  · rw [roundDiscEquatorNativeResidual, ContinuousLinearMap.index_equiv_comp,
      ContinuousLinearMap.index_comp_equiv, hI]
  · exact (T).symm.surjective.comp (hS.comp (G).surjective)

/-- The actual physical scalar kernel and its exact real readout at the fixed mark. -/
def roundDiscEquatorNativeKernelEquiv (hq : 2 < q) :
    (roundDiscEquatorNativeResidual (q := q)).ker ≃L[ℝ] ℝ := by
  let A := (roundDiscEquatorNativeResidual (q := q)).ker
  let B := (D).ker
  have h : A.map (G).toLinearMap = B := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (roundDiscEquatorNativeResidual_zero_iff v).1 hv
    · intro hx
      refine ⟨(G).symm x, ?_, (G).apply_symm_apply x⟩
      apply (roundDiscEquatorNativeResidual_zero_iff ((G).symm x)).2
      rwa [(G).apply_symm_apply]
  exact ((G).ofSubmodules A B h).trans (roundDiscConstantKernelEquiv hq)

/-- Every solution in the exact physical native zero domain writes the
same single real coordinate over the whole closed source. -/
theorem roundDiscEquatorNativeKernel_value (hq : 2 < q)
    (x : (roundDiscEquatorNativeResidual (q := q)).ker) (z : K) :
    e (roundDiscEquatorNativeValue hq x.val z) = (roundDiscEquatorNativeKernelEquiv hq x : ℂ) := by
  rw [roundDiscEquatorNativeValue_complex]
  obtain ⟨c, hc⟩ := roundDiscConstantValue_eq_const hq (G x.val)
    ((roundDiscEquatorNativeResidual_zero_iff x.val).1 x.property)
  have he : roundDiscEquatorNativeKernelEquiv hq x = c := by
    change (roundDiscConstantValue hq (G x.val) ⟨1, by simp⟩).re = c
    rw [hc, Complex.ofReal_re]
  rw [he, hc]

end JainFirst.NativeInterface.V2
