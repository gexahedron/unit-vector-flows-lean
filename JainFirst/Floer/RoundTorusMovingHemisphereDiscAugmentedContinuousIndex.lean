module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscAugmentedLinearAlgebra
public import TauCeti.Analysis.Fredholm.Restriction
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-! Read the marked augmentation criterion in the continuous-linear category. -/

public noncomputable section

open Function

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option maxHeartbeats 550000

theorem roundTorusMovingHemisphereDiscAugmented_of_continuous_index
    {X₀ Y₀ R₀ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [NormedAddCommGroup R₀] [NormedSpace ℝ R₀]
    [FiniteDimensional ℝ R₀] (a : X₀ →L[ℝ] Y₀) (e : X₀ →L[ℝ] R₀)
    (hF : a.IsFredholm) (hI : a.index = Module.finrank ℝ R₀) (hS : Surjective a)
    (hE : ∀ r : R₀, ∃ x : X₀, a x = 0 ∧ e x = r) : Bijective (a.prod e) := by
  let : FiniteDimensional ℝ a.toLinearMap.ker := hF.finite_ker
  have hrank : Module.finrank ℝ a.toLinearMap.ker = Module.finrank ℝ R₀ := by
    have H := (ContinuousLinearMap.index_of_surjective a hS).symm.trans hI
    exact Int.ofNat.inj H
  change Bijective (a.toLinearMap.prod e.toLinearMap)
  exact roundTorusMovingHemisphereDiscProd_bijective_of_ker_trace a.toLinearMap e.toLinearMap hrank hS hE

/-- The same criterion using the original trace before restriction to the
closed centre-slice submodule. -/
theorem roundTorusMovingHemisphereDiscAugmented_of_submodule_index
    {V₀ Y₀ R₀ : Type} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [NormedAddCommGroup R₀] [NormedSpace ℝ R₀]
    [FiniteDimensional ℝ R₀] (s : Submodule ℝ V₀) (a : s →L[ℝ] Y₀) (e : V₀ →L[ℝ] R₀)
    (hF : a.IsFredholm) (hI : a.index = Module.finrank ℝ R₀) (hS : Surjective a)
    (hE : ∀ r : R₀, ∃ x : s, a x = 0 ∧ e x.val = r) : Bijective (a.prod (e.comp s.subtypeL)) := by
  apply roundTorusMovingHemisphereDiscAugmented_of_continuous_index a (e.comp s.subtypeL) hF hI hS
  exact hE

end JainFirst.NativeInterface.V2
