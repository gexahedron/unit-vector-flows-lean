module

public import JainFirst.RoundAreaNormalization
public import JainFirst.TrineBoundary
import Mathlib.Geometry.Manifold.Immersion

/-! # Smoothness of the explicit trine disc boundary -/

public noncomputable section

open Metric TauCeti
open scoped ContDiff Manifold

namespace JainFirst

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

/-- The boundary of the explicit round trine disk is smooth in the regular-level atlas. -/
theorem contMDiff_roundTrineBoundary : ContMDiff (𝓡 1) Iₜ ∞ roundTrineBoundary := by
  apply (ContMDiff.iff_comp_isImmersion isLagrangianEmbedding_trineLevel.isImmersion).mpr
  refine ⟨continuous_roundTrineBoundary, ?_⟩
  change ContMDiff (𝓡 1) _ ∞ (fun z : Circle ↦ (roundTrineBoundary z).val)
  simp_rw [roundTrineBoundary_val]
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  exact contMDiff_roundTrineDisc.comp hcoe

/-- The once-around parametrization of the boundary has a smooth extension to the real line. -/
theorem contMDiff_roundTrineBoundaryOnce :
    ContMDiff 𝓘(ℝ, ℝ) Iₜ ∞ (fun t : ℝ ↦ roundTrineBoundary (Circle.exp (2 * Real.pi * t))) :=
  contMDiff_roundTrineBoundary.comp
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff)

end JainFirst
