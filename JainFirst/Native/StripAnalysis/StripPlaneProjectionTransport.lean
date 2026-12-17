module

public import JainFirst.Native.StripAnalysis.StripPlaneProjectionTails
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Basic
import all JainFirst.Floer.Strip

/-! A fixed finite-dimensional coordinate change preserves the exact projector tail estimate. -/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

open Floer

set_option backward.isDefEq.respectTransparency false

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

local notation "Pt" => (ℝ × ℝ)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)

/-- Transporting the plane by the actual local frame and the fixed coordinate equivalence
gives the same first-jet bound for the exact limit projector. -/
theorem exists_transportedPlaneProjection_tail_C1
    (e : V ≃L[ℝ] W) (H : Pt → V →L[ℝ] V) (H₀ : V ≃L[ℝ] V)
    (L : Submodule ℝ V) (P : ℝ → Submodule ℝ V)
    (positive : Bool) {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail positive) (𝓝 0)) {C : ℝ} (hC : 0 < C)
    (hH : ∀ᶠ s in tail positive, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ H closedStrip (s, t) ∧
        ‖H (s, t) - H₀.toContinuousLinearMap‖ +
          ‖fderivWithin ℝ H closedStrip (s, t)‖ ≤ C * ρ s)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hP : ∀ᶠ s in tail positive, P s = L.map (H (s, t)).toLinearMap) :
    let R := fun s ↦ (P s).map e.toLinearMap
    let Q := L.map (H₀.trans e).toLinearMap
    ∃ B > 0, ∀ᶠ s in tail positive, ‖(R s).starProjection - Q.starProjection‖ +
      ‖deriv (fun r ↦ (R r).starProjection) s‖ ≤ B * ρ s := by
  let : NormedSpace ℝ L := inferInstance
  let : FiniteDimensional ℝ L := inferInstance
  have hSub : (L.subtypeL : L →L[ℝ] V).range = L := by
    change L.subtype.range = L
    exact Submodule.range_subtype L
  let τ (K : V →L[ℝ] V) : L →L[ℝ] W :=
    e.toContinuousLinearMap ∘L K ∘L L.subtypeL
  have hτ : ContDiff ℝ 1 τ :=
    contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  let A := τ ∘ H
  let A₀ := τ H₀.toContinuousLinearMap
  have hInj : Injective A₀ := e.injective.comp (H₀.injective.comp Subtype.val_injective)
  obtain ⟨M, hM, hMt⟩ := exists_closedStrip_tail_C1_comp τ hτ.contDiffAt hρ hC hH
  have hA : ∀ᶠ s in tail positive, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ A closedStrip (s, t) ∧
        ‖A (s, t) - A₀‖ + ‖fderivWithin ℝ A closedStrip (s, t)‖ ≤ M * ρ s := by
    filter_upwards [hH, hMt] with s hs hM₀
    exact fun t ht ↦ ⟨(hτ.differentiable (by simp)).differentiableAt.comp_differentiableWithinAt
      (s, t) (hs t ht).1, hM₀ t ht⟩
  let R (s : ℝ) := (P s).map e.toLinearMap
  have hR : ∀ᶠ s in tail positive, R s = (A (s, t)).range := by
    filter_upwards [hP] with s hs
    change (P s).map e.toLinearMap = (e.toContinuousLinearMap ∘L H (s, t) ∘L L.subtypeL).range
    rw [hs, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.range_comp, LinearMap.range_comp, hSub]
    rfl
  have hLim : A₀.range = L.map (H₀.trans e).toLinearMap := by
    change (e.toContinuousLinearMap ∘L H₀.toContinuousLinearMap ∘L L.subtypeL).range = _
    rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.range_comp, LinearMap.range_comp, hSub, ← Submodule.map_comp]
    rfl
  obtain ⟨N, hN, hNt⟩ := exists_stripPlaneProjection_tail_C1 A A₀ hInj positive hρ hM hA t ht R hR
  have hProj := congrArg (fun U : Submodule ℝ W ↦ U.starProjection) hLim
  exact ⟨N, hN, by simpa only [hProj] using hNt⟩

end JainFirst.Native.StripAnalysis

