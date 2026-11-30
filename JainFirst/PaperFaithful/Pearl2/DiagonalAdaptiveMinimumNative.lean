module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumCuts
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryAntipodalCuts
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseNativeConvergence

/-! Native limits of the marked disc together with the new actual exterior rays. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer JainFirst.NativeInterface.V2
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMorseBoundary FirstUnaryMarkCollision

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "p" k => trineShearMorsePoint k

/-- In either mark-collision sector the new trajectories converge to the
stationary rays and the original holomorphic map has the same stable ghost. -/
theorem adaptive_collision_native (i : Fin 3) (w : ℕ → MinimumPhase) (upper : Bool)
    (hsector : ∀ᶠ n in atTop, phaseSector (w n) = upper)
    (hlim : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (1 : Circle))) :
    TwoMarkedDiscGromovConverges
      (fun n ↦ (AdaptiveMinimum.fromPhase i (w n)).disc.map.val)
      (fun n j ↦ (AdaptiveMinimum.fromPhase i (w n)).disc.mark j) (target i upper) ∧
    (∀ n t, (AdaptiveMinimum.fromPhase i (w n)).output.curve t = p 0) ∧
    Tendsto (fun n ↦ adaptiveRay (Ici (0 : ℝ)) (Incidence.axialBoundary i (w n).val)) atTop
      (𝓝 (ContinuousMap.const _ (p 0))) := by
  refine ⟨actual_collision_gromov_limit_of_phaseSector i w upper hsector hlim, ?_, ?_⟩
  · intro n t
    rw [fromPhase_output_actual]
    exact trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero (trineShearMorsePoint_critical 0) t.val
  · have hconst : adaptiveRay (Ici (0 : ℝ)) (p 0) = ContinuousMap.const _ (p 0) := by
      apply ContinuousMap.ext
      intro t
      change Φ t.val (p 0) = p 0
      exact trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero (trineShearMorsePoint_critical 0) t.val
    rw [← hconst]
    exact collision_input_tendsto i w hlim

/-- The actual antipodal Gromov limit keeps the noncolliding marked disc.
The terminal ray and the shifted outgoing trajectory both use the new field. -/
theorem adaptive_antipodal_native_subseq (i : Fin 3) (w : ℕ → MinimumPhase)
    (hlim : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (-1 : Circle))) :
    ∃ (σ : ℕ → ℕ) (τ : ℕ → ℝ) (z : trineAdaptiveField_adapted.morseTrajectorySlice (p 1) (p 0)),
      StrictMono σ ∧ Tendsto τ atTop atTop ∧
      DiscGromovConverges trineProductForm (fun n ↦ (AdaptiveMinimum.fromPhase i (w (σ n))).disc.map.val)
        (fun n ↦ (AdaptiveMinimum.fromPhase i (w (σ n))).disc.mark 0)
        (FirstUnaryNativeConvergence.nativeStableTarget (trineRelativeMaslov_diagonalBasis i) (antipodalFirst i)) ∧
      Tendsto (fun n ↦ ((AdaptiveMinimum.fromPhase i (w (σ n))).disc.mark 1 : ℂ)) atTop
        (𝓝 (((antipodal i).disc.mark 1 : Circle) : ℂ)) ∧
      Tendsto (fun n ↦ adaptiveRay (Ici (0 : ℝ)) (Incidence.axialBoundary i (w (σ n)).val)) atTop
        (𝓝 (adaptiveRay (Ici 0) (Incidence.axialBoundary i (-1)))) ∧
      ∀ t : ℝ, Tendsto (fun n ↦ Φ (τ n + t) (Incidence.axialBoundary i (w (σ n)).val)) atTop (𝓝 (Φ t z.val)) := by
  obtain ⟨σ, τ, z, hσ, hτ, _, hfixed, hshift⟩ := adaptive_antipodal_phase_subseq i w hlim
  obtain ⟨hdisc, hmark, _, _⟩ := actual_antipodal_disc_and_ray_limit i (w ∘ σ) (hlim.comp hσ.tendsto_atTop)
  exact ⟨σ, τ, z, hσ, hτ, hdisc, hmark, hfixed, hshift⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
