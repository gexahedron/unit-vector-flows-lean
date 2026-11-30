module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTrine
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseNativeConvergence
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

/-! The actual compact-open exterior rays for the transported minimum phase family. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryCarrier FirstUnaryMorseBoundary MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "p" k => trineShearMorsePoint k

structure Raw (i k : Fin 4) (j : Fin 3) where
  disc : TwoMarkedDisc (trineDiagonalBasis j)
  output : BackwardEdge trineAdaptiveField (markedEval disc 0) (p i)
  input : ForwardEdge trineAdaptiveField (markedEval disc 1) (p k)

private theorem stable_minimum_phase (i : Fin 3) (w : MinimumPhase) :
    Incidence.axialBoundary i w.val ∈ (Φ).stableSet (p 0) :=
  (trineAdaptive_same_stable 0 _).2 ((axial_stable_minimum_iff i _).2 w.property.2)

private theorem stable_antipodal_phase (i : Fin 3) :
    Incidence.axialBoundary i (-1) ∈ (Φ).stableSet (p 1) :=
  (trineAdaptive_same_stable 1 _).2 (axial_antipode_stable_one i)

private def atPhase (i : Fin 3) (w : Circle) (hw : w ≠ 1) (k : Fin 4)
    (hs : Incidence.axialBoundary i w ∈ (Φ).stableSet (p k)) : Raw 0 k i where
  disc := phaseDisc i w hw
  output := HalfTrajectory.ofFlow trineAdaptiveField_adapted (Iic_mem_atBot 0)
    (Flow.mem_unstableSet.1 ((trineAdaptive_same_unstable 0 _).2 (by
      rw [unstableSet_minimum, mem_singleton_iff, phaseDisc_eval_zero, trineShearMorsePoint_zero])))
  input := HalfTrajectory.ofFlow trineAdaptiveField_adapted (Ici_mem_atTop 0)
    (Flow.mem_stableSet.1 ((phaseDisc_eval_one i w hw).symm ▸ hs))

def fromPhase (i : Fin 3) (w : MinimumPhase) : Raw 0 0 i :=
  atPhase i w.val w.property.1 0 (stable_minimum_phase i w)

def antipodal (i : Fin 3) : Raw 0 1 i :=
  atPhase i (-1) neg_one_ne_one_circle 1 (stable_antipodal_phase i)

def adaptiveRay (s : Set ℝ) : C(TrineLevel, C(s, TrineLevel)) :=
  (⟨fun q : TrineLevel × s ↦ Φ q.2.val q.1, (Φ).cont'.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)⟩ :
    C(TrineLevel × s, TrineLevel)).curry

theorem fromPhase_output_actual (i : Fin 3) (w : MinimumPhase) :
    (fromPhase i w).output.curve = ⇑(adaptiveRay (Iic 0) (p 0)) := by
  funext t
  change Φ t.val (markedEval (phaseDisc i w.val w.property.1) 0) = Φ t.val (p 0)
  rw [phaseDisc_eval_zero, trineShearMorsePoint_zero]

theorem fromPhase_input_actual (i : Fin 3) (w : MinimumPhase) :
    (fromPhase i w).input.curve = ⇑(adaptiveRay (Ici 0) (Incidence.axialBoundary i w.val)) := by
  funext t
  change Φ t.val (markedEval (phaseDisc i w.val w.property.1) 1) = Φ t.val (Incidence.axialBoundary i w.val)
  rw [phaseDisc_eval_one]

theorem antipodal_input_actual (i : Fin 3) :
    (antipodal i).input.curve = ⇑(adaptiveRay (Ici 0) (Incidence.axialBoundary i (-1))) := by
  funext t
  change Φ t.val (markedEval (phaseDisc i (-1) neg_one_ne_one_circle) 1) = Φ t.val (Incidence.axialBoundary i (-1))
  rw [phaseDisc_eval_one]

/-- The finite charts use actual compact-open convergence on the new input ray. -/
theorem phase_input_tendsto (i : Fin 3) (w : ℕ → MinimumPhase) {u : Circle}
    (hw : Tendsto (fun n ↦ (w n).val) atTop (𝓝 u)) :
    Tendsto (fun n ↦ adaptiveRay (Ici (0 : ℝ)) (Incidence.axialBoundary i (w n).val)) atTop
      (𝓝 (adaptiveRay (Ici 0) (Incidence.axialBoundary i u))) :=
  (adaptiveRay (Ici 0)).continuous.continuousAt.tendsto.comp
    ((continuous_axialBoundary i).continuousAt.tendsto.comp hw)

/-- At the mark collision the observed new half-ray converges to the
stationary actual ray. This is at the phase where the holomorphic map bubbles. -/
theorem collision_input_tendsto (i : Fin 3) (w : ℕ → MinimumPhase)
    (hw : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (1 : Circle))) :
    Tendsto (fun n ↦ adaptiveRay (Ici (0 : ℝ)) (Incidence.axialBoundary i (w n).val)) atTop
      (𝓝 (adaptiveRay (Ici 0) (p 0))) := by
  have he : Incidence.axialBoundary i (1 : Circle) = p 0 :=
    (Incidence.axialBoundary_one i).trans trineShearMorsePoint_zero.symm
  rw [← he]
  exact phase_input_tendsto i w hw

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
