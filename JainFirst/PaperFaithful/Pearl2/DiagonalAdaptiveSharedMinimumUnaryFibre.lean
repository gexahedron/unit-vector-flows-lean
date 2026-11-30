module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumUnaryPhase
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveDecoratedUnaryEquation
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryAdjacent
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonConfiguration
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveFlags
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers

/-! The same selected source profile gives the whole actual minimum
one-disc family with an inverse on physical marked quotients and rays. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryCarrier MiddleUnary MorseCarriers TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2850000

local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "A" => sharedUnarySourceParameter sharedCommonCutoffRadius

private abbrev MinimumShared (i : Fin 3) := SharedUnaryConfiguration A 0 0 i

private theorem minimumOutput_eval {i : Fin 3} (u : MinimumShared i) :
    DiscModuli.eval 1 u.disc = p₀ := by
  have h := Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted
    isPreconnected_Iic u.output (Iic_mem_atBot 0))
  rw [trineAdaptive_same_unstable, unstableSet_minimum, mem_singleton_iff] at h
  exact h

private def minimumOrbit (i : Fin 3) (r : ℝ) : TriangleTwoMarkedFibre i p₀ :=
  triangleTwoMarkedOrbit i p₀ (sharedUnarySecondMark r)

private theorem minimumOrbit_mark (i : Fin 3) (r : ℝ) :
    triangleTwoMarkedFibreEquiv i (DiscModuli.eval 0 (minimumOrbit i r).val)
      ⟨(minimumOrbit i r).val, rfl⟩ = sharedUnarySecondMark r :=
  (phaseAtBase _ _ (minimumOrbit i r).property).symm.trans (triangleTwoMarkedFibreEquiv_orbit _ _ _)

private theorem minimumOrbit_second (i : Fin 3) (r : ℝ) :
    DiscModuli.eval 1 (minimumOrbit i r).val = basedBoundary i p₀ (sourcePhase r) := by
  have h := secondEvaluation_eq_based i p₀ (minimumOrbit i r)
  unfold minimumOrbit at h
  rw [triangleTwoMarkedFibreEquiv_orbit] at h
  exact h

private def minimumSharedModel (i : Fin 3) (r : {r : ℝ // r ≠ 0}) :
    MinimumShared i where
  phase := -r.val
  disc := sharedUnarySwapOrbit (minimumOrbit i r.val).val
  markedDomain := Subtype.ext (sharedUnary_swappedPhase _ r.val (minimumOrbit_mark i r.val))
  input := by
    rw [sharedUnarySwapOrbit_eval]
    change SharedBinaryInputRay (A (-r.val)) (DiscModuli.eval 1 (minimumOrbit i r.val).val) p₀
    rw [minimumOrbit_second]
    exact SharedBinaryInputRay.atNode _ ((sharedCommonMinimumPhase_stable i r.val).2 r.property)
  output := by
    rw [sharedUnarySwapOrbit_eval]
    change BackwardEdge trineAdaptiveField (DiscModuli.eval 0 (minimumOrbit i r.val).val) p₀
    rw [(minimumOrbit i r.val).property]
    apply HalfTrajectory.ofFlow trineAdaptiveField_adapted (Iic_mem_atBot 0)
    exact tendsto_const_nhds.congr (fun t ↦ (trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero
      (trineShearMorsePoint_critical 0) t).symm)

private theorem minimumSwappedDisc_eq {i : Fin 3} (u : MinimumShared i) :
    sharedUnarySwapOrbit u.disc = (minimumOrbit i (-u.phase)).val := by
  have h : DiscModuli.eval 0 (sharedUnarySwapOrbit u.disc) = p₀ := by
    rw [sharedUnarySwapOrbit_eval]
    exact minimumOutput_eval u
  have hm : (⟨sharedUnarySwapOrbit u.disc, h⟩ : TriangleTwoMarkedFibre i p₀) =
      minimumOrbit i (-u.phase) := by
    apply (triangleTwoMarkedFibreEquiv i p₀).injective
    rw [phaseAtBase, minimumOrbit, triangleTwoMarkedFibreEquiv_orbit]
    exact Subtype.ext (sharedUnary_swappedPhase u.disc u.phase u.markedDomain)
  exact congrArg Subtype.val hm

private theorem minimumPhase_ne_zero {i : Fin 3} (u : MinimumShared i) : -u.phase ≠ 0 := by
  have he : DiscModuli.eval 0 u.disc = basedBoundary i p₀ (sourcePhase (-u.phase)) := by
    have hh := minimumOrbit_second i (-u.phase)
    rw [← minimumSwappedDisc_eq u, sharedUnarySwapOrbit_eval] at hh
    exact hh
  have hs := u.input.original_stable
  rw [he] at hs
  apply (sharedCommonMinimumPhase_stable i (-u.phase)).1
  rwa [neg_neg]

/-- The actual minimum branch on the common chosen source datum has
precisely the two old open output-first phase sectors. -/
def sharedCommonMinimumUnaryEquiv (i : Fin 3) :
    SharedUnaryConfiguration A 0 0 i ≃ {r : ℝ // r ≠ 0} where
  toFun u := ⟨-u.phase, minimumPhase_ne_zero u⟩
  invFun := minimumSharedModel i
  left_inv u := by
    apply SharedUnaryConfiguration.ext_phase_disc (neg_neg _)
    exact (congrArg sharedUnarySwapOrbit (minimumSwappedDisc_eq u)).symm.trans
      (sharedUnarySwapOrbit_twice u.disc)
  right_inv r := Subtype.ext (neg_neg _)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
