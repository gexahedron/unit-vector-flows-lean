module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonObservation
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionBoundaryInterface
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonConfiguration
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonDiscs
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonObservation

/-! The actual transported quotient has the topology of all its native observations. -/

public noncomputable section

open Set
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary HighUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

@[expose] def topCommonConfigurationObservationEquiv (i : Fin 3) :
    TopCommonConfiguration i ≃ range (topCommonObservation i) :=
  (topCommonConfigurationEquiv i).trans (topCommonObservationHomeomorph i).toEquiv

/-- The topology is induced by the whole normalized closed disc, its two
ordered marks and both compact-open physical half-rays. -/
instance topCommonConfigurationTopology (i : Fin 3) : TopologicalSpace (TopCommonConfiguration i) :=
  .induced (topCommonConfigurationObservationEquiv i) inferInstance

def topCommonConfigurationHomeomorph (i : Fin 3) :
    TopCommonConfiguration i ≃ₜ range (topCommonObservation i) :=
  (topCommonConfigurationObservationEquiv i).toHomeomorphOfIsInducing ⟨rfl⟩

def topCommonConfigurationPhaseHomeomorph (i : Fin 3) : TopCommonConfiguration i ≃ₜ TopPhaseFibre i :=
  (topCommonConfigurationHomeomorph i).trans (topCommonObservationHomeomorph i).symm

theorem topCommonConfigurationPhaseHomeomorph_apply (i : Fin 3) (u : TopCommonConfiguration i) :
    topCommonConfigurationPhaseHomeomorph i u = topCommonConfigurationEquiv i u := by
  change (topCommonObservationHomeomorph i).symm
    (topCommonObservationHomeomorph i (topCommonConfigurationEquiv i u)) = _
  exact (topCommonObservationHomeomorph i).symm_apply_apply _

theorem topCommonConfiguration_observes_input (i : Fin 3) (u : TopCommonConfiguration i)
    (t : Ici (0 : ℝ)) :
    (topCommonConfigurationHomeomorph i u).val.2.2.2.2 t = u.input.curve t := by
  let p := topCommonConfigurationEquiv i u
  have hu : topCommonConfiguration i p = u := (topCommonConfigurationEquiv i).left_inv u
  change topCommonRayMap (Ici 0) (topCommonPhaseCut i p.val, trineShearMorsePoint 3) t = _
  rw [topCommonRayMap_apply, ← topCommonConfiguration_input_curve]
  exact congrArg (fun q : TopCommonConfiguration i ↦ q.input.curve t) hu

theorem topCommonConfiguration_observes_output (i : Fin 3) (u : TopCommonConfiguration i)
    (t : Iic (0 : ℝ)) :
    (topCommonConfigurationHomeomorph i u).val.2.2.2.1 t = u.output.curve t := by
  let p := topCommonConfigurationEquiv i u
  have hu : topCommonConfiguration i p = u := (topCommonConfigurationEquiv i).left_inv u
  change topCommonRayMap (Iic 0) (topCommonPhaseCut i p.val, (upperOrbit i p.val).eval 0) t = _
  rw [topCommonRayMap_apply, ← topCommonConfiguration_output_curve]
  exact congrArg (fun q : TopCommonConfiguration i ↦ q.output.curve t) hu

/-- The class is part of the native marked quotient selected by the disc equation. -/
abbrev TopCommonActualInterior (B : IntegralTrineRelativeSecondHomology) :=
  Σ i : {i : Fin 3 // trineDiagonalBasis i = B}, TopCommonConfiguration i.val

def topCommonInteriorHomeomorph (B : IntegralTrineRelativeSecondHomology) :
    TopCommonActualInterior B ≃ₜ TopSelectedInterior B := by
  let e := Equiv.sigmaCongrRight
    (fun i : {i : Fin 3 // trineDiagonalBasis i = B} ↦ (topCommonConfigurationPhaseHomeomorph i.val).toEquiv)
  refine ⟨e, ?_, ?_⟩
  · apply continuous_sigma
    intro i
    exact (continuous_sigmaMk (i := i)).comp (topCommonConfigurationPhaseHomeomorph i.val).continuous
  · apply continuous_sigma
    intro i
    exact (continuous_sigmaMk (i := i)).comp (topCommonConfigurationPhaseHomeomorph i.val).symm.continuous

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
