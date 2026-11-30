module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumInterior
public import JainFirst.NativeInterface.V2.DiscEndpoints
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumInterior
import all JainFirst.NativeInterface.V2.DiscEndpoints
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked

/-!
# The native topology of the actual minimum unary interior

The underlying marked map has the native compact-open map-and-mark
topology. Both complete half-rays also carry their compact-open
topologies. The quotient by the actual source gauges is homeomorphic
to the circle with its two excluded phases.
-/

public noncomputable section

open Complex Filter Function Metric Projectivization Set TauCeti Topology
open JainFirst.Floer JainFirst.NativeInterface.V2
open scoped LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

open FirstUnaryCarrier MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "Φ" => trineShearMorseField_adapted.flow

/-- The complete actual flow path on the prescribed closed ray as a continuous map. -/
def flowPath (s : Set ℝ) : C(TrineLevel, C(s, TrineLevel)) :=
  (⟨fun q : TrineLevel × s ↦ Φ q.2.val q.1, (Φ).cont'.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)⟩ :
    C(TrineLevel × s, TrineLevel)).curry

/-- The actual map, ordered marks and both gradient rays in native observation spaces. -/
@[expose] def MinimumRaw.observation {i : Fin 3} (u : MinimumRaw i) :
    TwoMarkedDisc (trineDiagonalBasis i) × C(Iic (0 : ℝ), TrineLevel) × C(Ici (0 : ℝ), TrineLevel) :=
  ⟨u.disc, flowPath (Iic 0) (markedEval u.disc 0), flowPath (Ici 0) (markedEval u.disc 1)⟩

theorem MinimumRaw.observation_rays {i : Fin 3} (u : MinimumRaw i) :
    ⇑u.observation.2.1 = u.output.curve ∧ ⇑u.observation.2.2 = u.input.curve := by
  constructor
  · funext t
    have h := HalfTrajectory.eqOn_flow trineShearMorseField_adapted isPreconnected_Iic u.output t.property
    change Φ t.val (markedEval u.disc 0) = u.output.curve t
    symm
    simpa only [extendCurve_apply _ _ t.property] using h
  · funext t
    have h := HalfTrajectory.eqOn_flow trineShearMorseField_adapted isPreconnected_Ici u.input t.property
    change Φ t.val (markedEval u.disc 1) = u.input.curve t
    symm
    simpa only [extendCurve_apply _ _ t.property] using h

/-- The topology is induced by the physical map, markings, and compact-open rays. -/
instance minimumRawTopo (i : Fin 3) : TopologicalSpace (MinimumRaw i) :=
  .induced MinimumRaw.observation inferInstance

private theorem markedEval_continuous (i : Fin 3) (j : Fin 2) :
    Continuous (fun u : TwoMarkedDisc (trineDiagonalBasis i) ↦ markedEval u j) := by
  have hObs : Continuous (fun u : TwoMarkedDisc (trineDiagonalBasis i) ↦
      (u.map.val.closedMap, u.mark.toFun)) := continuous_induced_dom
  have hmark : Continuous (fun u : TwoMarkedDisc (trineDiagonalBasis i) ↦ u.mark j) :=
    (continuous_apply j).comp hObs.snd
  have hp : Continuous (fun u : TwoMarkedDisc (trineDiagonalBasis i) ↦
      (⟨(u.mark j : ℂ), sphere_subset_closedBall (u.mark j).property⟩ : closedDisc)) :=
    (continuous_subtype_val.comp hmark).subtype_mk _
  apply continuous_induced_rng.2
  exact continuous_eval.comp (hObs.fst.prodMk hp)

private theorem raw_disc_continuous (i : Fin 3) : Continuous (MinimumRaw.disc (i := i)) :=
  (continuous_induced_dom : Continuous (MinimumRaw.observation (i := i))).fst

private theorem phaseDisc_continuous (i : Fin 3) :
    Continuous (fun w : MinimumPhase ↦ phaseDisc i w.val w.property.1) := by
  have hm : Continuous (fun w : MinimumPhase ↦ (phaseDisc i w.val w.property.1).mark.toFun) := by
    apply continuous_pi
    intro j
    fin_cases j
    · change Continuous (fun _ : MinimumPhase ↦ triangleFirstMark)
      exact continuous_const
    · change Continuous (fun w : MinimumPhase ↦ (secondMark w.val w.property.1).val)
      exact continuous_subtype_val
  have hmap : Continuous (fun w : MinimumPhase ↦ (phaseDisc i w.val w.property.1).map.val.closedMap) := by
    change Continuous (fun _ : MinimumPhase ↦ (triangleNormalizedDisc i Incidence.axialBasePoint).map.val.closedMap)
    exact continuous_const
  exact continuous_induced_rng.2 (hmap.prodMk hm)

private theorem fromPhase_continuous (i : Fin 3) : Continuous (fromPhase i) := by
  apply continuous_induced_rng.2
  have hd := phaseDisc_continuous i
  exact hd.prodMk (((flowPath (Iic 0)).continuous.comp ((markedEval_continuous i 0).comp hd)).prodMk
    ((flowPath (Ici 0)).continuous.comp ((markedEval_continuous i 1).comp hd)))

private theorem axialBoundary_injective (i : Fin 3) : Injective (Incidence.axialBoundary i) := by
  intro a b h
  have hr := congrArg (fun x ↦ projector (projectiveTrineHomeomorph.symm x) 0 0) h
  rw [(Incidence.axialBoundary_projector_coordinates i a).1,
    (Incidence.axialBoundary_projector_coordinates i b).1] at hr
  have hi := congrArg (fun x ↦ projector (projectiveTrineHomeomorph.symm x) 0 3) h
  rw [(Incidence.axialBoundary_projector_normal_entries i a).1,
    (Incidence.axialBoundary_projector_normal_entries i b).1] at hi
  apply Subtype.ext
  apply Complex.ext
  · linarith
  · fin_cases i <;> simp at hi <;> linarith

private def minimumEval (i : Fin 3) : MinimumFibre i → TrineLevel :=
  Quotient.lift (fun u ↦ markedEval u.disc 1)
    (fun _ _ h ↦ Raw.eval_eq_of_reparametrized h 1)

private theorem minimumEval_continuous (i : Fin 3) : Continuous (minimumEval i) :=
  continuous_quot_lift _ ((markedEval_continuous i 1).comp (raw_disc_continuous i))

private theorem phaseEquiv_continuous (i : Fin 3) : Continuous (minimumFibreEquivPhase i) := by
  apply continuous_induced_rng.2
  have hcomp : (fun a : MinimumFibre i ↦ Incidence.axialBoundary i
      ((minimumFibreEquivPhase i) a).val) = minimumEval i := by
    funext a
    refine Quotient.inductionOn a ?_
    intro u
    exact (Incidence.triangleTwoMarked_secondEvaluation_eq_axial i u.markedOrbit).symm
  have he := (continuous_axialBoundary i).isClosedEmbedding (axialBoundary_injective i)
  apply he.isEmbedding.isInducing.continuous_iff.2
  change Continuous (fun a : MinimumFibre i ↦ Incidence.axialBoundary i
    ((minimumFibreEquivPhase i) a).val)
  rw [hcomp]
  exact minimumEval_continuous i

/-- The actual map-and-ray quotient is homeomorphic to the two open phase arcs. -/
def minimumFibreHomeomorphPhase (i : Fin 3) : MinimumFibre i ≃ₜ MinimumPhase where
  toEquiv := minimumFibreEquivPhase i
  continuous_toFun := phaseEquiv_continuous i
  continuous_invFun := by
    change Continuous ((minimumFibreEquivPhase i).symm : MinimumPhase → MinimumFibre i)
    rw [show (((minimumFibreEquivPhase i).symm : MinimumPhase → MinimumFibre i)) =
      (fun w ↦ Quotient.mk _ (fromPhase i w)) from funext (minimumFibreEquivPhase_symm_apply i)]
    exact continuous_quot_mk.comp (fromPhase_continuous i)

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
