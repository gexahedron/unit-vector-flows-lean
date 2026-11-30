module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumNative
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumTopology
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumTopology

/-! Transport of the physical minimum interior, with either topology built from its own rays. -/

public noncomputable section

open Filter Function Set TauCeti Topology
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryCarrier FirstUnaryMorseBoundary MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000

private def toLegacy {i : Fin 3} (a : Raw 0 0 i) : MinimumRaw i where
  disc := a.disc
  output := HalfTrajectory.ofFlow trineShearMorseField_adapted (Iic_mem_atBot 0)
    (Flow.mem_unstableSet.1 ((trineAdaptive_same_unstable 0 _).1 (Flow.mem_unstableSet.2
      (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted isPreconnected_Iic a.output (Iic_mem_atBot 0)))))
  input := HalfTrajectory.ofFlow trineShearMorseField_adapted (Ici_mem_atTop 0)
    (Flow.mem_stableSet.1 ((trineAdaptive_same_stable 0 _).1 (Flow.mem_stableSet.2
      (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted isPreconnected_Ici a.input (Ici_mem_atTop 0)))))

private def fromLegacy {i : Fin 3} (a : MinimumRaw i) : Raw 0 0 i where
  disc := a.disc
  output := HalfTrajectory.ofFlow trineAdaptiveField_adapted (Iic_mem_atBot 0)
    (Flow.mem_unstableSet.1 ((trineAdaptive_same_unstable 0 _).2 (Flow.mem_unstableSet.2
      (HalfTrajectory.flow_tendsto trineShearMorseField_adapted isPreconnected_Iic a.output (Iic_mem_atBot 0)))))
  input := HalfTrajectory.ofFlow trineAdaptiveField_adapted (Ici_mem_atTop 0)
    (Flow.mem_stableSet.1 ((trineAdaptive_same_stable 0 _).2 (Flow.mem_stableSet.2
      (HalfTrajectory.flow_tendsto trineShearMorseField_adapted isPreconnected_Ici a.input (Ici_mem_atTop 0)))))

private theorem equal_of_disc {i : Fin 3} (a b : Raw 0 0 i) (h : a.disc = b.disc) : a = b := by
  obtain ⟨u, ao, ai⟩ := a
  obtain ⟨v, bo, bi⟩ := b
  change u = v at h
  subst v
  rw [HalfTrajectory.eq_of_same_node trineAdaptiveField_adapted isPreconnected_Iic ao bo,
    HalfTrajectory.eq_of_same_node trineAdaptiveField_adapted isPreconnected_Ici ai bi]

private theorem legacy_equal_of_disc {i : Fin 3} (a b : MinimumRaw i) (h : a.disc = b.disc) : a = b := by
  obtain ⟨u, ao, ai⟩ := a
  obtain ⟨v, bo, bi⟩ := b
  change u = v at h
  subst v
  rw [HalfTrajectory.eq_of_same_node trineShearMorseField_adapted isPreconnected_Iic ao bo,
    HalfTrajectory.eq_of_same_node trineShearMorseField_adapted isPreconnected_Ici ai bi]

/-- Both directions retain the literal marked map and rebuild each actual ray. -/
def rawEquivMinimum (i : Fin 3) : Raw 0 0 i ≃ MinimumRaw i :=
  ⟨toLegacy, fromLegacy, fun _ ↦ equal_of_disc _ _ rfl, fun _ ↦ legacy_equal_of_disc _ _ rfl⟩

def rawObservation {i : Fin 3} (a : Raw 0 0 i) :
    TwoMarkedDisc (trineDiagonalBasis i) × C(Iic (0 : ℝ), TrineLevel) × C(Ici (0 : ℝ), TrineLevel) :=
  ⟨a.disc, adaptiveRay (Iic 0) (markedEval a.disc 0), adaptiveRay (Ici 0) (markedEval a.disc 1)⟩

theorem rawObservation_rays {i : Fin 3} (a : Raw 0 0 i) :
    ⇑(rawObservation a).2.1 = a.output.curve ∧ ⇑(rawObservation a).2.2 = a.input.curve := by
  constructor
  · funext t
    have h := HalfTrajectory.eqOn_flow trineAdaptiveField_adapted isPreconnected_Iic a.output t.property
    change trineAdaptiveField_adapted.flow t.val (markedEval a.disc 0) = a.output.curve t
    symm
    simpa only [extendCurve_apply _ _ t.property] using h
  · funext t
    have h := HalfTrajectory.eqOn_flow trineAdaptiveField_adapted isPreconnected_Ici a.input t.property
    change trineAdaptiveField_adapted.flow t.val (markedEval a.disc 1) = a.input.curve t
    symm
    simpa only [extendCurve_apply _ _ t.property] using h

instance rawMinimumTopology (i : Fin 3) : TopologicalSpace (Raw 0 0 i) :=
  .induced rawObservation inferInstance

private theorem new_disc_continuous (i : Fin 3) : Continuous (Raw.disc (i := 0) (k := 0) (j := i)) :=
  (continuous_induced_dom : Continuous (rawObservation (i := i))).fst

/-- The genuine minimum interior topology is preserved, including the
compact-open topology of both actual rays in each chosen field. -/
def rawHomeomorphMinimum (i : Fin 3) : Raw 0 0 i ≃ₜ MinimumRaw i where
  toEquiv := rawEquivMinimum i
  continuous_toFun := by
    apply continuous_induced_rng.2
    have hd := new_disc_continuous i
    exact hd.prodMk (((flowPath (Iic 0)).continuous.comp ((markedEval_continuous i 0).comp hd)).prodMk
      ((flowPath (Ici 0)).continuous.comp ((markedEval_continuous i 1).comp hd)))
  continuous_invFun := by
    apply continuous_induced_rng.2
    have hd := raw_disc_continuous i
    exact hd.prodMk (((adaptiveRay (Iic 0)).continuous.comp ((markedEval_continuous i 0).comp hd)).prodMk
      ((adaptiveRay (Ici 0)).continuous.comp ((markedEval_continuous i 1).comp hd)))

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
