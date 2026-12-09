module

public import JainFirst.PaperFaithful.Pearl2.MorseCupAlignedMinima
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers

/-!
# The actual trine Y-configurations with the common minimum

The fixed two input fields retain the original stable incidences at all
indices. At the minimum both actual input maps are constant, as required
by the geometric unary collision.
-/

public noncomputable section

open Function Filter Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.Cup

open MorseCarriers FirstUnaryMarkCollision

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The actual common-minimum three-field Y carrier in each binary degree. -/
structure AlignedYTree (i j z : Fin 4) where
  node : TrineLevel
  first : ForwardEdge (cupInputField alignedFirst) node (cupInputPoint alignedFirst i)
  second : ForwardEdge (cupInputField alignedSecond) node (cupInputPoint alignedSecond j)
  output : BackwardEdge trineShearMorseField node (trineShearMorsePoint z)

@[expose] def alignRay {d : ProjectiveDiffeomorph} {k : Fin 4} {p : TrineLevel}
    (a : ForwardEdge (cupInputField d) p (cupInputPoint d k)) :
    ForwardEdge (cupInputField (alignInput d)) p (cupInputPoint (alignInput d) k) :=
  HalfTrajectory.ofFlow (cupInputField_adapted (alignInput d)) (Ici_mem_atTop 0)
    (Flow.mem_stableSet.1 ((cupInput_aligned_stable_iff d k p).2
      (Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto (cupInputField_adapted d)
        isPreconnected_Ici a (Ici_mem_atTop 0)))))

@[expose] def toOriginalRay {d : ProjectiveDiffeomorph} {k : Fin 4} {p : TrineLevel}
    (a : ForwardEdge (cupInputField (alignInput d)) p (cupInputPoint (alignInput d) k)) :
    ForwardEdge (cupInputField d) p (cupInputPoint d k) :=
  HalfTrajectory.ofFlow (cupInputField_adapted d) (Ici_mem_atTop 0)
    (Flow.mem_stableSet.1 ((cupInput_aligned_stable_iff d k p).1
      (Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto (cupInputField_adapted (alignInput d))
        isPreconnected_Ici a (Ici_mem_atTop 0)))))

@[expose] def AlignedYTree.toOriginal {i j z : Fin 4} (a : AlignedYTree i j z) : YTree i j z :=
  ⟨a.node, toOriginalRay a.first, toOriginalRay a.second, a.output⟩

@[expose] def AlignedYTree.ofOriginal {i j z : Fin 4} (a : YTree i j z) : AlignedYTree i j z :=
  ⟨a.node, alignRay a.first, alignRay a.second, a.output⟩

private theorem aligned_eq_of_node {i j z : Fin 4} {a b : AlignedYTree i j z}
    (h : a.node = b.node) : a = b := by
  obtain ⟨p, ai, aj, az⟩ := a
  obtain ⟨q, bi, bj, bz⟩ := b
  change p = q at h
  subst q
  rw [HalfTrajectory.eq_of_same_node (cupInputField_adapted _) isPreconnected_Ici ai bi,
    HalfTrajectory.eq_of_same_node (cupInputField_adapted _) isPreconnected_Ici aj bj,
    HalfTrajectory.eq_of_same_node trineShearMorseField_adapted isPreconnected_Iic az bz]

private theorem original_eq_of_node {i j z : Fin 4} {a b : YTree i j z}
    (h : a.node = b.node) : a = b := by
  apply (yTreeEquivFlowFibre i j z).injective
  exact Subtype.ext (congrArg trineShearCoordinates h)

/-- Every geometric Y-carrier retains exactly the original node fibre,
using the literal half-trajectories of the aligned input fields. -/
def alignedYTreeEquivFlowFibre (i j z : Fin 4) : AlignedYTree i j z ≃ FlowFibre i j z :=
  (show AlignedYTree i j z ≃ YTree i j z from
    ⟨AlignedYTree.toOriginal, AlignedYTree.ofOriginal,
      fun _ ↦ aligned_eq_of_node rfl, fun _ ↦ original_eq_of_node rfl⟩).trans (yTreeEquivFlowFibre i j z)

theorem card_alignedYTree (i j z : Fin 4) (h : i.val + j.val = z.val) :
    Nat.card (AlignedYTree i j z) = 1 :=
  (Nat.card_congr (alignedYTreeEquivFlowFibre i j z)).trans (card_flowFibre i j z h)

local notation "p₀" => trineShearMorsePoint (0 : Fin 4)

/-- The genuine minimum binary Y-configuration in the same aligned models used
at every degree. Its inserted ray and its external ray both stay at the minimum. -/
def alignedMinimumY : AlignedYTree 0 0 0 where
  node := p₀
  first := HalfTrajectory.ofFlow (cupInputField_adapted alignedFirst) (Ici_mem_atTop 0) (by
    rw [alignedInput_minima.1]
    exact tendsto_const_nhds.congr (fun t ↦ (alignedInput_flow_minimum _ alignedFirst_fixes_minimum t).symm))
  second := HalfTrajectory.ofFlow (cupInputField_adapted alignedSecond) (Ici_mem_atTop 0) (by
    rw [alignedInput_minima.2]
    exact tendsto_const_nhds.congr (fun t ↦ (alignedInput_flow_minimum _ alignedSecond_fixes_minimum t).symm))
  output := MinimumY.minimum.output

/-- The physical maps at the minimum are exactly the same external and
inserted rays as in the checked stable collision geometry. -/
theorem alignedMinimumY_rays :
    alignedMinimumY.first.curve = (MinimumY.minimum.input 0).curve ∧
      alignedMinimumY.second.curve = (MinimumY.minimum.input 1).curve ∧
      alignedMinimumY.output.curve = MinimumY.minimum.output.curve := by
  refine ⟨?_, ?_, rfl⟩
  · funext t
    change (cupInputField_adapted alignedFirst).flow t.val p₀ = trineShearMorseField_adapted.flow t.val p₀
    rw [alignedInput_flow_minimum _ alignedFirst_fixes_minimum, flow_minimum]
  · funext t
    change (cupInputField_adapted alignedSecond).flow t.val p₀ = trineShearMorseField_adapted.flow t.val p₀
    rw [alignedInput_flow_minimum _ alignedSecond_fixes_minimum, flow_minimum]

theorem alignedMinimumY_centerDisc :
    EqOn alignedMinimumY.toOriginal.centerDisc.val MinimumY.minimum.centerDisc.val closedDisc :=
  fun _ _ ↦ rfl

end JainFirst.PaperFaithful.Pearl2.Cup
