module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionExhaustion
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryGhostCharts
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionExhaustion
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryStableTree
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier

/-!
# The actual stable tree of a minimum unary collision

The two physical component gauges retain the three ghost flags, the
attaching mark of the positive disc, both exterior rays, and the
integral class.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

open FirstUnaryCarrier FirstUnaryBoundaryTree FirstUnaryStableTree
open MorseCarriers TriangleNullaryCarrier

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local notation "p₀" => trineShearMorsePoint (0 : Fin 4)

namespace TwoMarkedStableDisc

/-- The physical root and leaf charts of an actual collided unary tree. -/
structure CollisionNormalForm (U : TwoMarkedStableDisc)
    (output : BackwardEdge trineShearMorseField U.tree.eval p₀)
    (input : ForwardEdge trineShearMorseField U.evalSecond p₀) where
  index : Fin 3
  upper : Bool
  edge : Fin U.tree.nodes
  ghost : TrineDisc
  leaf : TriangleNullaryCarrier.Raw (trineDiagonalBasis index)
  rootGauge : DiscAutomorphism
  leafGauge : DiscAutomorphism
  outputFlag : discBoundary
  inputFlag : discBoundary
  nodeFlag : discBoundary
  root_component : U.tree.component 0 = .disc ghost
  leaf_component : U.tree.component edge.succ = .disc leaf.disc.map
  class_eq : U.tree.relClass = trineDiagonalBasis index
  outputFlag_eq : ((outputFlag : ℂ) : OnePoint ℂ) = U.tree.mark.val
  inputFlag_eq : ((inputFlag : ℂ) : OnePoint ℂ) = U.secondMark.val
  nodeFlag_eq : ((nodeFlag : ℂ) : OnePoint ℂ) = U.tree.flag (.inl edge)
  leafFlag_eq : ((leaf.disc.mark 0 : ℂ) : OnePoint ℂ) = U.tree.flag (.inr edge)
  output_gauge : rootGauge.toFun outputFlag = (collisionRootMark upper 0 : ℂ)
  input_gauge : rootGauge.toFun inputFlag = (collisionRootMark upper (nodeSlot upper).rev.succ : ℂ)
  node_gauge : rootGauge.toFun nodeFlag = (collisionRootMark upper (nodeSlot upper).succ : ℂ)
  leaf_gauge : leafGauge.toFun (leaf.disc.mark 0) = (normalizedRaw index).disc.mark 0
  root_map : EqOn ghost.val (MinimumY.minimum.centerDisc.val ∘ rootGauge.toFun) closedDisc
  leaf_map : EqOn leaf.disc.map.val ((normalizedRaw index).disc.map.val ∘ leafGauge.toFun) closedDisc
  output_curve : output.curve = MinimumY.minimum.output.curve
  input_curve : input.curve = (MinimumY.minimum.input (nodeSlot upper).rev).curve
  node_curve : leaf.output.curve = (normalizedRaw index).output.curve

/-- A native one-node stable limit with both given exterior rays has the
actual ghost and nullary-disc normal form on the physical closed disc. -/
theorem actual_collision_normalForm (U : TwoMarkedStableDisc)
    (hμ : trineRelativeMaslov U.tree.relClass = 2) (hn : U.tree.nodes = 1)
    (hroot : U.tree.markedVertex = 0)
    (output : BackwardEdge trineShearMorseField U.tree.eval p₀)
    (input : ForwardEdge trineShearMorseField U.evalSecond p₀) :
    Nonempty (CollisionNormalForm U output input) := by
  obtain ⟨j, i, r, hleaf, hleafFlag, hcls, hquot⟩ := U.actual_nullary_leaf_of_nodes_one hμ hn hroot output
  obtain ⟨v, _, ghost, _, _, _, hghost, _, hconst, _, hmark, hsecond, _, _⟩ :=
    U.marks_on_ghost_of_nodes_one hμ hn
  have hv : v = 0 := hmark.symm.trans hroot
  have hg : U.tree.component 0 = .disc ghost := hv ▸ hghost
  have hs : U.secondVertex = 0 := hsecond.trans hv
  have hp : U.tree.parent j = 0 := U.parent_eq_root_of_nodes_one hn j
  have hO : U.tree.mark.val ∈ (U.tree.component 0).boundary := hroot ▸ U.tree.mark.property
  have hI : U.secondMark.val ∈ (U.tree.component 0).boundary := hs ▸ U.secondMark.property
  have hN : (U.tree.flag (.inl j) : OnePoint ℂ) ∈ (U.tree.component 0).boundary :=
    hp ▸ (U.tree.boundary_iff j).2
      (U.tree.disc_attaches_at_boundary j (hleaf.symm ▸ boundary_nonempty r.disc.map))
  let a := Tree.boundaryPoint (Tree.boundary_mem_of_disc hg hO)
  let b := Tree.boundaryPoint (Tree.boundary_mem_of_disc hg hI)
  let c := Tree.boundaryPoint (Tree.boundary_mem_of_disc hg hN)
  have ha : ((a : ℂ) : OnePoint ℂ) = U.tree.mark.val :=
    Tree.coe_boundaryPoint _
  have hb : ((b : ℂ) : OnePoint ℂ) = U.secondMark.val :=
    Tree.coe_boundaryPoint _
  have hc : ((c : ℂ) : OnePoint ℂ) = U.tree.flag (.inl j) :=
    Tree.coe_boundaryPoint _
  have hab : a ≠ b := fun h ↦ U.marks_distinct (hroot.trans hs.symm)
    (ha.symm.trans ((congrArg (fun z : discBoundary ↦ ((z : ℂ) : OnePoint ℂ)) h).trans hb))
  have hac : a ≠ c := fun h ↦ U.tree.mark_distinct (.inl j) (hp.trans hroot.symm)
    (hc.symm.trans ((congrArg (fun z : discBoundary ↦ ((z : ℂ) : OnePoint ℂ)) h).symm.trans ha))
  have hbc : b ≠ c := fun h ↦ U.second_distinct_flags (.inl j) (hp.trans hs.symm)
    (hc.symm.trans ((congrArg (fun z : discBoundary ↦ ((z : ℂ) : OnePoint ℂ)) h).symm.trans hb))
  obtain ⟨upper, f, hfa, hfb, hfc⟩ := ghostFlags_to_collision a b c hab hac hbc
  have hr : TriangleNullaryCarrier.Raw.reparametrization _ r (normalizedRaw i) := Quotient.exact hquot
  obtain ⟨hf, hLeafCurve⟩ := (TriangleNullaryCarrier.Raw.reparametrization_iff r (normalizedRaw i)).1 hr
  obtain ⟨g, hMap, hFlag⟩ := hf
  have hEval : U.tree.eval = p₀ := by
    have h := Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
      isPreconnected_Iic output (Iic_mem_atBot 0))
    rw [unstableSet_minimum, mem_singleton_iff] at h
    exact h
  have hOSource : U.tree.mark.val ∈ (U.tree.component 0).source := boundary_subset_source _ hO
  have hGhostMap (q : OnePoint ℂ) (hq : q ∈ (U.tree.component 0).source) :
      (U.tree.component 0).toFun q = (p₀).val := by
    calc
      _ = (U.tree.component 0).toFun U.tree.mark.val :=
        U.constant_component_on_source hg hconst hq hOSource
      _ = U.tree.eval.val := by
        change _ = (U.tree.component U.tree.markedVertex).toFun U.tree.mark.val
        exact congrArg (fun w ↦ (U.tree.component w).toFun U.tree.mark.val) hroot.symm
      _ = _ := congrArg Subtype.val hEval
  have hIEval : U.evalSecond = p₀ := by
    apply Subtype.ext
    change (U.tree.component U.secondVertex).toFun U.secondMark.val = (p₀).val
    calc
      _ = (U.tree.component 0).toFun U.secondMark.val :=
        congrArg (fun w ↦ (U.tree.component w).toFun U.secondMark.val) hs
      _ = _ := hGhostMap U.secondMark.val (boundary_subset_source _ hI)
  refine ⟨⟨i, upper, j, ghost, r, f, g, a, b, c, hg, hleaf, hcls, ha, hb, hc, hleafFlag.symm,
    hfa, hfb, hfc, hFlag 0, ?_, hMap, ?_, ?_, hLeafCurve⟩⟩
  · intro z hz
    change ghost.val z = (p₀).val
    rw [← Tree.toFun_eq_disc hg z]
    apply hGhostMap
    rw [hg]
    exact ⟨z, hz, rfl⟩
  · exact FirstUnaryCarrier.Raw.ray_curve_eq_of_node_eq hEval isPreconnected_Iic output
      MinimumY.minimum.output
  · exact FirstUnaryCarrier.Raw.ray_curve_eq_of_node_eq hIEval isPreconnected_Ici input
      (MinimumY.minimum.input (nodeSlot upper).rev)

end TwoMarkedStableDisc

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
