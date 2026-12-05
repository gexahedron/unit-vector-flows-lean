module

public import JainFirst.Floer.GraphStageDiscNativeMarked
public import JainFirst.Floer.GraphStageDiscActiveMarkedReturn
public import JainFirst.Floer.RoundDiscProductEquatorLiftedChart
public import JainFirst.Floer.GraphCliffordDiscTube
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import all JainFirst.Floer.GraphStageDiscNativeMarkedGeometry
import all JainFirst.Floer.GraphStageDiscNativeMarked
import all JainFirst.Floer.GraphStageDiscTube
import all JainFirst.Floer.GraphCliffordDiscTube
import all JainFirst.Floer.RoundDiscProductConstantEquator
import all JainFirst.Floer.RoundDiscProductEquatorRealChart
import all JainFirst.Floer.RoundDiscProductEquatorLiftedChart

/-! Literal phase coordinates and physical return maps for the original
active two-sphere edge, for both darts and both hemispheres. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

/-- The literal original equator parametrization, with its native
subspace topology. -/
def graphStageActiveCircleHomeomorph : Circle ≃ₜ roundDiscSphereEquator := by
  have hi : Injective roundDiscSphereEquatorPoint := by
    intro a b h
    apply Subtype.ext
    apply OnePoint.coe_injective
    exact TiltedTorus.sphereCoordinates.injective (congrArg Subtype.val h)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective roundDiscSphereEquatorPoint
      ⟨hi, surjective_roundDiscSphereEquatorPoint⟩)
    continuous_roundDiscSphereEquatorPoint

def graphStageActiveCirclePhaseChart (a : Circle) : OpenPartialHomeomorph ℝ Circle :=
  (roundDiscEquatorRealChart a).trans graphStageActiveCircleHomeomorph.symm.toOpenPartialHomeomorph

theorem graphStageActiveCirclePhaseChart_apply (a : Circle) (r : ℝ) :
    graphStageActiveCirclePhaseChart a r = roundDiscEquatorCircleCurve a r := by
  let e := graphStageActiveCircleHomeomorph
  apply e.injective
  change e (e.symm (roundDiscEquatorRealChart a r)) = _
  rw [e.apply_symm_apply]
  apply Subtype.ext
  exact (roundDiscEquatorCircleCurve_embed a r).symm

theorem graphStageActiveCirclePhaseChart_source (a : Circle) :
    (graphStageActiveCirclePhaseChart a).source = univ := by
  simp [graphStageActiveCirclePhaseChart, roundDiscEquatorRealChart]

/-- The upper hemisphere uses precisely inverse phase after the original
reciprocal target rotation; the source itself is unchanged. -/
def graphStageActiveHemispherePhaseChart (k : Bool) (a : Circle) :
    OpenPartialHomeomorph ℝ Circle :=
  if k then (graphStageActiveCirclePhaseChart a⁻¹).trans
    (Homeomorph.inv Circle).toOpenPartialHomeomorph
  else graphStageActiveCirclePhaseChart a

theorem graphStageActiveHemispherePhaseChart_apply (k : Bool) (a : Circle) (r : ℝ) :
    graphStageActiveHemispherePhaseChart k a r =
      if k then (roundDiscEquatorCircleCurve a⁻¹ r)⁻¹ else roundDiscEquatorCircleCurve a r := by
  cases k <;> simp [graphStageActiveHemispherePhaseChart, graphStageActiveCirclePhaseChart_apply]

theorem graphStageActiveHemispherePhaseChart_source (k : Bool) (a : Circle) :
    (graphStageActiveHemispherePhaseChart k a).source = univ := by
  cases k <;> simp [graphStageActiveHemispherePhaseChart, graphStageActiveCirclePhaseChart_source]

theorem graphStageActiveHemispherePhaseChart_zero (k : Bool) (a : Circle) :
    graphStageActiveHemispherePhaseChart k a 0 = a := by
  rw [graphStageActiveHemispherePhaseChart_apply]
  cases k <;> simp

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The original native hemisphere map in either original target phase. -/
def graphStageActiveHemisphereMap (hq : 2 < q) (k : Bool) (a : Circle)
    (x : RoundTorusMovingHemisphereDiscNativeGraph (q := q)) (z : ℂ) : UnitSphere :=
  if k then TiltedTorus.sphereRotation roundTorusMovingHemisphereDiscReciprocalRotation
    (roundTorusMovingHemisphereDiscNativeMap hq a⁻¹ x z)
  else roundTorusMovingHemisphereDiscNativeMap hq a x z

/-- The smooth raw return in either actual hemisphere is exactly the
original standard representative at its own marked boundary phase. -/
theorem graphStageActiveHemisphereReturn_standard (hq : 2 < q) (k : Bool)
    (a : Circle) (r : ℝ) (z : ℂ) (hz : z ∈ closedDisc) :
    (if k then TiltedTorus.sphereRotation roundTorusMovingHemisphereDiscReciprocalRotation
      (roundTorusMovingHemisphereDiscNativeMap hq a⁻¹
        (roundTorusMovingHemisphereDiscNativeReturn hq (2 * r)) z)
    else roundTorusMovingHemisphereDiscNativeMap hq a
      (roundTorusMovingHemisphereDiscNativeReturn hq (2 * r)) z) =
      OnePoint.homeomorphSphere (EquatorDisc.standard k
        (graphCliffordHemispherePhase k (graphStageActiveHemispherePhaseChart k a r)) z) := by
  have h (c : Circle) := roundTorusMovingHemisphereDiscNativeReturn_map hq c (2 * r) hz
  have hs : 2 * r / 2 = r := by ring
  simp only [hs] at h
  rw [graphStageActiveHemispherePhaseChart_apply]
  cases k
  · simp only [Bool.false_eq_true, ite_false, graphCliffordHemispherePhase]
    rw [h]
    exact inner_spherePoint _
  · simp only [ite_true, graphCliffordHemispherePhase, inv_inv]
    rw [h, inner_spherePoint, roundTorusMovingHemisphereDiscReciprocal_poleChart]
    rfl

section Edge

variable {E : Type} [DecidableEq E]

/-- The actual active edge support is the product of its two original
equators, with literal unchanged sphere coordinates. -/
def graphStageActiveEdgeEquatorHomeomorph (s : Finset E) (e : E) (he : e ∉ s) :
    (roundDiscSphereEquator × roundDiscSphereEquator) ≃ₜ graphStageNativeEdgeSupport s e := by
  have hp (p : graphStageNativeEdgeSupport s e) :
      p.val.1 ∈ roundDiscSphereEquator ∧ p.val.2 ∈ roundDiscSphereEquator := by
    simpa only [graphStageNativeEdgeSupport, mem_ofPred_eq, ite_eq_right he] using p.property
  have hw (p : roundDiscSphereEquator × roundDiscSphereEquator) :
      (p.1.val, p.2.val) ∈ graphStageNativeEdgeSupport s e := by
    simpa only [graphStageNativeEdgeSupport, mem_ofPred_eq, ite_eq_right he] using
      And.intro p.1.property p.2.property
  refine {
    toFun := fun p ↦ ⟨(p.1.val, p.2.val), hw p⟩
    invFun := fun p ↦ (⟨p.val.1, (hp p).1⟩, ⟨p.val.2, (hp p).2⟩)
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val).subtype_mk hw
    continuous_invFun := (continuous_subtype_val.fst.subtype_mk _).prodMk
      (continuous_subtype_val.snd.subtype_mk _) }

def graphStageActiveEdgePhaseHomeomorph (s : Finset E) (e : E) (he : e ∉ s) :
    (Circle × Circle) ≃ₜ graphStageNativeEdgeSupport s e :=
  (graphStageActiveCircleHomeomorph.prodCongr graphStageActiveCircleHomeomorph).trans
    (graphStageActiveEdgeEquatorHomeomorph s e he)

theorem graphStageActiveEdgePhaseHomeomorph_val (s : Finset E) (e : E) (he : e ∉ s)
    (a : Circle × Circle) :
    (graphStageActiveEdgePhaseHomeomorph s e he a).val =
      ((roundDiscSphereEquatorPoint a.1).val, (roundDiscSphereEquatorPoint a.2).val) := by rfl

/-- The point in the original one-edge support, with these exact phases. -/
def graphStageActiveEdgePoint (s : Finset E) (e : E) (he : e ∉ s)
    (a : Circle × Circle) : edgeStage (graphStageSingleEdge s e) :=
  (graphStageNativeSingleEdgeBoundaryHomeomorph s e).symm
    (graphStageActiveEdgePhaseHomeomorph s e he a)

theorem graphStageActiveEdgePoint_false (s : Finset E) (e : E) (he : e ∉ s)
    (a : Circle × Circle) :
    (graphStageActiveEdgePoint s e he a).val ((), false) =
      (roundDiscSphereEquatorPoint a.1).val := by rfl

theorem graphStageActiveEdgePoint_true (s : Finset E) (e : E) (he : e ∉ s)
    (a : Circle × Circle) :
    (graphStageActiveEdgePoint s e he a).val ((), true) =
      (roundDiscSphereEquatorPoint a.2).val := by rfl

/-- The graph's original lower pole-chart phase reads exactly the phase
used to construct that same one-edge point. -/
theorem graphStageActiveEdgePoint_phase (s : Finset E) (e : E) (he : e ∉ s)
    (a : Circle × Circle) (b : Bool) :
    graphStageBoundaryPhase (graphStageSingleEdge s e) ()
      (by simp [graphStageSingleEdge, he]) b false (graphStageActiveEdgePoint s e he a) =
      if b then a.2 else a.1 := by
  apply graphStageActiveCircleHomeomorph.injective
  apply Subtype.ext
  have h := graphStageTube_phasePoint (graphStageSingleEdge s e) ()
    (by simp [graphStageSingleEdge, he]) b (graphStageActiveEdgePoint s e he a)
  cases b
  · exact h.trans (graphStageActiveEdgePoint_false s e he a)
  · exact h.trans (graphStageActiveEdgePoint_true s e he a)

end Edge

end JainFirst.NativeInterface.V2
