module

public import JainFirst.Floer.GraphStageDiscActiveMarkedPhase
public import JainFirst.Floer.RoundDiscProductEquatorNativeFredholm
import all JainFirst.Floer.GraphStageDiscActiveMarkedScalar
import all JainFirst.Floer.GraphStageDiscActiveMarkedReturn
import all JainFirst.Floer.GraphStageDiscActiveMarkedGeometry
import all JainFirst.Floer.GraphStageDiscActiveMarkedPhase
import all JainFirst.Floer.RoundDiscProductEquatorNativeFredholm
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.RoundDiscProductEquatorRealChart

/-! The original active native zero and its original constant companion
chart the original one-edge conformal quotient, with literal physical
recovery of both sphere coordinates in the prescribed dart order. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "Wₘ" => RoundTorusMovingHemisphereDiscNativeGraph (q := q)
local notation "W꜀" => RoundDiscEquatorNativeGraph (q := q)
local notation "D꜀" => roundDiscEquatorNativeResidual (q := q)
local notation "Z" => GraphStageActiveHemisphereZero
local notation "z₀" => graphStageActiveHemisphereZeroOrigin
local notation "E꜀" => roundDiscEquatorNativeKernelEquiv

/-- The two factor maps in the unchanged original dart order. -/
def graphStageActivePairMap (hq : 2 < q) (b k : Bool) (a₀ a₁ : Circle)
    (x : Wₘ) (y : W꜀) (z : ℂ) : UnitSphere × UnitSphere :=
  if b then (roundDiscEquatorNativeMap hq a₀ y z, graphStageActiveHemisphereMap hq k a₁ x z)
  else (graphStageActiveHemisphereMap hq k a₀ x z, roundDiscEquatorNativeMap hq a₁ y z)

/-- A real kernel coordinate reads the exact original physical constant
equator map on the whole closed source disc. -/
theorem graphStageActiveConstantKernel_map (hq : 2 < q) (a : Circle)
    (y : (D꜀).ker) (z : ℂ) (hz : z ∈ closedDisc) :
    roundDiscEquatorNativeMap hq a y.val z =
      (roundDiscSphereEquatorPoint (graphStageActiveCirclePhaseChart a (E꜀ hq y))).val := by
  rw [graphStageActiveCirclePhaseChart_apply, roundDiscEquatorCircleCurve_embed,
    roundDiscEquatorNativeMap_apply hq a y.val ⟨z, hz⟩]
  change (roundDiscEquatorCoordinate a).symm
    (roundDiscEquatorModelLinear (roundDiscEquatorNativeValue hq y.val ⟨z, hz⟩)) = _
  rw [roundDiscEquatorNativeKernel_value hq y ⟨z, hz⟩]
  rfl

/-- Parameter order follows the original two darts, even when the right
dart supplies the moving hemisphere. -/
def graphStageActiveParameterOrder (b : Bool) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  if b then Homeomorph.prodComm ℝ ℝ else Homeomorph.refl _

variable {E : Type} [DecidableEq E]

/-- The two original factor zero sets have an actual chart into the
original Unit-edge quotient, with no supplied regularity or recovery
premise. Every chart point uses these same physical factor maps. -/
theorem exists_graphStageActiveFactorZeroChart (hq : 2 < q)
    (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) (p₀ : edgeStage s)
    (a₀ a₁ : Circle)
    (h₀ : (roundDiscSphereEquatorPoint a₀).val = p₀.val (e, false))
    (h₁ : (roundDiscSphereEquatorPoint a₁).val = p₀.val (e, true)) :
    ∃ C : OpenPartialHomeomorph (Z hq × (D꜀).ker)
        (DiscModuli (potentialProductStructure (Dart Unit)) 1
          (graphStageNativeActiveClass s e he b k p₀)),
      (z₀ hq, 0) ∈ C.source ∧
      C (z₀ hq, 0) = Quotient.mk _ (graphStageActiveMarkedReference s e he b k p₀) ∧
      ∀ x ∈ C.source,
        ∃ u : MarkedDisc (potentialProductStructure (Dart Unit)) 1
            (graphStageNativeActiveClass s e he b k p₀),
          u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
          EqOn (fun z ↦ (u.map.val z ((), false), u.map.val z ((), true)))
            (graphStageActivePairMap hq b k a₀ a₁ x.1.val.val x.2.val) closedDisc ∧
          C x = Quotient.mk _ u := by
  obtain ⟨c, hc₀, hcz, hret⟩ := exists_graphStageActiveHemisphereReturnChart hq
  let R := graphStageActiveParameterOrder b
  let P := graphStageActivePairQuotientPhaseChart s e he b k p₀ a₀ a₁
  let K := c.prod (E꜀ hq).toHomeomorph.toOpenPartialHomeomorph
  let C := K.trans (R.toOpenPartialHomeomorph.trans P)
  have hPsrc : P.source = univ := graphStageActivePairQuotientPhaseChart_source s e he b k p₀ a₀ a₁
  have hC₀ : (z₀ hq, 0) ∈ C.source := by
    refine ⟨⟨hc₀, trivial⟩, ⟨trivial, ?_⟩⟩
    rw [hPsrc]
    exact mem_univ _
  have hR₀ : R 0 = 0 := by cases b <;> rfl
  refine ⟨C, hC₀, ?_, ?_⟩
  · change P (R (c (z₀ hq), E꜀ hq 0)) = _
    rw [hcz, (E꜀ hq).map_zero]
    change P (R 0) = _
    rw [hR₀]
    exact graphStageActivePairQuotientPhaseChart_zero s e he b k p₀ a₀ a₁ h₀ h₁
  · intro x hx
    have hxc : x.1 ∈ c.source := hx.1.1
    let r : ℝ × ℝ := R (c x.1, E꜀ hq x.2)
    let v := graphStageActivePairPhaseChart b k a₀ a₁ r
    let u := graphStageActivePhaseReference s e he b k p₀ v
    have hraw : x.1.val.val = roundTorusMovingHemisphereDiscNativeReturn hq (2 * c x.1) :=
      (hret x.1 hxc).2
    refine ⟨u, graphStageActivePhaseReference_mark s e he b k p₀ v, ?_,
      graphStageActivePairQuotientPhaseChart_apply s e he b k p₀ a₀ a₁ r⟩
    intro z hz
    cases b
    · change (u.map.val z ((), false), u.map.val z ((), true)) =
        (graphStageActiveHemisphereMap hq k a₀ x.1.val.val z,
          roundDiscEquatorNativeMap hq a₁ x.2.val z)
      apply Prod.ext
      · change (graphStageActivePhaseReference s e he false k p₀ v).map.val z ((), false) = _
        rw [graphStageActivePhaseReference_coordinate]
        simp only [v, r, R, graphStageActiveParameterOrder, graphStageActivePairPhaseChart,
          Bool.false_eq_true, ite_false, ite_true, Homeomorph.refl_apply,
          OpenPartialHomeomorph.prod_apply] 
        rw [hraw]
        exact (graphStageActiveHemisphereReturn_standard hq k a₀ (c x.1) z hz).symm
      · change (graphStageActivePhaseReference s e he false k p₀ v).map.val z ((), true) = _
        rw [graphStageActivePhaseReference_coordinate]
        simp only [v, r, R, graphStageActiveParameterOrder, graphStageActivePairPhaseChart,
          Bool.false_eq_true, Bool.true_eq_false, ite_false, Homeomorph.refl_apply,
          OpenPartialHomeomorph.prod_apply]
        exact (graphStageActiveConstantKernel_map hq a₁ x.2 z hz).symm
    · change (u.map.val z ((), false), u.map.val z ((), true)) =
        (roundDiscEquatorNativeMap hq a₀ x.2.val z,
          graphStageActiveHemisphereMap hq k a₁ x.1.val.val z)
      apply Prod.ext
      · change (graphStageActivePhaseReference s e he true k p₀ v).map.val z ((), false) = _
        rw [graphStageActivePhaseReference_coordinate]
        simp only [v, r, R, graphStageActiveParameterOrder, graphStageActivePairPhaseChart,
          Bool.false_eq_true, ite_false, ite_true,
          OpenPartialHomeomorph.prod_apply]
        exact (graphStageActiveConstantKernel_map hq a₀ x.2 z hz).symm
      · change (graphStageActivePhaseReference s e he true k p₀ v).map.val z ((), true) = _
        rw [graphStageActivePhaseReference_coordinate]
        simp only [v, r, R, graphStageActiveParameterOrder, graphStageActivePairPhaseChart,
          ite_true, OpenPartialHomeomorph.prod_apply]
        rw [hraw]
        exact (graphStageActiveHemisphereReturn_standard hq k a₁ (c x.1) z hz).symm

end JainFirst.NativeInterface.V2
