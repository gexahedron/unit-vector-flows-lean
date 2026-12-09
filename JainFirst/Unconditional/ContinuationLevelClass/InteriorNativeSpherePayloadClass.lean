module

public import JainFirst.Unconditional.ContinuationBubbles.ContinuationBubblePaperClassData
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorStableSphereLabelClass
import all JainFirst.Unconditional.ContinuationBubbles.ContinuationBubblePaperClassData

/-!
# Transfer the supported class to the same actual frozen sphere

The native payload's old, original definition is retained. A genuine
homotopy to that same map identifies the supported cap's ambient class
with the payload's exact two-labelled sphere contribution. There is
no free relative class or geometric representative to choose.
-/

@[expose] public noncomputable section

open CategoryTheory Complex Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {p : ℝ × ℝ} {lo hi : Set M}

/-- On the genuine native sphere constructor, the lower-relative
projection agrees with taking the absolute class of this precise
physical sphere, with its already established integral orientation. -/
theorem nativeFrozenSphereLabelledClass_eq_literal_absolute
    (s : HolomorphicSphere (D.complexStructure.freezeSmooth p))
    (hn : ∃ x y, s.val x ≠ s.val y) (ha : 0 < s.area form) :
    (NativeFrozenBubblePayload.sphere (D := D) (p := p) (lower := lo) (upper := hi) s hn ha :
      NativeFrozenBubblePayload D p lo hi).frozenLabelledClass =
      PolygonClass.absolute (X := TopCat.of M) (stripLabels lo hi)
        (ContinuousMap.singularHomologyMap ℤ 2
          (⟨s.val,s.property.1.continuous⟩ : C(OnePoint ℂ,M)) equatorRiemannSphereClass) := by
  have hRead :
      (NativeFrozenBubblePayload.sphere (D := D) (p := p) (lower := lo) (upper := hi) s hn ha :
        NativeFrozenBubblePayload D p lo hi).frozenLabelledClass =
      PolygonClass.disc (X := TopCat.of M) (stripLabels lo hi) false
        ((StableDiscComponent.sphere s : StableDiscComponent lo
          (D.complexStructure.freezeSmooth p)).relClass) := rfl
  exact hRead.trans (stableSphereLabelledClass_eq_literal_absolute (lo := lo) (hi := hi) s)

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.nativeFrozenSphereLabelledClass_eq_literal_absolute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.nativeFrozenSphereLabelledClass_eq_literal_absolute
