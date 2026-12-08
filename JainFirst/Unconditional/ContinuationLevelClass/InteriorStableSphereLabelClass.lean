module

public import JainFirst.Unconditional.ContinuationLevelClass.StableSphereRelativeProjection
public import JainFirst.Floer.StripClassCore
public import JainFirst.Unconditional.ContinuationLevelClass.EquatorSphereClassOrientation
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalAbsoluteCone

/-! Oriented class normalization for the same actual stable sphere:
inclusion through the lower relative projection is exactly its usual
absolute integral class, with the existing positive Riemann sphere
generator. This is independent of the continuation extraction stack. -/

@[expose] public noncomputable section

open CategoryTheory Complex Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000


variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {J : SmoothAlmostComplexStructure I M} {lo hi : Set M}

/-- On the genuine native sphere constructor, the lower-relative
projection agrees with taking the absolute class of this precise
physical sphere, with its already established integral orientation. -/
theorem stableSphereLabelledClass_eq_literal_absolute
    (s : HolomorphicSphere J) :
    PolygonClass.disc (X := TopCat.of M) (stripLabels lo hi) false
      ((StableDiscComponent.sphere s : StableDiscComponent lo J).relClass) =
      PolygonClass.absolute (X := TopCat.of M) (stripLabels lo hi)
        (ContinuousMap.singularHomologyMap ℤ 2
          (⟨s.val,s.property.1.continuous⟩ : C(OnePoint ℂ,M)) equatorRiemannSphereClass) := by
  let f : C(OnePoint ℂ,M) := ⟨s.val,s.property.1.continuous⟩
  let t : C(UnitSphere,OnePoint ℂ) := OnePoint.homeomorphSphere.symm
  let z : IntegralSecondHomology M :=
    ContinuousMap.singularHomologyMap ℤ 2 (f.comp t) orientedSphereClass
  have hRel : ((StableDiscComponent.sphere s : StableDiscComponent lo J).relClass) =
      (TopPair.ofSubset (X := TopCat.of M) lo).singularHomologyπ (ModuleCat.of ℤ ℤ) 2 z :=
    stable_sphere_relClass_is_oriented_unit_projection lo s
  have hl : PolygonClass.disc (X := TopCat.of M) (stripLabels lo hi) false
      ((TopPair.ofSubset (X := TopCat.of M) lo).singularHomologyπ (ModuleCat.of ℤ ℤ) 2 z) =
      PolygonClass.absolute (X := TopCat.of M) (stripLabels lo hi) z :=
    ConcreteCategory.congr_hom (original_labelled_absolute_of_relative_projection (ι := Bool) (X := TopCat.of M) (stripLabels lo hi) false) z
  have hF : z = ContinuousMap.singularHomologyMap ℤ 2 f equatorRiemannSphereClass :=
    native_unit_sphere_class_eq_oriented_riemann_sphere_class f
  exact (congrArg (fun a ↦ PolygonClass.disc (X := TopCat.of M) (stripLabels lo hi) false a) hRel).trans
    (hl.trans (congrArg (fun a ↦ PolygonClass.absolute (X := TopCat.of M) (stripLabels lo hi) a) hF))

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.stableSphereLabelledClass_eq_literal_absolute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.stableSphereLabelledClass_eq_literal_absolute
