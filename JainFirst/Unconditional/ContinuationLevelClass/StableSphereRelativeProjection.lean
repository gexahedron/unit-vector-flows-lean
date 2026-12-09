module

public import JainFirst.Floer.StableDiscs

/-! Read the actual stable sphere's summand before crossing the
relative labelled cone. Its original domain map is the same
continuous stereographic map of the same terminal sphere. -/

@[expose] public noncomputable section

open CategoryTheory Complex Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {J : SmoothAlmostComplexStructure I M}

theorem stable_sphere_relClass_is_oriented_unit_projection
    (lo : Set M) (s : HolomorphicSphere J) :
    ((StableDiscComponent.sphere s : StableDiscComponent lo J).relClass) =
      (TopPair.ofSubset (X := TopCat.of M) lo).singularHomologyπ (ModuleCat.of ℤ ℤ) 2
        (ContinuousMap.singularHomologyMap ℤ 2
          ((⟨s.val,s.property.1.continuous⟩ : C(OnePoint ℂ,M)).comp
            (OnePoint.homeomorphSphere.symm : C(UnitSphere,OnePoint ℂ))) orientedSphereClass) :=
  rfl

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.stable_sphere_relClass_is_oriented_unit_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.stable_sphere_relClass_is_oriented_unit_projection
