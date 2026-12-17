module

public import JainFirst.Pairwise.NativeCylindricalTraceHomology
public import JainFirst.Pairwise.RelativeHomologySurjection

/-!
# Relative classes of the actual cylindrical trace

The pair maps use the literal inclusion of the complete cylindrical trace
and its literal incoming torus in the same native ambient manifold. The
proved first-homology surjection therefore gives a surjection on integral
relative second homology, with no geometric realization hypothesis.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace AlgebraicTopology CategoryTheory
open scoped ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

set_option backward.isDefEq.respectTransparency false

local notation "M" => (ℂ × (UnitSphere × UnitSphere))
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The literal incoming torus is embedded in the complete trace. -/
theorem traceIncomingCylindricalTorusMap_isEmbedding {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    IsEmbedding (traceIncomingCylindricalTorusMap hR hsmall hq) := by
  apply ((traceIncomingCylindricalTorusMap hR hsmall hq).continuous.isClosedEmbedding ?_).isEmbedding
  intro p r h
  have he := congrArg (fun x : cylindricalTrace hR ↦ x.val.2) h
  change nativeCircleBundle (surgeryEquator p.1, p.2) =
    nativeCircleBundle (surgeryEquator r.1, r.2) at he
  have hf := nativeCircleBundle_isEmbedding.injective he
  apply Prod.ext
  · exact congrArg (fun a : (heightDomain × Circle) × Circle ↦ a.1.2) hf
  · exact congrArg (fun a : (heightDomain × Circle) × Circle ↦ a.2) hf

/-- The ambient incoming embedding at the specified actual planar parameter. -/
def traceIncomingCylindricalTorusAmbient {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) : C(Circle × Circle, M) :=
  (ContinuousMap.subtypeVal (cylindricalTrace hR)).comp
    (traceIncomingCylindricalTorusMap hR hsmall hq)

theorem traceIncomingCylindricalTorusAmbient_isEmbedding {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    IsEmbedding (traceIncomingCylindricalTorusAmbient hR hsmall hq) :=
  IsEmbedding.subtypeVal.comp (traceIncomingCylindricalTorusMap_isEmbedding hR hsmall hq)

/-- The complete native ambient pair. -/
abbrev cylindricalTracePair {R : ℝ} (hR : 0 < R) : TopPair.{0} :=
  TopPair.of (TopCat.ofHom (ContinuousMap.subtypeVal (cylindricalTrace hR)))
    IsEmbedding.subtypeVal

/-- The ambient pair with the actual incoming torus, using its constructed embedding. -/
abbrev cylindricalTraceIncomingPair {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) : TopPair.{0} :=
  TopPair.of (TopCat.ofHom (traceIncomingCylindricalTorusAmbient hR hsmall hq))
    (traceIncomingCylindricalTorusAmbient_isEmbedding hR hsmall hq)

/-- Identity in the ambient space and the literal torus inclusion on the boundary. -/
def cylindricalTraceIncomingPairMap {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    cylindricalTraceIncomingPair hR hsmall hq ⟶ cylindricalTracePair hR :=
  TopPair.ofHom (𝟙 (TopCat.of M))
    (TopCat.ofHom (traceIncomingCylindricalTorusMap hR hsmall hq)) (by ext; rfl)

/-- Every relative second-homology class of the complete proper Lagrangian
trace comes from the actual incoming torus pair. -/
theorem cylindricalTraceIncomingPairMap_homologyTwo_surjective {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    Function.Surjective (TopPair.singularHomologyMap
      (cylindricalTraceIncomingPairMap hR hsmall hq) Zₘ 2) := by
  have : IsIso (TopPair.Hom.fst (cylindricalTraceIncomingPairMap hR hsmall hq)) := by
    change IsIso (𝟙 (TopCat.of M))
    infer_instance
  exact RelativeHomologySurjection.relativeSucc_surjective_of_ambientIso
    (cylindricalTraceIncomingPairMap hR hsmall hq) 1
    (traceIncomingCylindricalTorusMap_homologyOne_surjective hR hsmall hq)

/-- Relative characters on this exact ambient pair are determined by their
incoming restrictions. This is independent of any choice of smooth atlas. -/
theorem cylindricalTraceCharacters_ext {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) {B : Type*} [AddMonoid B]
    (f g : ↥((cylindricalTracePair hR).singularHomology Zₘ 2) →+ B)
    (h : ∀ a : ↥((cylindricalTraceIncomingPair hR hsmall hq).singularHomology Zₘ 2),
      f (TopPair.singularHomologyMap (cylindricalTraceIncomingPairMap hR hsmall hq) Zₘ 2 a) =
        g (TopPair.singularHomologyMap (cylindricalTraceIncomingPairMap hR hsmall hq) Zₘ 2 a)) :
    f = g := by
  ext b
  obtain ⟨a, rfl⟩ := cylindricalTraceIncomingPairMap_homologyTwo_surjective hR hsmall hq b
  exact h a

end JainFirst.Pairwise.GraphTrace
