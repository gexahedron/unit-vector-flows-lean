module

public import JainFirst.Pairwise.NativeCylindricalTraceArea
public import JainFirst.Pairwise.NativeCylindricalTraceMaslovCore
public import JainFirst.LineSectionPairHomotopy
import all JainFirst.Pairwise.NativeCylindricalTraceMaslovCore

/-!
# Relative naturality of the geometric trace determinant character

The determinant winding is intrinsic to the trace tangent rays. Its incoming
restriction and the actual area character use the same literal pair map.
-/

public noncomputable section

open Bundle Set Topology TopologicalSpace TauCeti CategoryTheory
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "X₃" => (ℂ × (UnitSphere × UnitSphere))
local notation "Iₘ" => ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The character does not depend on the extension of a section in the actual
positive tangent determinant rays. -/
theorem cylindricalTraceRelativeMaslov_eq_of_determinantRays {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8)
    (s : cylindricalTracePair hR ⟶ thomPair ℂ (cylindricalTraceDeterminantSquareCore hR).Fiber)
    (hproj : ∀ p : X₃, (TopPair.Hom.fst s p).proj = p)
    (hray : ∀ x : cylindricalTrace hR, (TopPair.Hom.fst s x.val).2 ∈
      determinantSquareRay cylindricalTraceDeterminantReference
        (cylindricalTraceComplexTangentPlane_isRealForm hR hsmall x)) :
    complexLineSectionWinding s = cylindricalTraceRelativeMaslov hR hsmall := by
  unfold cylindricalTraceRelativeMaslov
  let P := cylindricalTracePair hR
  let g : C(P.fst, P.fst) := ContinuousMap.id _
  exact complexLineSectionWinding_pair_eq_of_determinantRays (P := P)
    (cylindricalTraceDeterminantSquareCore hR) g s
    (cylindricalTraceDeterminantSquareSection hR hsmall) (fun p ↦ hproj p)
    (fun p ↦ cylindricalTraceDeterminantSquareSection_proj hR hsmall p)
    cylindricalTraceDeterminantReference
    (cylindricalTraceComplexTangentPlane hR hsmall)
    (cylindricalTraceComplexTangentPlane_isRealForm hR hsmall) hray
    (cylindricalTraceDeterminantSquareSection_ray hR hsmall)

/-- The restriction of the trace tangent determinant character to its literal incoming torus. -/
def cylindricalTraceIncomingMaslov {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) :
    (cylindricalTraceIncomingPair hR hsmall hq).singularHomology Zₘ 2 ⟶ Zₘ :=
  complexLineSectionWinding (cylindricalTraceIncomingPairMap hR hsmall hq ≫
    cylindricalTraceDeterminantSquareSection hR hsmall)

/-- Restricting the actual squared-determinant section is natural on relative
homology, on the very same incoming pair used for the symplectic area. -/
theorem cylindricalTraceRelativeMaslov_incoming {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    TopPair.singularHomologyMap (cylindricalTraceIncomingPairMap hR hsmall hq) Zₘ 2 ≫
      cylindricalTraceRelativeMaslov hR hsmall =
        cylindricalTraceIncomingMaslov hR hsmall hq := by
  unfold cylindricalTraceRelativeMaslov cylindricalTraceIncomingMaslov
  exact complexLineSectionWinding_comp (cylindricalTraceDeterminantSquareSection hR hsmall)
    (cylindricalTraceIncomingPairMap hR hsmall hq)

/-- Every actual trace disc has one incoming representative preserving both
its integral tangent-determinant winding and its geometric symplectic area. -/
theorem cylindricalTraceDisc_exists_incoming_area_maslov {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q)
    (u : Floer.Disc Iₘ (cylindricalTrace hR)) :
    ∃ a : ↥((cylindricalTraceIncomingPair hR hsmall hq).singularHomology Zₘ 2),
      TopPair.singularHomologyMap (cylindricalTraceIncomingPairMap hR hsmall hq) Zₘ 2 a = u.relClass ∧
      u.area nativeLiftedCollarForm = cylindricalTraceIncomingRelativeArea hR hsmall hq a ∧
      cylindricalTraceRelativeMaslov hR hsmall u.relClass =
        cylindricalTraceIncomingMaslov hR hsmall hq a := by
  obtain ⟨a, ha, harea⟩ := cylindricalTraceDisc_exists_incoming_class hR hsmall hq u
  refine ⟨a, ha, harea, ?_⟩
  rw [← ha, ← ModuleCat.comp_apply, cylindricalTraceRelativeMaslov_incoming]

end JainFirst.Pairwise.GraphTrace
