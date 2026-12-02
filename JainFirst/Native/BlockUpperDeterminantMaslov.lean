module

public import JainFirst.Native.BlockF3Maslov
public import JainFirst.TrineSphereRestriction
import JainFirst.Floer.V3.Cards.NormalizationWinding
import all JainFirst.Native.BlockF3Maslov
import all JainFirst.Native.BlockGDiscCoordinates

/-!
# Determining the upper integral Maslov evaluation from the lower one

The two boundary labels of the native block strip share the same absolute
classes. Twice any trine relative class comes from the ambient product,
so an integer-valued homomorphism on the closed labelled classes is
determined on the upper discs by its values on the lower discs.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Native.Slice.Block JainFirst.TiltedTorus

namespace JainFirst.Native.BlockG

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "SphereBlock" => (Fin 3 → UnitSphere)
local notation "BlockSpace" => TopCat.of SphereBlock
local notation "Labels" t => stripLabels (vertexTorus t) trine

/-- Twice a native trine disc class is the image of an absolute class in the
same indexed sphere product. Regrouping the spheres uses the actual pair map
underlying the integral triangle equivalence. -/
theorem nativeTrine_double_lifts (B : DiscClass (M := SphereBlock) trine) :
    ∃ A : IntegralSecondHomology SphereBlock,
      (TopPair.ofSubset (X := BlockSpace) trine).singularHomologyπ Zₘ 2 A = B + B := by
  obtain ⟨A, hA⟩ := trine_double_lifts (triangleClassEquiv B)
  let A' : IntegralSecondHomology SphereBlock :=
    SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst blockPairMap)) Zₘ 2 A
  refine ⟨A', ?_⟩
  have hn := ConcreteCategory.congr_hom
    (TopPair.singularHomologyπ_naturality blockPairMap Zₘ 2) A
  calc
    _ = triangleClassEquiv.symm ((trinePair.singularHomologyπ Zₘ 2) A) := hn
    _ = B + B := by
      change triangleClassEquiv.symm ((trinePair.singularHomologyπ Zₘ 2).hom A) = _
      rw [hA, map_add, LinearEquiv.symm_apply_apply]

private theorem closedDisc_absolute_val (t : ℝ) (j : Bool) (A : IntegralSecondHomology SphereBlock) :
    (F3.closedDisc t j ((TopPair.ofSubset (X := BlockSpace) ((Labels t) j)).singularHomologyπ Zₘ 2 A)).val =
      PolygonClass.absolute (X := BlockSpace) (Labels t) A :=
  ConcreteCategory.congr_hom (V3.polygonClass_disc_absolute (X := BlockSpace) (Labels t) j) A

/-- The two labelled disc inclusions of an absolute class give the same
element of the closed labelled class group. -/
theorem closedDisc_lower_absolute_eq_upper (t : ℝ) (A : IntegralSecondHomology SphereBlock) :
    F3.closedDisc t false ((TopPair.ofSubset (X := BlockSpace) (vertexTorus t)).singularHomologyπ Zₘ 2 A) =
      F3.closedDisc t true ((TopPair.ofSubset (X := BlockSpace) trine).singularHomologyπ Zₘ 2 A) := by
  apply Subtype.ext
  exact (closedDisc_absolute_val t false A).trans (closedDisc_absolute_val t true A).symm

private theorem closedDisc_add (t : ℝ) (j : Bool)
    (A B : DiscClass (M := SphereBlock) ((Labels t) j)) :
    F3.closedDisc t j (A + B) = F3.closedDisc t j A + F3.closedDisc t j B := by
  apply Subtype.ext
  exact map_add (PolygonClass.disc (X := BlockSpace) (Labels t) j).hom A B

/-- An integral homomorphism on the actual closed labelled classes which gives
the lower Maslov values also gives the upper Maslov values. -/
theorem closedMaslov_upper_of_lower (t : ℝ) (μ : F3.ClosedClasses t →+ ℤ)
    (hLower : ∀ B : DiscClass (vertexTorus t),
      μ (F3.closedDisc t false B) = F3.closedMaslov t (F3.closedDisc t false B))
    (B : DiscClass (M := SphereBlock) trine) :
    μ (F3.closedDisc t true B) = upperMaslov B := by
  obtain ⟨A, hA⟩ := nativeTrine_double_lifts B
  have h := hLower ((TopPair.ofSubset (X := BlockSpace) (vertexTorus t)).singularHomologyπ Zₘ 2 A)
  rw [closedDisc_lower_absolute_eq_upper t A, hA, closedDisc_add] at h
  simp only [map_add] at h
  exact (show μ (F3.closedDisc t true B) = F3.closedMaslov t (F3.closedDisc t true B) by omega).trans
    (F3.closedMaslov_upper t B)

end JainFirst.Native.BlockG
