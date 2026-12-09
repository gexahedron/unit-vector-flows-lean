module

public import JainFirst.Native.BlockC2Area
public import JainFirst.Native.BlockC2ClassNaturality
public import JainFirst.Native.BlockC2LowerArea
public import JainFirst.Native.BlockC2UpperArea
public import JainFirst.StripPrismRelativeArea
public import JainFirst.Floer.StripClass
import all JainFirst.Native.BlockC2Area
import all JainFirst.Native.BlockC2LowerArea
import all JainFirst.Native.BlockC2UpperArea
import all JainFirst.Native.BlockC2AreaAtlas
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Algebra.Module.LinearMap.Defs
import all JainFirst.StripRelativeClass
import all JainFirst.Floer.StripClass
import all JainFirst.Native.BlockG2Classes
import all TauCeti.AlgebraicTopology.Singular.Relative
import all TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
import all JainFirst.Floer.Disc
import all TauCeti.Topology.Category.TopPair
import all Mathlib.Topology.Category.TopPair
import all Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative

/-!
# The two disc restrictions of the actual labelled block area

The inverse Bool/Fin-two relabelling preserves each ordinary relative disc
inclusion. Thus the same integral labelled functional that evaluates actual
strip energy restricts to pi times the exact native lower and upper Maslov
maps. The two labels remain distinct throughout.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The ordinary lower relative class, with the identical support read as label false. -/
def blockLowerLabelClass (t : ℝ) : DiscClass (vertexTorus t) →ₗ[ℤ]
    ↥((TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine false)).singularHomology Zₘ 2) := by
  change DiscClass (vertexTorus t) →ₗ[ℤ] DiscClass (vertexTorus t)
  exact LinearMap.id

/-- The ordinary upper relative class, with the identical support read as label true. -/
def blockUpperLabelClass (t : ℝ) : DiscClass (M := Fin 3 → UnitSphere) trine →ₗ[ℤ]
    ↥((TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine true)).singularHomology Zₘ 2) := by
  change DiscClass (M := Fin 3 → UnitSphere) trine →ₗ[ℤ] DiscClass trine
  exact LinearMap.id

private theorem classUnrelabel_upper (t : ℝ) (B : DiscClass (M := Fin 3 → UnitSphere) trine) :
    classUnrelabel t (PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine) true B) =
      PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere)) (twoLabels t) 1 B := by
  rw [classUnrelabel, polygonClass_map_disc]
  have hpair : TopPair.ofSubsetMap
      (TopCat.ofHom (ContinuousMap.id (Fin 3 → UnitSphere))) (classUnrelabel_mapsTo t true) =
        𝟙 (TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) trine) :=
    TopPair.ofSubsetMap_id _
  erw [hpair, TopPair.singularHomologyMap_id]
  rfl

private theorem classUnrelabel_lower (t : ℝ) (B : DiscClass (vertexTorus t)) :
    classUnrelabel t (PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine) false B) =
      PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere)) (twoLabels t) 0 B := by
  rw [classUnrelabel, polygonClass_map_disc]
  have hpair : TopPair.ofSubsetMap
      (TopCat.ofHom (ContinuousMap.id (Fin 3 → UnitSphere))) (classUnrelabel_mapsTo t false) =
        𝟙 (TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (vertexTorus t)) :=
    TopPair.ofSubsetMap_id _
  erw [hpair, TopPair.singularHomologyMap_id]
  rfl

/-- The actual labelled area restricts to the exact upper Maslov pairing on every class. -/
theorem block_classArea_disc_upper (t : ℝ)
    (B : DiscClass (M := Fin 3 → UnitSphere) trine) :
    blockClassArea t (PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine) true (blockUpperLabelClass t B)) =
      Real.pi * (Native.BlockG.upperMaslov B : ℝ) := by
  let := twoLabelCharts t
  let := twoLabel_manifold t
  let := twoLabel_compact t
  change blockClassArea t (PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
    (stripLabels (vertexTorus t) trine) true B) = _
  unfold blockClassArea
  rw [LinearMap.comp_apply, classUnrelabel_upper, PolygonClass.areaEvaluation_disc]
  exact block_upper_relativeArea_eq_pi_mul_maslov B

/-- The actual labelled area restricts to the exact lower Maslov pairing on every class. -/
theorem block_classArea_disc_lower (t : ℝ) (B : DiscClass (vertexTorus t)) :
    blockClassArea t (PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine) false (blockLowerLabelClass t B)) =
      Real.pi * (Native.BlockG.lowerMaslov t B : ℝ) := by
  let := twoLabelCharts t
  let := twoLabel_manifold t
  let := twoLabel_compact t
  change blockClassArea t (PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
    (stripLabels (vertexTorus t) trine) false B) = _
  unfold blockClassArea
  rw [LinearMap.comp_apply, classUnrelabel_lower, PolygonClass.areaEvaluation_disc]
  exact block_lower_relativeArea_eq_pi_mul_maslov t B

/-- Every individual relative disc has an integral-pi period for the actual labelled area. -/
theorem block_classArea_disc_period (t : ℝ) (j : Bool)
    (B : ↥((TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine j)).singularHomology Zₘ 2)) :
    ∃ k : ℤ, blockClassArea t
      (PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
        (stripLabels (vertexTorus t) trine) j B) = Real.pi * k := by
  cases j
  · exact ⟨Native.BlockG.lowerMaslov t B, block_classArea_disc_lower t B⟩
  · exact ⟨Native.BlockG.upperMaslov B, block_classArea_disc_upper t B⟩

end JainFirst.Native.Slice.Block
