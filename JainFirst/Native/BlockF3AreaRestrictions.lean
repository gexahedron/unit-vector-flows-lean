module

public import JainFirst.Native.BlockC2Area
public import JainFirst.Native.BlockC2ClassNaturality
public import JainFirst.Native.BlockC2LowerArea
public import JainFirst.Native.BlockC2UpperArea
public import JainFirst.StripPrismRelativeArea
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import all JainFirst.Native.BlockC2Area
import all JainFirst.Native.BlockC2LowerArea
import all JainFirst.Native.BlockC2UpperArea
import all JainFirst.Native.BlockC2AreaAtlas
import all JainFirst.Native.BlockGDiscCoordinates
import all JainFirst.RelativeEvaluation
import all JainFirst.Floer.Disc
import all JainFirst.Floer.StripClass
import all TauCeti.AlgebraicTopology.Singular.Relative
import all TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
import all Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative

/-!
# The SLC2 area restrictions used by relative strip regularity

The ordinary disc inclusions use the two literal Bool labels. This small bridge
reuses the proved lower and upper relative monotonicity formulas and the actual
labelled area. It is independent of the strip's compatible structure.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

private theorem unrelabel_disc_upper (t : ℝ)
    (B : DiscClass (M := Fin 3 → UnitSphere) trine) :
    classUnrelabel t (PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine) true B) =
      PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere)) (twoLabels t) 1 B := by
  rw [classUnrelabel, polygonClass_map_disc]
  have hid : TopPair.ofSubsetMap
      (TopCat.ofHom (ContinuousMap.id (Fin 3 → UnitSphere))) (classUnrelabel_mapsTo t true) =
        𝟙 (TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) trine) :=
    TopPair.ofSubsetMap_id _
  erw [hid, TopPair.singularHomologyMap_id]
  rfl

private theorem unrelabel_disc_lower (t : ℝ) (B : DiscClass (vertexTorus t)) :
    classUnrelabel t (PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine) false B) =
      PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere)) (twoLabels t) 0 B := by
  rw [classUnrelabel, polygonClass_map_disc]
  have hid : TopPair.ofSubsetMap
      (TopCat.ofHom (ContinuousMap.id (Fin 3 → UnitSphere))) (classUnrelabel_mapsTo t false) =
        𝟙 (TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (vertexTorus t)) :=
    TopPair.ofSubsetMap_id _
  erw [hid, TopPair.singularHomologyMap_id]
  rfl

/-- Labelled area restricts to `π` times the actual lower Maslov map on every class. -/
theorem area_disc_lower (t : ℝ) (B : DiscClass (vertexTorus t)) :
    blockClassArea t (PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine) false B) =
      Real.pi * (Native.BlockG.lowerMaslov t B : ℝ) := by
  let := twoLabelCharts t
  let := twoLabel_manifold t
  let := twoLabel_compact t
  unfold blockClassArea
  rw [LinearMap.comp_apply, unrelabel_disc_lower, PolygonClass.areaEvaluation_disc]
  exact block_lower_relativeArea_eq_pi_mul_maslov t B

/-- Labelled area restricts to `π` times the actual upper Maslov map on every class. -/
theorem area_disc_upper (t : ℝ) (B : DiscClass (M := Fin 3 → UnitSphere) trine) :
    blockClassArea t (PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine) true B) =
      Real.pi * (Native.BlockG.upperMaslov B : ℝ) := by
  let := twoLabelCharts t
  let := twoLabel_manifold t
  let := twoLabel_compact t
  unfold blockClassArea
  rw [LinearMap.comp_apply, unrelabel_disc_upper, PolygonClass.areaEvaluation_disc]
  exact block_upper_relativeArea_eq_pi_mul_maslov B

/-- The two actual relative disc groups have the same integral-pi area period group. -/
theorem area_disc_period (t : ℝ) (j : Bool)
    (B : ↥((TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine j)).singularHomology Zₘ 2)) :
    ∃ m : ℤ, blockClassArea t (PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine) j B) = Real.pi * m := by
  cases j
  · exact ⟨Native.BlockG.lowerMaslov t B, area_disc_lower t B⟩
  · exact ⟨Native.BlockG.upperMaslov B, area_disc_upper t B⟩

/-- The literal indexed sphere product is simply connected. -/
theorem simplyConnected_block : SimplyConnectedSpace (Fin 3 → UnitSphere) := by
  let : SimplyConnectedSpace UnitSphere :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  let : SimplyConnectedSpace TrineProduct := by
    change SimplyConnectedSpace (UnitSphere × UnitSphere × UnitSphere)
    infer_instance
  exact Native.BlockG.triangleCoordinates.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

end JainFirst.Native.Slice.Block.F3
