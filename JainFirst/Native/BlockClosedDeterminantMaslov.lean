module

public import JainFirst.Native.BlockDeterminantMaslov
public import JainFirst.Native.BlockTangentDeterminantSections
public import JainFirst.LabelledDeterminantMaslov
public import JainFirst.Native.BlockLowerDeterminantRestriction
public import JainFirst.Native.BlockUpperDeterminantRestriction
public import JainFirst.Native.BlockC2StripGap
import all JainFirst.Native.BlockF3Maslov
import all JainFirst.Native.BlockTangentDeterminantSections
import all JainFirst.Native.BlockC2ClassArea

/-!
# The canonical closed Maslov integer of the actual block pair

Both actual tangent sections take values in one squared complex determinant
line. Their global section coordinates define the canonical integer on closed
labelled classes. The ordinary relative restrictions are the winding pairings
of the genuine support sections.
-/

public noncomputable section

open Bundle CategoryTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The fibre coordinate of the genuine tangent determinant section over each
of the two original boundary labels. -/
@[expose]
def blockDeterminantSectionVector (t : ℝ) (j : Bool) (x : Fin 3 → UnitSphere) :
    blockDeterminantSquareCore.Fiber x :=
  (TopPair.Hom.fst (blockTangentDeterminantSection t j) x).2

/-- Repackaging its fibre coordinate recovers the actual total-space section. -/
theorem blockDeterminantSectionVector_totalSpace (t : ℝ) (j : Bool)
    (x : Fin 3 → UnitSphere) :
    (⟨x, blockDeterminantSectionVector t j x⟩ : blockDeterminantSquareCore.TotalSpace) =
      TopPair.Hom.fst (blockTangentDeterminantSection t j) x := by
  exact congrArg (fun b : Fin 3 → UnitSphere ↦
    (⟨b, blockDeterminantSectionVector t j x⟩ : blockDeterminantSquareCore.TotalSpace))
      (blockTangentDeterminantSection_proj t j x).symm

/-- These are continuous sections in the actual determinant-bundle topology. -/
theorem continuous_blockDeterminantSectionVector (t : ℝ) (j : Bool) :
    Continuous fun x : Fin 3 → UnitSphere ↦
      (⟨x, blockDeterminantSectionVector t j x⟩ : blockDeterminantSquareCore.TotalSpace) :=
  (TopPair.Hom.fst (blockTangentDeterminantSection t j)).hom.continuous.congr
    fun x ↦ (blockDeterminantSectionVector_totalSpace t j x).symm

/-- The actual tangent section is nonzero on its own boundary support. -/
theorem blockDeterminantSectionVector_ne_zero (t : ℝ) (j : Bool)
    (x : stripLabels (vertexTorus t) trine j) : blockDeterminantSectionVector t j x.val ≠ 0 := by
  cases j
  · exact ne_zero_of_mem_determinantSquareRay (lowerTangentDeterminantSection_ray t x)
  · exact ne_zero_of_mem_determinantSquareRay (upperTangentDeterminantSection_ray x)

/-- The canonical section-pair construction is the original actual support
map; there is no replacement of its relative class. -/
theorem blockDeterminantSectionVector_pairMap (t : ℝ) (j : Bool) :
    determinantSquareSectionPairMap (P := TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (stripLabels (vertexTorus t) trine j))
      (C := blockDeterminantSquareCore) (blockDeterminantSectionVector t j)
      (continuous_blockDeterminantSectionVector t j)
      (blockDeterminantSectionVector_ne_zero t j) = blockTangentDeterminantSection t j := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro x
  exact blockDeterminantSectionVector_totalSpace t j x

/-- The integer of a closed labelled block class, defined from the actual
tangent determinant sections by the canonical Thom chain map. -/
abbrev blockClosedThomMaslov (t : ℝ) :
    (PolygonClass.boundary (X := TopCat.of (Fin 3 → UnitSphere)) (stripLabels (vertexTorus t) trine)).ker →+ ℤ :=
  closedDeterminantMaslov (X := TopCat.of (Fin 3 → UnitSphere))
    blockDeterminantSquareCore (stripLabels (vertexTorus t) trine)
    (blockDeterminantSectionVector t) (continuous_blockDeterminantSectionVector t)
    (blockDeterminantSectionVector_ne_zero t)

/-- The canonical integer restricts to the winding of the genuine section
on each ordinary relative class. -/
theorem blockClosedThomMaslov_disc (t : ℝ) (j : Bool)
    (B : ↥((TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (stripLabels (vertexTorus t) trine j)).singularHomology Zₘ 2)) :
    blockClosedThomMaslov t
      ⟨PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere)) (stripLabels (vertexTorus t) trine) j B, PolygonClass.boundary_disc (X := TopCat.of (Fin 3 → UnitSphere)) (stripLabels (vertexTorus t) trine) j B⟩ =
      complexLineSectionWinding (blockTangentDeterminantSection t j) B := by
  have h := closedDeterminantMaslov_disc (X := TopCat.of (Fin 3 → UnitSphere))
    blockDeterminantSquareCore (stripLabels (vertexTorus t) trine)
    (blockDeterminantSectionVector t) (continuous_blockDeterminantSectionVector t)
    (blockDeterminantSectionVector_ne_zero t) j B
  rw [blockDeterminantSectionVector_pairMap] at h
  exact h

/-- The Thom-chain construction and the native block evaluation give the same
integer on every closed labelled class. -/
theorem blockClosedThomMaslov_eq_blockClosedDeterminantMaslov (t : ℝ) :
    blockClosedThomMaslov t = blockClosedDeterminantMaslov t := by
  let := block_simplyConnected
  apply StripCompactness.closedLabelledHom_ext_of_disc (X := TopCat.of (Fin 3 → UnitSphere))
    (stripLabels (vertexTorus t) trine) false
    (StripCompactness.exactAt_one_of_simplyConnected (fun _ : Fin 3 ↦ roundSphereNorth))
  intro j B
  cases j
  · exact (blockClosedThomMaslov_disc t false B).trans
      ((lowerTangentDeterminantSection_winding_eq_maslov t B).trans
        (blockClosedDeterminantMaslov_lower t B).symm)
  · exact (blockClosedThomMaslov_disc t true B).trans
      ((upperTangentDeterminantSection_winding_eq_maslov B).trans
        (blockClosedDeterminantMaslov_upper t B).symm)

/-- The canonical integer restricts to the winding of the genuine section
on each ordinary relative class. -/
theorem blockClosedDeterminantMaslov_disc (t : ℝ) (j : Bool)
    (B : ↥((TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (stripLabels (vertexTorus t) trine j)).singularHomology Zₘ 2)) :
    blockClosedDeterminantMaslov t
      ⟨PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere)) (stripLabels (vertexTorus t) trine) j B, PolygonClass.boundary_disc (X := TopCat.of (Fin 3 → UnitSphere)) (stripLabels (vertexTorus t) trine) j B⟩ =
      complexLineSectionWinding (blockTangentDeterminantSection t j) B := by
  rw [← blockClosedThomMaslov_eq_blockClosedDeterminantMaslov]
  exact blockClosedThomMaslov_disc t j B

/-- On the lower support, the canonical closed integer recovers the exact
Maslov pairing already used by the native block. -/
theorem blockClosedDeterminantMaslov_disc_lower (t : ℝ)
    (B : DiscClass (vertexTorus t)) :
    blockClosedDeterminantMaslov t
      ⟨PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
        (stripLabels (vertexTorus t) trine) false B,
        PolygonClass.boundary_disc (X := TopCat.of (Fin 3 → UnitSphere))
          (stripLabels (vertexTorus t) trine) false B⟩ = Native.BlockG.lowerMaslov t B := by
  rw [blockClosedDeterminantMaslov_disc]
  exact lowerTangentDeterminantSection_winding_eq_maslov t B

/-- On the upper support it recovers the exact native trine Maslov pairing. -/
theorem blockClosedDeterminantMaslov_disc_upper (t : ℝ)
    (B : DiscClass (M := Fin 3 → UnitSphere) trine) :
    blockClosedDeterminantMaslov t
      ⟨PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
        (stripLabels (vertexTorus t) trine) true B,
        PolygonClass.boundary_disc (X := TopCat.of (Fin 3 → UnitSphere))
          (stripLabels (vertexTorus t) trine) true B⟩ = Native.BlockG.upperMaslov B := by
  rw [blockClosedDeterminantMaslov_disc]
  exact upperTangentDeterminantSection_winding_eq_maslov B

/-- The actual native labelled area has monotonicity constant pi for the
canonical tangent-determinant integer on every closed labelled class. -/
theorem block_classArea_eq_pi_mul_closedDeterminantMaslov (t : ℝ)
    (B : (PolygonClass.boundary (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine)).ker) :
    blockClassArea t B.val = Real.pi * (blockClosedDeterminantMaslov t B : ℝ) := by
  rw [blockClosedDeterminantMaslov_eq_closedMaslov]
  exact F3.area_eq_pi_closedMaslov B

/-- The difference of two actual labelled classes with the same boundary. -/
def blockClosedDifference (t : ℝ) (B D : Native.BlockG.StripRelativeClass t)
    (hBD : PolygonClass.boundary (X := TopCat.of (Fin 3 → UnitSphere)) (stripLabels (vertexTorus t) trine) B =
      PolygonClass.boundary (X := TopCat.of (Fin 3 → UnitSphere)) (stripLabels (vertexTorus t) trine) D) :
    (PolygonClass.boundary (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (vertexTorus t) trine)).ker :=
  ⟨B - D, by
    change PolygonClass.boundary (X := TopCat.of (Fin 3 → UnitSphere)) (stripLabels (vertexTorus t) trine) (B - D) = 0
    rw [map_sub, hBD, sub_self]⟩

/-- The exact native area difference is pi times the canonical integer of
the actual closed difference class. -/
theorem block_classArea_sub_eq_pi_mul_closedDeterminantMaslov (t : ℝ)
    (B D : Native.BlockG.StripRelativeClass t)
    (hBD : PolygonClass.boundary (X := TopCat.of (Fin 3 → UnitSphere)) (stripLabels (vertexTorus t) trine) B =
      PolygonClass.boundary (X := TopCat.of (Fin 3 → UnitSphere)) (stripLabels (vertexTorus t) trine) D) :
    blockClassArea t B - blockClassArea t D = Real.pi *
      (blockClosedDeterminantMaslov t (blockClosedDifference t B D hBD) : ℝ) := by
  rw [← map_sub]
  exact block_classArea_eq_pi_mul_closedDeterminantMaslov t (blockClosedDifference t B D hBD)

/-- For actual unperturbed native block strips with the same chords, the
energy difference is the canonical integer period of their closed class.
No Fredholm-index or regularity premise is used. -/
theorem block_strip_energy_sub_eq_pi_mul_closedDeterminantMaslov {t : ℝ}
    (ht0 : t ≠ 0) (ht : t ^ 2 < 3) {input output : Chord t}
    (u v : NativeInterface.Strip input output) :
    u.energy - v.energy = Real.pi *
      (blockClosedDeterminantMaslov t
        (blockClosedDifference t u.polygonClass v.polygonClass
          (u.boundary_polygonClass_eq v)) : ℝ) := by
  rw [strip_energy_eq_classArea ht0 ht u, strip_energy_eq_classArea ht0 ht v]
  exact block_classArea_sub_eq_pi_mul_closedDeterminantMaslov t u.polygonClass v.polygonClass
    (u.boundary_polygonClass_eq v)

end JainFirst.Native.Slice.Block
