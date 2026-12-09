module

public import JainFirst.DeterminantSquareFrame
public import JainFirst.SphereProductMaslovSections
import all JainFirst.SphereProductMaslovSections

/-!
# Actual tangent-frame readings of the trine and antidiagonal Maslov classes

The winding-normalized relative classes already defined for the trine and the
antidiagonal can be evaluated on any continuous relative disc. In an extending
complex tangent frame their values are the Maslov indices of the actual
boundary tangent planes. The result is not restricted to the explicit discs
used to compute the generators of relative homology.
-/

public noncomputable section

open Bundle CategoryTheory TauCeti
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "D₂" => maslovDiskPair
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "V₃" => TrineComplexCoordinates
local notation "C₃" => pairComplexTangentCore (P := trinePair) (F := V₃) trineRiemannCoordinates
local notation "V₂" => ℂ × ℂ
local notation "C₂" => pairComplexTangentCore (P := antidiagonalPair) (F := V₂)
  antidiagonalRiemannCoordinates

/-- Every continuous trine disc has an extending frame of the actual complex
tangent bundle and its induced nonzero squared determinant frame. -/
theorem exists_trineDisc_tangentDeterminantFrame (u : D₂ ⟶ trinePair) :
    ∃ (φ : (D₂).fst → V₃ ≃L[ℂ] V₃)
      (hφ : Continuous fun q : (D₂).fst × V₃ ↦
        (⟨TopPair.Hom.fst u q.1, φ q.1 q.2⟩ : (C₃).TotalSpace)),
      ∀ z, (squaredDeterminantFrame C₃ (TopPair.Hom.fst u).hom φ hφ z).2 ≠ 0 := by
  let : R1Space (D₂).fst := by change R1Space (TopCat.disk.{0} 2); infer_instance
  let : ParacompactSpace (D₂).fst := by
    change ParacompactSpace (TopCat.disk.{0} 2)
    infer_instance
  exact exists_squaredDeterminantFrame C₃ (TopPair.Hom.fst u).hom

/-- On every actual relative trine disc, the relative homology evaluation is
the Maslov index of its tangent planes in an extending ambient frame. -/
theorem trineRelativeMaslov_disk_eq_maslovIndex_of_ambientFrame
    (u : D₂ ⟶ trinePair) (φ : (D₂).fst → V₃ ≃L[ℂ] V₃)
    (hφ : Continuous fun q : (D₂).fst × V₃ ↦
      (⟨TopPair.Hom.fst u q.1, φ q.1 q.2⟩ : (C₃).TotalSpace))
    (Λ : TotallyRealLoop V₃)
    (hplanes : ∀ t : I, let z := (D₂).map (maslovDiskBoundaryPoint t)
      (Λ t).map (((φ z).toLinearEquiv : V₃ →ₗ[ℂ] V₃).restrictScalars ℝ) =
        trineRiemannTangentPlane (TopPair.Hom.snd u (maslovDiskBoundaryPoint t))) :
    trineRelativeMaslov (TopPair.singularHomologyMap u Zₘ 2 complexOrientedDiskClass) =
      Λ.maslovIndex := by
  rw [trineRelativeMaslov]
  exact complexLineSectionWinding_disk_eq_maslovIndex_of_ambientFrame
    trineDeterminantSquareSection trineDeterminantSquareSection_proj
    trineRiemannTangentPlane trineRiemannTangentPlane_isComplexRealForm
    trineDeterminantReference trineDeterminantSquareSection_ray u φ hφ Λ hplanes

/-- Every continuous antidiagonal disc has an extending frame of the actual
complex tangent bundle and its induced nonzero squared determinant frame. -/
theorem exists_antidiagonalDisc_tangentDeterminantFrame (u : D₂ ⟶ antidiagonalPair) :
    ∃ (φ : (D₂).fst → V₂ ≃L[ℂ] V₂)
      (hφ : Continuous fun q : (D₂).fst × V₂ ↦
        (⟨TopPair.Hom.fst u q.1, φ q.1 q.2⟩ : (C₂).TotalSpace)),
      ∀ z, (squaredDeterminantFrame C₂ (TopPair.Hom.fst u).hom φ hφ z).2 ≠ 0 := by
  let : R1Space (D₂).fst := by change R1Space (TopCat.disk.{0} 2); infer_instance
  let : ParacompactSpace (D₂).fst := by
    change ParacompactSpace (TopCat.disk.{0} 2)
    infer_instance
  exact exists_squaredDeterminantFrame C₂ (TopPair.Hom.fst u).hom

/-- On every actual relative antidiagonal disc, the relative homology
evaluation is the Maslov index of its tangent planes in an extending frame. -/
theorem antidiagonalRelativeMaslov_disk_eq_maslovIndex_of_ambientFrame
    (u : D₂ ⟶ antidiagonalPair) (φ : (D₂).fst → V₂ ≃L[ℂ] V₂)
    (hφ : Continuous fun q : (D₂).fst × V₂ ↦
      (⟨TopPair.Hom.fst u q.1, φ q.1 q.2⟩ : (C₂).TotalSpace))
    (Λ : TotallyRealLoop V₂)
    (hplanes : ∀ t : I, let z := (D₂).map (maslovDiskBoundaryPoint t)
      (Λ t).map (((φ z).toLinearEquiv : V₂ →ₗ[ℂ] V₂).restrictScalars ℝ) =
        antidiagonalRiemannTangentPlane (TopPair.Hom.snd u (maslovDiskBoundaryPoint t))) :
    antidiagonalRelativeMaslov (TopPair.singularHomologyMap u Zₘ 2 complexOrientedDiskClass) =
      Λ.maslovIndex := by
  rw [antidiagonalRelativeMaslov]
  exact complexLineSectionWinding_disk_eq_maslovIndex_of_ambientFrame
    antidiagonalDeterminantSquareSection antidiagonalDeterminantSquareSection_proj
    antidiagonalRiemannTangentPlane antidiagonalRiemannTangentPlane_isComplexRealForm
    isMaximalTotallyReal_antidiagonalChartPlane antidiagonalDeterminantSquareSection_ray
    u φ hφ Λ hplanes

end JainFirst
