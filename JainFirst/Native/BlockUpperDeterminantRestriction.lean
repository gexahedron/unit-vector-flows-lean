module

public import JainFirst.Native.BlockComplexTangentRegrouping
public import JainFirst.Floer.V4.PairExistence.SphereTripleDeterminantReference
public import JainFirst.DeterminantSquareMapRay
public import JainFirst.RelativeLineWindingNaturality
public import JainFirst.LineSectionPairHomotopy
import all JainFirst.RelativeLineWinding
import all JainFirst.DeterminantSquareMap
import all JainFirst.DeterminantSquareBundle
import all JainFirst.DeterminantSquareSection
import all JainFirst.Native.BlockTangentDeterminantSections
import all Mathlib.Topology.Category.TopPair
import all JainFirst.Native.BlockGDiscCoordinates
import all JainFirst.SphereProductMaslovSections

/-!
# Comparison with the existing upper Maslov homomorphism

The actual tangent regrouping induces a complex isomorphism of squared
determinant lines. It carries the native upper section into the existing trine
tangent rays. The resulting section comparison therefore preserves the original
integral relative Maslov homomorphism.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The actual map from the shared native determinant line to the original
nested trine determinant line. -/
def upperDeterminantRegrouping :
    thomPair ℂ blockDeterminantSquareCore.Fiber ⟶
      thomPair ℂ trineDeterminantSquareCore.Fiber :=
  determinantSquareThomPairMap blockComplexTangentCore
    (pairComplexTangentCore (P := trinePair) (F := TrineComplexCoordinates)
      trineRiemannCoordinates)
    sphereTripleRegrouping trineReferenceRegrouping complexTangentTripleRegrouping
    continuous_complexTangentTripleRegrouping

/-- Regrouping acts by its actual squared determinant in the preferred fibres. -/
theorem upperDeterminantRegrouping_apply (z : blockDeterminantSquareCore.TotalSpace) :
    TopPair.Hom.fst upperDeterminantRegrouping z =
      (⟨sphereTripleRegrouping z.proj,
        @Mul.mul ℂ inferInstance (determinantSquareMapCoefficient trineReferenceRegrouping
          complexTangentTripleRegrouping z.proj) z.2⟩ :
            trineDeterminantSquareCore.TotalSpace) := by
  exact complexLineThomPairMap_fst_apply _ _ _ z

/-- The transported upper section covers the original ambient regrouping. -/
theorem transportedUpperTangentDeterminantSection_proj (p : Fin 3 → UnitSphere) :
    (TopPair.Hom.fst (upperTangentDeterminantSection ≫ upperDeterminantRegrouping) p).proj =
      sphereTripleRegrouping p := by
  simp only [TopPair.Hom.fst_comp, TopCat.comp_app, upperDeterminantRegrouping_apply]
  rw [upperTangentDeterminantSection_proj]

/-- The transported section's fibre value is its literal determinant multiple. -/
theorem transportedUpperTangentDeterminantSection_fibre (p : Fin 3 → UnitSphere) :
    @Eq ℂ (TopPair.Hom.fst
      (upperTangentDeterminantSection ≫ upperDeterminantRegrouping) p).2
      (@Mul.mul ℂ inferInstance (determinantSquareMapCoefficient trineReferenceRegrouping
        complexTangentTripleRegrouping p) (TopPair.Hom.fst upperTangentDeterminantSection p).2) := by
  have h := congrArg (fun z : trineDeterminantSquareCore.TotalSpace ↦ (z.2 : ℂ))
    (upperDeterminantRegrouping_apply (TopPair.Hom.fst upperTangentDeterminantSection p))
  have hcomp : TopPair.Hom.fst
      (upperTangentDeterminantSection ≫ upperDeterminantRegrouping) p =
        TopPair.Hom.fst upperDeterminantRegrouping
          (TopPair.Hom.fst upperTangentDeterminantSection p) := by
    simp only [TopPair.Hom.fst_comp, TopCat.comp_app]
  refine (congrArg (fun z : trineDeterminantSquareCore.TotalSpace ↦ (z.2 : ℂ)) hcomp).trans ?_
  simpa only [upperTangentDeterminantSection_proj] using h

/-- The transported section lies in the actual original trine tangent ray. -/
theorem transportedUpperTangentDeterminantSection_ray
    (p : (trine : Set (Fin 3 → UnitSphere))) :
    (TopPair.Hom.fst (upperTangentDeterminantSection ≫ upperDeterminantRegrouping) p.val).2 ∈
      determinantSquareRay trineDeterminantReference
        (trineRiemannTangentPlane_isComplexRealForm (upperSupportDiffeomorph p)) := by
  have h := mul_detSq_mem_determinantSquareRay_equiv
    (sphereProductComplexRealReference_isComplexRealForm (Fin 3))
    (upperComplexTangentPlane_isComplexRealForm p)
    trineDeterminantReference
    (trineRiemannTangentPlane_isComplexRealForm (upperSupportDiffeomorph p))
    trineReferenceRegrouping (complexTangentTripleRegrouping p.val)
    trineReferenceRegrouping_map_reference (upperComplexTangentPlane_map_regrouping p)
    (upperTangentDeterminantSection_ray p)
  exact (transportedUpperTangentDeterminantSection_fibre p.val).symm ▸ h

/-- The actual complex bundle map preserves the original relative integer. -/
theorem upperTangentDeterminantSection_winding_regrouping :
    complexLineSectionWinding (upperTangentDeterminantSection ≫ upperDeterminantRegrouping) =
      complexLineSectionWinding upperTangentDeterminantSection := by
  let : FiberBundle ℂ trineDeterminantSquareCore.Fiber := trineDeterminantSquareCore.fiberBundle
  let : VectorBundle ℂ ℂ trineDeterminantSquareCore.Fiber := trineDeterminantSquareCore.vectorBundle
  let : FiberBundle ℂ blockDeterminantSquareCore.Fiber := blockDeterminantSquareCore.fiberBundle
  let : VectorBundle ℂ ℂ blockDeterminantSquareCore.Fiber := blockDeterminantSquareCore.vectorBundle
  exact complexLineSectionWinding_naturality
    (E := trineDeterminantSquareCore.Fiber) (E' := blockDeterminantSquareCore.Fiber)
    sphereTripleRegrouping
    (determinantSquareFibreEquiv blockComplexTangentCore
      (pairComplexTangentCore (P := trinePair) (F := TrineComplexCoordinates)
        trineRiemannCoordinates)
      sphereTripleRegrouping trineReferenceRegrouping complexTangentTripleRegrouping)
    (continuous_determinantSquareFibreEquiv _ _ _ _ _ continuous_complexTangentTripleRegrouping)
    upperTangentDeterminantSection

/-- The original ambient regrouping on the actual upper support pair. -/
def upperRegroupingPairMap :
    TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) trine ⟶ trinePair :=
  Native.BlockG.trianglePairMap

/-- The old relative-class map is the restriction of the same ambient regrouping. -/
theorem upperClassPairMap_fst (p : Fin 3 → UnitSphere) :
    TopPair.Hom.fst upperRegroupingPairMap p = sphereTripleRegrouping p := by
  change Native.BlockG.triangleCoordinates p = sphereTripleRegrouping p
  exact (sphereTripleRegrouping_eq_triangleCoordinates p).symm

/-- Pulling the old trine section along the existing class map covers the same
physical point as the transported native section. -/
theorem originalUpperTangentDeterminantSection_proj (p : Fin 3 → UnitSphere) :
    (TopPair.Hom.fst (upperRegroupingPairMap ≫ trineDeterminantSquareSection) p).proj =
      sphereTripleRegrouping p := by
  simp only [TopPair.Hom.fst_comp, TopCat.comp_app, upperClassPairMap_fst]
  exact trineDeterminantSquareSection_proj _

/-- The original trine section has the same tangent ray at the corresponding
actual upper support point. -/
theorem originalUpperTangentDeterminantSection_ray
    (p : (trine : Set (Fin 3 → UnitSphere))) :
    (TopPair.Hom.fst (upperRegroupingPairMap ≫ trineDeterminantSquareSection) p.val).2 ∈
      determinantSquareRay trineDeterminantReference
        (trineRiemannTangentPlane_isComplexRealForm (upperSupportDiffeomorph p)) := by
  have hpoint : TopPair.Hom.fst upperRegroupingPairMap p.val =
      (upperSupportDiffeomorph p).val :=
    (upperClassPairMap_fst p.val).trans (upperSupportDiffeomorph_regrouping p).symm
  have hval := congrArg (fun x : TrineProduct ↦
    (TopPair.Hom.fst trineDeterminantSquareSection x).2) hpoint
  exact hval.symm ▸ trineDeterminantSquareSection_ray (upperSupportDiffeomorph p)

/-- The actual native upper section computes the original trine Maslov
homomorphism on every integral relative class. -/
theorem upperTangentDeterminantSection_winding_eq_maslov
    (B : DiscClass (M := Fin 3 → UnitSphere) trine) :
    complexLineSectionWinding upperTangentDeterminantSection B =
      Native.BlockG.upperMaslov B := by
  have hcompare := complexLineSectionWinding_pair_eq_of_determinantRays
    (P := TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) trine)
    trineDeterminantSquareCore sphereTripleRegrouping
    (upperTangentDeterminantSection ≫ upperDeterminantRegrouping)
    (upperRegroupingPairMap ≫ trineDeterminantSquareSection)
    transportedUpperTangentDeterminantSection_proj originalUpperTangentDeterminantSection_proj
    trineDeterminantReference
    (fun p ↦ trineRiemannTangentPlane (upperSupportDiffeomorph p))
    (fun p ↦ trineRiemannTangentPlane_isComplexRealForm (upperSupportDiffeomorph p))
    transportedUpperTangentDeterminantSection_ray originalUpperTangentDeterminantSection_ray
  rw [upperTangentDeterminantSection_winding_regrouping] at hcompare
  rw [hcompare]
  change complexLineSectionWinding
    (upperRegroupingPairMap ≫ trineDeterminantSquareSection) B = _
  rw [complexLineSectionWinding, TopPair.singularHomologyMap_comp, Category.assoc]
  rfl

end JainFirst.Native.Slice.Block
