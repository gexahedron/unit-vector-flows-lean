module

public import JainFirst.Pairwise.NativeStageCommonTorusPlaneComparison
public import JainFirst.Pairwise.NativeStageCommonTorusDegrees
public import JainFirst.Pairwise.ConstantDeterminantPlaneComparison
public import JainFirst.Unconditional.Polygon.Index.GraphMaslov
import all JainFirst.Unconditional.Polygon.Index.TorusMaslov
import all JainFirst.Unconditional.Polygon.Index.GraphMaslov
import all JainFirst.Unconditional.Polygon.Index.AmbientMaslov
public import JainFirst.Pairwise.NativeStageCommonTorusDeterminantData
import all JainFirst.Pairwise.NativeStageCommonTorusDeterminantData

/-!
# Actual all-stage determinant winding and the original graph degrees

SOURCE-ONLY, UNCOMPILED. The first import is the contained actual constant-plane
geometry packet, whose map is derived from the genuine original differential
ranges. No desired Maslov/degree/index equality is a premise. The original
class is lifted by the actual common-torus LES theorem, the actual sections
are compared by the derived constant geometric plane map, and the original
degree vectors are compared through actual relative maps. No kernel or broad
formalization-status credit follows from this source-only candidate.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphCoefficients NativeStageCommonTorus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Core" => squaredDeterminantCore (sphereProductComplexTangentCore (Dart E))
local notation "T" => TopPair.ofSubset (X := TopCat.of (Ambient E)) (cliffordTorus (Dart E))

/-- Restriction to the common embedded carrier preserves the actual
positive-normalized Thom integer because its constant plane map is DERIVED. -/
theorem commonTorusStageWinding_eq_originalTorusWinding (s : Finset E) :
    complexLineSectionWinding (commonTorusStageDeterminantPairMap G φ s) =
      complexLineSectionWinding (commonTorusOriginalTorusDeterminantPairMap G φ s) := by
  obtain ⟨A, hA⟩ := exists_commonTorus_constant_complex_plane_map G φ s
  let g : C((commonTorusPair s).fst, Ambient E) := ContinuousMap.id (Ambient E)
  exact complexLineSectionWinding_pair_eq_of_constantPlaneMap
    (P := commonTorusPair s) (B := Ambient E) (F := Dart E → ℂ) Core g
    (commonTorusStageDeterminantPairMap G φ s)
    (commonTorusOriginalTorusDeterminantPairMap G φ s)
    (fun x ↦ commonTorusStageDeterminantPairMap_proj G φ s x)
    (fun x ↦ commonTorusOriginalTorusDeterminantPairMap_proj G φ s x)
    (sphereProductComplexRealReference_isComplexRealForm (Dart E))
    (commonTorusOriginalTorusPlane G φ s) (commonTorusStagePlane G φ s)
    (commonTorusOriginalTorusPlane_isRealForm G φ s)
    (commonTorusStagePlane_isRealForm G φ s)
    (commonTorusOriginalTorusDeterminantPairMap_ray G φ s)
    (commonTorusStageDeterminantPairMap_ray G φ s) A hA

omit [DecidableEq E] in
private theorem actualGlobalTorusWinding_eq_existingMaslov
    (B : DiscClass (M := Ambient E) (cliffordTorus (Dart E))) :
    complexLineSectionWinding
      (JainFirst.Unconditional.Polygon.Index.graphBraneDeterminantPairMap G φ none) B =
      V3.torusMaslov (PaperFaithful.torusCoordinates (E := E)) V3.TorusCoordinates_holds B := by
  have h := JainFirst.Unconditional.Polygon.Index.braneDiscWinding_torus G φ none rfl
  rw [show JainFirst.Unconditional.Polygon.Index.graphTorusRelabel G none rfl = 𝟙 (T)
      from TopPair.ofSubsetMap_id _,
    TopPair.singularHomologyMap_id, Category.id_comp] at h
  exact (ConcreteCategory.congr_hom h B).trans
    (JainFirst.Unconditional.Polygon.Index.roundTorusMaslovHom_apply B)

/-- The actual proper-stage Maslov integer is twice the original native
degree sum for EVERY stage and the SAME original integral relative class. -/
theorem mixedStageDiscMaslov_some_eq_two_sum_stageDegrees (s : Finset E)
    (b : DiscClass (M := Ambient E) (edgeStage s)) :
    mixedStageDiscMaslov G φ (some s) b = 2 * ∑ e, stageDegrees s b e := by
  obtain ⟨a, rfl⟩ := commonTorusToStage_relative_surjective s b
  let σ := determinantSquareSectionPairMap (P := stagePair s) (C := Core)
    (mixedStageDeterminantSquareSection G φ (some s))
    (continuous_mixedStageDeterminantSquareSection G φ (some s))
    (mixedStageDeterminantSquareSection_ne_zero G φ (some s))
  let τ := JainFirst.Unconditional.Polygon.Index.graphBraneDeterminantPairMap G φ none
  let f : T ⟶ stagePair (∅ : Finset E) :=
    JainFirst.Unconditional.Polygon.Index.supportMap edgeStage_empty.symm
  have hf : commonTorusToClifford s ≫ f = commonTorusToEmptyStage s := by
    apply TopPair.hom_ext_of_fst
    rfl
  have hrel : TopPair.singularHomologyMap f Zₘ 2
      (TopPair.singularHomologyMap (commonTorusToClifford s) Zₘ 2 a) =
      TopPair.singularHomologyMap (commonTorusToEmptyStage s) Zₘ 2 a := by
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp, hf]
  calc
    _ = complexLineSectionWinding (commonTorusStageDeterminantPairMap G φ s) a :=
      ConcreteCategory.congr_hom (complexLineSectionWinding_comp σ (commonTorusToStage s)) a
    _ = complexLineSectionWinding (commonTorusOriginalTorusDeterminantPairMap G φ s) a :=
      ConcreteCategory.congr_hom (commonTorusStageWinding_eq_originalTorusWinding G φ s) a
    _ = complexLineSectionWinding τ
          (TopPair.singularHomologyMap (commonTorusToClifford s) Zₘ 2 a) :=
      by
        erw [commonTorusOriginalTorusDeterminantPairMap,
          ← complexLineSectionWinding_comp]; rfl
    _ = V3.torusMaslov (PaperFaithful.torusCoordinates (E := E)) V3.TorusCoordinates_holds
          (TopPair.singularHomologyMap (commonTorusToClifford s) Zₘ 2 a) :=
      actualGlobalTorusWinding_eq_existingMaslov G φ _
    _ = 2 * ∑ e, stageDegrees (∅ : Finset E)
          (TopPair.singularHomologyMap f Zₘ 2
            (TopPair.singularHomologyMap (commonTorusToClifford s) Zₘ 2 a)) e :=
      JainFirst.Unconditional.Polygon.Index.torusMaslov_eq_two_sum_degrees _
    _ = 2 * ∑ e, stageDegrees s
          (TopPair.singularHomologyMap (commonTorusToStage s) Zₘ 2 a) e := by
      rw [hrel, ← commonTorus_stageDegrees_eq_emptyStageDegrees]

end JainFirst.Pairwise
