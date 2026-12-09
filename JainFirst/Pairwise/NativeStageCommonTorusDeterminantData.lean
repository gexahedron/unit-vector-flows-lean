module

public import JainFirst.Pairwise.NativeStageCommonTorusTopology
public import JainFirst.Pairwise.MixedStageDiscClassDifference
public import JainFirst.Unconditional.Polygon.Index.TorusMaslov
public import JainFirst.LineSectionPairHomotopy
import all JainFirst.Unconditional.Polygon.Index.TorusMaslov
import all JainFirst.Unconditional.Polygon.Index.AmbientMaslov
import all JainFirst.Floer.V4.PairExistence.GraphBraneDeterminantSections
import all JainFirst.Floer.V4.PairExistence.SphereProductTangentPlanes
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# Actual determinant data pulled to the common inactive torus

SOURCE-ONLY, UNCOMPILED. The topology import is a contained draft. The two
pair maps below use the original ambient identity, actual existing sections,
and their actual Gauss planes. This module asserts no plane map, phase,
winding or numerical degree comparison.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeStageCommonTorus

open Floer Floer.V4 GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The two original real reference planes are the same actual submodule;
one presentation merely retains the Euclidean norm type tag. -/
theorem sphereProductComplexRealReference_eq_roundReference (D : Type) [Fintype D] :
    sphereProductComplexRealReference D =
      JainFirst.Unconditional.Polygon.Index.roundReferencePlane D := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : D ↦ ℂ)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mem_realSubspace.mp hy
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    exact mem_realSubspace.mpr hx

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "X" => TopCat.of (D → UnitSphere)
local notation "Core" => squaredDeterminantCore (sphereProductComplexTangentCore D)

/-- The original torus point at the same physical common-subtorus value. -/
def commonTorusOriginalTorusPoint (s : Finset E) (p : commonTorusCarrier s) :
    cliffordTorus D :=
  ⟨commonTorusParam s p, commonTorusParam_mem_clifford s p⟩

/-- The actual smooth torus carrier preimage used by the existing global
hemisphere calculation. Its embedding is the same physical point. -/
@[no_expose] def commonTorusOriginalTorusParam (s : Finset E) (p : commonTorusCarrier s) :
    (NativeInterface.V2.graphBranes G φ .torus).carrier :=
  JainFirst.Unconditional.Polygon.Index.graphBranePoint G φ none
    (commonTorusOriginalTorusPoint s p)

theorem commonTorusOriginalTorusParam_embedding (s : Finset E) (p : commonTorusCarrier s) :
    (NativeInterface.V2.graphBranes G φ .torus).embedding
      (commonTorusOriginalTorusParam G φ s p) = commonTorusParam s p :=
  JainFirst.Unconditional.Polygon.Index.graphBranePoint_embedding G φ none
    (commonTorusOriginalTorusPoint s p)

/-- The actual old torus Gauss plane in the original common complex fibre. -/
@[no_expose] def commonTorusOriginalTorusPlane (s : Finset E) (p : commonTorusCarrier s) :
    Submodule ℝ (D → ℂ) :=
  JainFirst.Unconditional.Polygon.Index.graphBraneComplexPlane G φ none
    (commonTorusOriginalTorusParam G φ s p)

theorem commonTorusOriginalTorusPlane_isRealForm (s : Finset E) (p : commonTorusCarrier s) :
    IsComplexRealForm (commonTorusOriginalTorusPlane G φ s p) :=
  JainFirst.Unconditional.Polygon.Index.graphBraneComplexPlane_isRealForm G φ none _

/-- The literal original stage point at that same common-subtorus value. -/
def commonTorusStagePoint (s : Finset E) (p : commonTorusCarrier s) : edgeStage s :=
  ⟨commonTorusParam s p, commonTorusParam_mem_stage s p⟩

/-- The actual stage Gauss plane, with its prescribed native carrier model. -/
def commonTorusStagePlane (s : Finset E) (p : commonTorusCarrier s) :
    Submodule ℝ (D → ℂ) :=
  mixedStageComplexTangentPlane G φ (some s) (commonTorusStagePoint s p)

theorem commonTorusStagePlane_isRealForm (s : Finset E) (p : commonTorusCarrier s) :
    IsComplexRealForm (commonTorusStagePlane G φ s p) :=
  mixedStageComplexTangentPlane_isComplexRealForm G φ (some s) _

/-- Pull back the original actual stage determinant pair map to the common
embedded carrier while retaining the original ambient identity. -/
def commonTorusStageDeterminantPairMap (s : Finset E) :
    commonTorusPair s ⟶ thomPair ℂ (Core).Fiber :=
  commonTorusToStage s ≫
    determinantSquareSectionPairMap (P := stagePair s) (C := Core)
      (mixedStageDeterminantSquareSection G φ (some s))
      (continuous_mixedStageDeterminantSquareSection G φ (some s))
      (mixedStageDeterminantSquareSection_ne_zero G φ (some s))

/-- Pull back the independently calibrated actual global torus section. -/
@[no_expose] def commonTorusOriginalTorusDeterminantPairMap (s : Finset E) :
    commonTorusPair s ⟶ thomPair ℂ (Core).Fiber :=
  commonTorusToClifford s ≫
    JainFirst.Unconditional.Polygon.Index.graphBraneDeterminantPairMap G φ none

theorem commonTorusStageDeterminantPairMap_proj (s : Finset E) (x : Ambient E) :
    (TopPair.Hom.fst (commonTorusStageDeterminantPairMap G φ s) x).proj = x := by
  rw [commonTorusStageDeterminantPairMap, TopPair.Hom.fst_comp, TopCat.comp_app,
    determinantSquareSectionPairMap_fst_apply]
  rfl

theorem commonTorusOriginalTorusDeterminantPairMap_proj (s : Finset E) (x : Ambient E) :
    (TopPair.Hom.fst (commonTorusOriginalTorusDeterminantPairMap G φ s) x).proj = x := by
  erw [commonTorusOriginalTorusDeterminantPairMap, TopPair.Hom.fst_comp, TopCat.comp_app,
    JainFirst.Unconditional.Polygon.Index.graphBraneDeterminantPairMap_fst_apply]
  rfl

theorem commonTorusStageDeterminantPairMap_ray (s : Finset E) (p : commonTorusCarrier s) :
    thomPairFibreCoordinate Core (commonTorusStageDeterminantPairMap G φ s)
        ((commonTorusPair s).map p) ∈
      determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm D)
        (commonTorusStagePlane_isRealForm G φ s p) := by
  change (mixedStageDeterminantSquareSection G φ (some s) (commonTorusParam s p) : ℂ) ∈ _
  exact mixedStageDeterminantSquareSection_ray G φ (some s) (commonTorusStagePoint s p)

theorem commonTorusOriginalTorusDeterminantPairMap_ray (s : Finset E)
    (p : commonTorusCarrier s) :
    thomPairFibreCoordinate Core (commonTorusOriginalTorusDeterminantPairMap G φ s)
        ((commonTorusPair s).map p) ∈
      determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm D)
        (commonTorusOriginalTorusPlane_isRealForm G φ s p) := by
  change (JainFirst.Unconditional.Polygon.Index.graphBraneDeterminantSection G φ none
      (commonTorusParam s p) : ℂ) ∈ _
  have h := JainFirst.Unconditional.Polygon.Index.graphBraneDeterminantSection_ray G φ none
    (commonTorusOriginalTorusParam G φ s p)
  erw [commonTorusOriginalTorusParam_embedding] at h
  simpa only [commonTorusOriginalTorusPlane,
    sphereProductComplexRealReference_eq_roundReference] using h

end JainFirst.Pairwise.NativeStageCommonTorus
