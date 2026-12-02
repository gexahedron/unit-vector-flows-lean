module

public import JainFirst.Pairwise.PlaneHandlePolarCover
public import JainFirst.Pairwise.OpenCoverHomology

/-! # First homology of the actual completed trace

Attaching the two actual native polar caps to the equatorial region adds
no first-homology generators: each cap is contractible and meets the
previous region in a connected spherical band. The resulting surjection
is induced by the literal incoming torus map into the complete native trace.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace AlgebraicTopology CategoryTheory CategoryTheory.Limits
open scoped ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder SpherePolarCapTopology

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The subspace form of the contractible-attachment criterion. -/
theorem traceUnionLeft_homologyOne_surjective {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    [ContractibleSpace V] [PathConnectedSpace ↥(V ∩ U)] :
    Function.Surjective (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom
        (ContinuousMap.inclusion (subset_union_left : U ⊆ U ∪ V)))) Zₘ 1) := by
  let Y := TopCat.of ↥(U ∪ V)
  let U' : Set Y := Subtype.val ⁻¹' U
  let V' : Set Y := Subtype.val ⁻¹' V
  let eU : U ≃ₜ U' := traceSubsetHomeomorph U (U ∪ V) subset_union_left
  let eV : V ≃ₜ V' := traceSubsetHomeomorph V (U ∪ V) subset_union_right
  let eI : ↥(V ∩ U) ≃ₜ ↥(V' ∩ U') :=
    traceSubsetHomeomorph (V ∩ U) (U ∪ V) (inter_subset_left.trans subset_union_right)
  let : ContractibleSpace V' := eV.symm.contractibleSpace
  let : PathConnectedSpace ↥(V' ∩ U') := eI.pathConnectedSpace
  have hz : IsZero ((TopCat.toSSet.obj (TopCat.of V')).homology Zₘ 1) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace Zₘ (TopCat.of V')
      (by decide : (1 : ℕ) ≠ 0)
  have hs := OpenCoverHomology.inclusion_homologyOne_surjective
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (show U' ∪ V' = univ from eq_univ_of_forall (fun p => p.property)) hz
  let : Epi (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U'))) Zₘ 1) :=
    (ModuleCat.epi_iff_surjective _).mpr hs
  let := eU.toHomotopyEquiv.isIso_homologyMap Zₘ 1
  have he : TopCat.ofHom (ContinuousMap.inclusion (subset_union_left : U ⊆ U ∪ V)) =
      TopCat.ofHom eU.toHomotopyEquiv.toFun ≫ TopCat.ofHom (ContinuousMap.subtypeVal U') := rfl
  rw [he, Functor.map_comp, SSet.homologyMap_comp]
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

/-- The first polar attachment, as an actual subset of the native completed trace. -/
def traceNativeFirstStage {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    Set (traceNativeCompletion hR hsmall) :=
  traceNativeCentralOpen hR hsmall ∪ traceNativePolarOpen hR hsmall 1

theorem traceNativeCentral_to_firstStage_homologyOne_surjective {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) : Function.Surjective (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
        (subset_union_left : (traceNativeCentralOpen hR hsmall : Set (traceNativeCompletion hR hsmall)) ⊆
          traceNativeFirstStage hR hsmall)))) Zₘ 1) := by
  let := traceNativePolarOpen_contractible hR hsmall (by norm_num : (1 : ℝ) ^ 2 = 1)
  let := traceNativePolar_inter_central_pathConnected hR hsmall (by norm_num : (1 : ℝ) ^ 2 = 1)
  exact traceUnionLeft_homologyOne_surjective (traceNativeCentralOpen hR hsmall).isOpen
    (traceNativePolarOpen hR hsmall 1).isOpen

theorem traceNative_second_overlap_eq {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    (traceNativePolarOpen hR hsmall (-1) : Set (traceNativeCompletion hR hsmall)) ∩
        traceNativeFirstStage hR hsmall =
      (traceNativePolarOpen hR hsmall (-1) : Set (traceNativeCompletion hR hsmall)) ∩
        traceNativeCentralOpen hR hsmall := by
  rw [traceNativeFirstStage, inter_union_distrib_left,
    (traceNativePolarOpen_disjoint hR hsmall).symm.inter_eq, union_empty]

theorem traceNative_firstStage_to_completion_homologyOne_surjective {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) : Function.Surjective (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
        (traceNativeFirstStage hR hsmall)))) Zₘ 1) := by
  let := traceNativePolarOpen_contractible hR hsmall (by norm_num : (-1 : ℝ) ^ 2 = 1)
  let := traceNativePolar_inter_central_pathConnected hR hsmall (by norm_num : (-1 : ℝ) ^ 2 = 1)
  let : PathConnectedSpace ↥((traceNativePolarOpen hR hsmall (-1) :
        Set (traceNativeCompletion hR hsmall)) ∩ traceNativeFirstStage hR hsmall) :=
    (Homeomorph.setCongr (traceNative_second_overlap_eq hR hsmall)).symm.pathConnectedSpace
  have hz : IsZero ((TopCat.toSSet.obj (TopCat.of (traceNativePolarOpen hR hsmall (-1)))).homology Zₘ 1) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace Zₘ
      (TopCat.of (traceNativePolarOpen hR hsmall (-1))) (by decide : (1 : ℕ) ≠ 0)
  exact OpenCoverHomology.inclusion_homologyOne_surjective
    (X := TopCat.of (traceNativeCompletion hR hsmall))
    (U := traceNativeFirstStage hR hsmall)
    (V := (traceNativePolarOpen hR hsmall (-1) : Set (traceNativeCompletion hR hsmall)))
    ((traceNativeCentralOpen hR hsmall).isOpen.union (traceNativePolarOpen hR hsmall 1).isOpen)
    (traceNativePolarOpen hR hsmall (-1)).isOpen (traceNative_heightCover hR hsmall) hz

/-- The literal incoming torus in the full native polar completion. -/
def traceIncomingCompletedTorusMap {R q : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)
    (hq : 5 * R < q) : C(Circle × Circle, traceNativeCompletion hR hsmall) :=
  (traceNativeCentralMap hR hsmall).comp (traceIncomingNativeTorusMap hR hsmall hq)

@[simp] theorem traceIncomingCompletedTorusMap_apply {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) (p : Circle × Circle) :
    (traceIncomingCompletedTorusMap hR hsmall hq p).val =
      (horizontalPlanarArc R (-1) horizontalTraceRotation q,
        (EdgeCircleLift.lift (surgeryEquator p.1) p.2 : UnitSphere × UnitSphere)) := rfl

/-- Every first-homology class in the actual completed trace is represented
by a class from its actual incoming torus. All polar-cover geometry is proved. -/
theorem traceIncomingCompletedTorusMap_homologyOne_surjective {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) : Function.Surjective (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (traceIncomingCompletedTorusMap hR hsmall hq))) Zₘ 1) := by
  let := traceIncomingNativeTorusMap_isIso_homology hR hsmall hq 1
  let := (traceNativeCentralHomeomorph hR hsmall).toHomotopyEquiv.isIso_homologyMap Zₘ 1
  let f₁ := ContinuousMap.inclusion
    (subset_union_left : (traceNativeCentralOpen hR hsmall : Set (traceNativeCompletion hR hsmall)) ⊆
      traceNativeFirstStage hR hsmall)
  let f₂ := ContinuousMap.subtypeVal (traceNativeFirstStage hR hsmall)
  let : Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f₁)) Zₘ 1) :=
    (ModuleCat.epi_iff_surjective _).mpr
      (traceNativeCentral_to_firstStage_homologyOne_surjective hR hsmall)
  let : Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f₂)) Zₘ 1) :=
    (ModuleCat.epi_iff_surjective _).mpr
      (traceNative_firstStage_to_completion_homologyOne_surjective hR hsmall)
  have he : TopCat.ofHom (traceIncomingCompletedTorusMap hR hsmall hq) =
      TopCat.ofHom (traceIncomingNativeTorusMap hR hsmall hq) ≫
        TopCat.ofHom (traceNativeCentralHomeomorph hR hsmall).toHomotopyEquiv.toFun ≫
          TopCat.ofHom f₁ ≫ TopCat.ofHom f₂ := rfl
  rw [he, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    SSet.homologyMap_comp, SSet.homologyMap_comp, SSet.homologyMap_comp]
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

end JainFirst.Pairwise.GraphTrace
