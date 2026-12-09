module

public import JainFirst.Native.BlockC2RelativeLinearity
public import JainFirst.Native.BlockC2AreaAtlas
public import JainFirst.Native.BlockGDiscCoordinates
public import JainFirst.EquatorAreaSymmetry
import all JainFirst.Native.BlockC2AreaAtlas
import all JainFirst.Native.BlockF2Branes
import all JainFirst.Native.BlockFTangents
import all JainFirst.Native.SliceTorusBubbles
import all JainFirst.Native.BlockGDiscCoordinates
import all JainFirst.TiltedTorusNaturality
import all JainFirst.TiltedTorusTransport
import all JainFirst.EquatorRelativeArea
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Native.BlockC2RelativeNaturality
import all TauCeti.Topology.Category.TopPair
import all JainFirst.EquatorAreaSymmetry
import all JainFirst.Native.SliceBlockGeometry
import all TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import all TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
import all TauCeti.AlgebraicTopology.Singular.Relative

/-!
# Relative area on the literal lower block support

Inverse rotation reduces each factor to the actual round equator pair.
Naturality of relative integration and additivity in the form compare the
common-support atlas with the six integral hemisphere coordinates. The Maslov
pairing is the one already used by the native torus bubble count.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

private def lowerInverse (t : ℝ) := (productRotation (Torus.vertexRotations t)).symm

private def lowerFactor (t : ℝ) (i : Fin 3) (p : Fin 3 → UnitSphere) : UnitSphere :=
  lowerInverse t p i

private theorem lowerFactor_smooth (t : ℝ) (i : Fin 3) :
    ContMDiff vertexModel (𝓡 2) ∞ (lowerFactor t i) :=
  contMDiff_apply.comp (lowerInverse t).contMDiff

private def lowerCircle (t : ℝ) (i : Fin 3) (p : vertexTorus t) : Circle :=
  lowerSupportDiffeomorph t p i

private theorem lowerCircle_smooth (t : ℝ) (i : Fin 3) :
    letI := lowerSupportCharts t
    ContMDiff UpperModel (𝓡 1) ∞ (lowerCircle t i) := by
  let := lowerSupportCharts t
  exact contMDiff_apply.comp (lowerSupportDiffeomorph t).contMDiff

private theorem lower_factor_square (t : ℝ) (i : Fin 3) :
    lowerFactor t i ∘ (Subtype.val : vertexTorus t → (Fin 3 → UnitSphere)) =
      roundCircleInclusion ∘ lowerCircle t i := by
  funext p
  have h := congrArg (lowerInverse t) (lowerSupportDiffeomorph_val t p)
  change (productRotation (Torus.vertexRotations t)).symm
      (productRotation (Torus.vertexRotations t)
        (torusBraneParam (lowerSupportDiffeomorph t p))) = lowerInverse t p.val at h
  rw [Diffeomorph.symm_apply_apply] at h
  exact (congrFun h i).symm

private theorem lower_inclusion_smooth (t : ℝ) :
    letI := lowerSupportCharts t
    ContMDiff UpperModel vertexModel ∞
      (Subtype.val : vertexTorus t → (Fin 3 → UnitSphere)) := by
  let := lowerSupportCharts t
  exact (lowerSupport_lagrangian t).isSmoothEmbedding.contMDiff

private theorem lower_form_zero (t : ℝ) :
    letI := lowerSupportCharts t
    mpullback UpperModel vertexModel (Subtype.val : vertexTorus t → (Fin 3 → UnitSphere))
      (sphereProductForm (Fin 3)).val = 0 := by
  let := lowerSupportCharts t
  exact mpullback_eq_zero_of_isLagrangianEmbedding' blockNondegenerate
    (lowerSupport_lagrangian t)

private def lowerFactorForm (t : ℝ) (i : Fin 3) :
    SmoothTwoForm vertexModel (Fin 3 → UnitSphere) :=
  SmoothForm.mpullback (lowerFactor t i) (lowerFactor_smooth t i) sphereAreaForm

private theorem lowerFactorForm_closed (t : ℝ) (i : Fin 3) :
    mextDeriv (lowerFactorForm t i).val = 0 :=
  (SmoothForm.isClosed_def _).mp
    (isSymplectic_sphereAreaForm.isClosed.mpullback _ (lowerFactor_smooth t i))

private theorem lowerFactorForm_vanish (t : ℝ) (i : Fin 3) :
    letI := lowerSupportCharts t
    mpullback UpperModel vertexModel (Subtype.val : vertexTorus t → (Fin 3 → UnitSphere))
      (lowerFactorForm t i).val = 0 := by
  let := lowerSupportCharts t
  rw [lowerFactorForm, SmoothForm.coe_mpullback,
    ← mpullback_comp ((lower_inclusion_smooth t).mdifferentiable (by simp))
      ((lowerFactor_smooth t i).mdifferentiable (by simp)), lower_factor_square,
    mpullback_comp ((lowerCircle_smooth t i).mdifferentiable (by simp))
      (smooth_roundCircleInclusion.mdifferentiable (by simp)),
    circle_pullback_area, mpullback_zero]

private theorem lowerFactorForm_sum (t : ℝ) :
    lowerFactorForm t 0 + lowerFactorForm t 1 + lowerFactorForm t 2 =
      sphereProductForm (Fin 3) := by
  have h := SmoothForm.mpullback_symm_eq_of_mpullback_eq
    (mpullback_productRotation_form (Torus.vertexRotations t))
  change SmoothForm.mpullback (lowerInverse t) (lowerInverse t).contMDiff
    (sphereProductForm (Fin 3)) = sphereProductForm (Fin 3) at h
  conv_lhs at h => rw [sphereProductForm, Fin.sum_univ_three, map_add, map_add]
  have hfac (i : Fin 3) : SmoothForm.mpullback (lowerInverse t) (lowerInverse t).contMDiff
      (SmoothForm.mpullback (fun p : Fin 3 → UnitSphere ↦ p i) contMDiff_apply
        sphereAreaForm) = lowerFactorForm t i := by
    rw [SmoothForm.mpullback_mpullback]
    rfl
  rw [hfac, hfac, hfac] at h
  exact h

/-- Actual relative integration on the lower support, using its common block atlas. -/
def blockLowerRelativeArea (t : ℝ) : DiscClass (vertexTorus t) →ₗ[ℤ] ℝ := by
  letI := lowerSupportCharts t
  letI := lowerSupport_isManifold t
  letI := lowerSupport_compactSpace t
  exact (relativeArea (lower_inclusion_smooth t) Topology.IsEmbedding.subtypeVal
    (sphereProductForm (Fin 3))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Fin 3)).isClosed)
    (lower_form_zero t)).hom

private def lowerFactorPair (t : ℝ) (i : Fin 3) :
    TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (vertexTorus t) ⟶
      roundCirclePair := by
  letI := lowerSupportCharts t
  exact continuousRelativePairMap (lower_inclusion_smooth t) Topology.IsEmbedding.subtypeVal
    smooth_roundCircleInclusion embedding_roundCircleInclusion (lowerFactor_smooth t i)
    (lowerCircle_smooth t i) (lower_factor_square t i)

private theorem lower_factor_area (t : ℝ) (i : Fin 3)
    (B : DiscClass (vertexTorus t)) :
    letI := lowerSupportCharts t
    letI := lowerSupport_isManifold t
    letI := lowerSupport_compactSpace t
    relativeArea (lower_inclusion_smooth t) Topology.IsEmbedding.subtypeVal
      (lowerFactorForm t i) (lowerFactorForm_closed t i) (lowerFactorForm_vanish t i) B =
      roundArea (TopPair.singularHomologyMap (lowerFactorPair t i) Zₘ 2 B) := by
  let := lowerSupportCharts t
  let := lowerSupport_isManifold t
  let := lowerSupport_compactSpace t
  have h := relativeArea_naturality (lower_inclusion_smooth t) Topology.IsEmbedding.subtypeVal
    smooth_roundCircleInclusion embedding_roundCircleInclusion (lowerFactor_smooth t i)
    (lowerCircle_smooth t i) (lower_factor_square t i)
    (lowerFactorForm t i) (lowerFactorForm_closed t i) (lowerFactorForm_vanish t i)
    sphereAreaForm sphere_area_closed circle_pullback_area (by
      rw [lowerFactorForm, SmoothForm.coe_mpullback])
  exact (ConcreteCategory.congr_hom h B).symm

/-- The actual inverse-rotation and stereographic map of the lower relative pair. -/
def blockLowerComplexPair (t : ℝ) :
    TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (vertexTorus t) ⟶
      equatorTorusPair 3 :=
  TopPair.ofSubsetMap (TopCat.ofHom
    ⟨lowerInverse t, (lowerInverse t).continuous⟩)
    (fun _ hp ↦ mapsTo_inverseRotation (Torus.vertexRotations t) (cliffordTorus (Fin 3))
      ((Torus.movedSupport_vertexRotations t).symm ▸ hp)) ≫ Torus.complexPair

private theorem lower_pair_factor (t : ℝ) (i : Fin 3) :
    blockLowerComplexPair t ≫ equatorTorusProjection i ≫ roundCirclePairIso.hom =
      lowerFactorPair t i := by
  apply TopPair.hom_ext_of_fst
  ext p
  unfold blockLowerComplexPair lowerFactorPair
  simp only [TopPair.Hom.fst_comp, TopCat.comp_app, roundCirclePairIso_hom_fst,
    equatorTorusProjection_apply]
  change OnePoint.homeomorphSphere (OnePoint.homeomorphSphere.symm (lowerInverse t p i)) =
    lowerInverse t p i
  exact Homeomorph.apply_symm_apply _ _

/-- The lower pairing is the sum of the actual equator periods after inverse rotation. -/
theorem block_lower_relativeArea_eq_equator (t : ℝ) (B : DiscClass (vertexTorus t)) :
    blockLowerRelativeArea t B =
      equatorTorusRelativeArea 3
        (TopPair.singularHomologyMap (blockLowerComplexPair t) Zₘ 2 B) := by
  let := lowerSupportCharts t
  let := lowerSupport_isManifold t
  let := lowerSupport_compactSpace t
  have hsplit : blockLowerRelativeArea t B =
      ∑ i : Fin 3, roundArea (TopPair.singularHomologyMap (lowerFactorPair t i) Zₘ 2 B) := by
    have hc01 : mextDeriv (lowerFactorForm t 0 + lowerFactorForm t 1).val = 0 :=
      (SmoothForm.isClosed_def _).mp
        (((SmoothForm.isClosed_def _).mpr (lowerFactorForm_closed t 0)).add
          ((SmoothForm.isClosed_def _).mpr (lowerFactorForm_closed t 1)))
    have hv01 : mpullback UpperModel vertexModel
        (Subtype.val : vertexTorus t → (Fin 3 → UnitSphere))
        (lowerFactorForm t 0 + lowerFactorForm t 1).val = 0 := by
      rw [SmoothForm.add_toRoughForm, mpullback_add,
        lowerFactorForm_vanish t 0, lowerFactorForm_vanish t 1, add_zero]
    unfold blockLowerRelativeArea
    simp only [← lowerFactorForm_sum t]
    rw [relativeArea_add _ _ _ _ hc01 (lowerFactorForm_closed t 2) hv01
      (lowerFactorForm_vanish t 2),
      relativeArea_add _ _ _ _ (lowerFactorForm_closed t 0) (lowerFactorForm_closed t 1)
        (lowerFactorForm_vanish t 0) (lowerFactorForm_vanish t 1)]
    rw [lower_factor_area, lower_factor_area, lower_factor_area, Fin.sum_univ_three]
  rw [hsplit]
  change _ = (∑ i : Fin 3, equatorRelativeArea.hom.comp
    (TopPair.singularHomologyMap (equatorTorusProjection i) Zₘ 2).hom)
      (TopPair.singularHomologyMap (blockLowerComplexPair t) Zₘ 2 B)
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change roundArea (TopPair.singularHomologyMap (lowerFactorPair t i) Zₘ 2 B) =
    equatorRelativeArea (TopPair.singularHomologyMap (equatorTorusProjection i) Zₘ 2
      (TopPair.singularHomologyMap (blockLowerComplexPair t) Zₘ 2 B))
  rw [equatorRelativeArea]
  change _ = roundArea (TopPair.singularHomologyMap roundCirclePairIso.hom Zₘ 2
    (TopPair.singularHomologyMap (equatorTorusProjection i) Zₘ 2
      (TopPair.singularHomologyMap (blockLowerComplexPair t) Zₘ 2 B)))
  apply congrArg roundArea
  have h := congrArg (fun f ↦ TopPair.singularHomologyMap f Zₘ 2) (lower_pair_factor t i)
  rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp] at h
  simpa only [ModuleCat.comp_apply] using (ConcreteCategory.congr_hom h B).symm

private theorem transported_maslov_eq
    (g : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (μ : DiscClass (cliffordTorus (Fin 3)) → ℤ)
    {L : Set (Fin 3 → UnitSphere)} (h : movedSupport g (cliffordTorus (Fin 3)) = L)
    (hf : MapsTo (productRotation g).symm L (cliffordTorus (Fin 3))) (B : DiscClass L) :
    (h ▸ rotatedMaslov g (cliffordTorus (Fin 3)) μ) B =
      μ (Floer.TiltedTorus.classMap (productRotation g).symm hf B) := by
  cases h
  rfl

/-- The exact native lower Maslov pairing uses the same inverse-rotated relative class. -/
theorem block_lower_maslov_eq_equator (t : ℝ) (B : DiscClass (vertexTorus t)) :
    Native.BlockG.lowerMaslov t B = equatorTorusRelativeMaslov 3
      (TopPair.singularHomologyMap (blockLowerComplexPair t) Zₘ 2 B) := by
  rw [Native.BlockG.lowerMaslov, transported_maslov_eq]
  rw [blockLowerComplexPair, TopPair.singularHomologyMap_comp]
  rfl

/-- The exact lower Maslov map has monotonicity constant pi on every integral disc class. -/
theorem block_lower_relativeArea_eq_pi_mul_maslov (t : ℝ)
    (B : DiscClass (vertexTorus t)) :
    blockLowerRelativeArea t B = Real.pi * (Native.BlockG.lowerMaslov t B : ℝ) := by
  rw [block_lower_relativeArea_eq_equator, equatorTorusRelativeArea_eq_sum,
    block_lower_maslov_eq_equator, equatorTorusRelativeMaslov_eq_sum]
  push_cast
  ring

end JainFirst.Native.Slice.Block
