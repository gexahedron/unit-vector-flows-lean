module

public import JainFirst.Native.BlockC2Geometry
public import JainFirst.Native.BlockFTangents
public import JainFirst.Native.BlockF2Branes
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
public import TauCeti.Geometry.Manifold.PullbackGroupoid
import all JainFirst.Native.BlockFTangents
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Geometry.Manifold.Diffeomorph
import all Mathlib.Geometry.Manifold.VectorBundle.Tangent
import all JainFirst.Native.BlockFEnds
import all Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# A common boundary model for the block's labelled area evaluation

The two compact block branes have different native model types. The torus
model is changed along a finite-dimensional linear equivalence, and both
atlases are pulled back to the actual boundary subsets. These are genuine
support atlases, rather than new abstract boundary supports.
-/

public noncomputable section

open Function Module Set TauCeti JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem lowerModel_self :
    LowerModel = 𝓘(ℝ, Fin 3 → EuclideanSpace ℝ (Fin 1)) := by
  ext1 <;> simp [LowerModel, ModelWithCorners.pi]

private def boundaryModelEquiv : (Fin 3 → EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] (Fin 3 → ℝ) :=
  (LinearEquiv.ofFinrankEq (R := ℝ)
    (M := Fin 3 → EuclideanSpace ℝ (Fin 1)) (M' := Fin 3 → ℝ)
      (by simp [Module.finrank_pi_fintype])).toContinuousLinearEquiv

private def boundaryModelDiffeomorph :
    (ModelPi fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1))
      ≃ₘ⟮LowerModel, UpperModel⟯ (Fin 3 → ℝ) := by
  rw [lowerModel_self]
  exact boundaryModelEquiv.toDiffeomorph

@[instance_reducible] private def lowerRecharted : ChartedSpace (Fin 3 → ℝ) (Fin 3 → Circle) :=
  letI := boundaryModelDiffeomorph.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace
    (by simp)
  ChartedSpace.comp (Fin 3 → ℝ) (ModelPi fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1))
    (Fin 3 → Circle)

private theorem lowerRecharted_manifold :
    letI := lowerRecharted
    IsManifold UpperModel ∞ (Fin 3 → Circle) :=
  boundaryModelDiffeomorph.isManifold_chartedSpaceComp (Fin 3 → Circle)

private def lowerRechartDiffeomorph :
    letI := lowerRecharted
    (Fin 3 → Circle) ≃ₘ⟮UpperModel, LowerModel⟯ (Fin 3 → Circle) := by
  letI := lowerRecharted
  refine ⟨Equiv.refl _, ?_, ?_⟩
  · exact (boundaryModelDiffeomorph.contMDiff_chartedSpaceComp_iff
      (I'' := UpperModel) (f := id)).mp contMDiff_id
  · exact (boundaryModelDiffeomorph.contMDiff_chartedSpaceComp_iff
      (I'' := LowerModel) (f := id)).mpr contMDiff_id

private theorem lowerRechartDiffeomorph_apply (p : Fin 3 → Circle) :
    lowerRechartDiffeomorph p = p := rfl

/-- The actual lower support, with its subspace topology, is the circle-product source. -/
def lowerSupportHomeomorph (t : ℝ) : vertexTorus t ≃ₜ (Fin 3 → Circle) := by
  have hinj : Injective (lowerParam t) :=
    (productRotation _).injective.comp injective_torusBraneParam
  exact (((contMDiff_lowerParam t).continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_lowerParam t))).symm

/-- The actual upper support, with its subspace topology, is the regular-level trine. -/
def upperSupportHomeomorph : (trine : Set (Fin 3 → UnitSphere)) ≃ₜ TrineLevel := by
  have hinj : Injective upperParam := by
    intro p q h
    apply Subtype.ext
    exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))
  exact ((contMDiff_upperParam.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_upperParam)).symm

/-- The lower support atlas uses the same three-dimensional model as the upper support. -/
@[instance_reducible] def lowerSupportCharts (t : ℝ) : ChartedSpace (Fin 3 → ℝ) (vertexTorus t) :=
  letI := lowerRecharted
  (lowerSupportHomeomorph t).pullbackChartedSpace

/-- The upper support atlas is the pullback of the existing regular-level atlas. -/
@[instance_reducible] def upperSupportCharts :
    ChartedSpace (Fin 3 → ℝ) (trine : Set (Fin 3 → UnitSphere)) :=
  upperSupportHomeomorph.pullbackChartedSpace

/-- The recharted lower boundary is a genuine smooth manifold. -/
theorem lowerSupport_isManifold (t : ℝ) :
    letI := lowerSupportCharts t
    IsManifold UpperModel ∞ (vertexTorus t) := by
  let := lowerRecharted
  let := lowerRecharted_manifold
  exact (lowerSupportHomeomorph t).pullback_isManifold UpperModel ∞

/-- The upper boundary is a genuine smooth manifold in the same model. -/
theorem upperSupport_isManifold :
    letI := upperSupportCharts
    IsManifold UpperModel ∞ (trine : Set (Fin 3 → UnitSphere)) :=
  upperSupportHomeomorph.pullback_isManifold UpperModel ∞

/-- The new lower support atlas is smoothly equivalent to the original torus presentation. -/
def lowerSupportDiffeomorph (t : ℝ) :
    letI := lowerSupportCharts t
    (vertexTorus t) ≃ₘ⟮UpperModel, LowerModel⟯ (Fin 3 → Circle) := by
  letI := lowerRecharted
  letI := lowerSupportCharts t
  let := lowerRecharted_manifold
  exact ((lowerSupportHomeomorph t).pullbackDiffeomorph UpperModel ∞).trans
    lowerRechartDiffeomorph

/-- The new upper support atlas is smoothly equivalent to the original trine presentation. -/
def upperSupportDiffeomorph :
    letI := upperSupportCharts
    (trine : Set (Fin 3 → UnitSphere)) ≃ₘ⟮UpperModel, UpperModel⟯ TrineLevel :=
  upperSupportHomeomorph.pullbackDiffeomorph UpperModel ∞

/-- The lower support diffeomorphism recovers the literal ambient point. -/
theorem lowerSupportDiffeomorph_val (t : ℝ) (p : vertexTorus t) :
    lowerParam t (lowerSupportDiffeomorph t p) = p.val := by
  simp only [lowerSupportDiffeomorph, Diffeomorph.coe_trans,
    Homeomorph.coe_pullbackDiffeomorph, Function.comp_apply, lowerRechartDiffeomorph_apply]
  simpa only [lowerSupportHomeomorph, Homeomorph.symm_symm, Homeomorph.trans_apply,
    Topology.IsEmbedding.toHomeomorph_apply_coe, Homeomorph.setCongr_apply] using
    congrArg Subtype.val ((lowerSupportHomeomorph t).symm_apply_apply p)

/-- The upper support diffeomorphism recovers the literal ambient point. -/
theorem upperSupportDiffeomorph_val (p : (trine : Set (Fin 3 → UnitSphere))) :
    upperParam (upperSupportDiffeomorph p) = p.val := by
  simp only [upperSupportDiffeomorph, Homeomorph.coe_pullbackDiffeomorph]
  simpa only [upperSupportHomeomorph, Homeomorph.symm_symm, Homeomorph.trans_apply,
    Topology.IsEmbedding.toHomeomorph_apply_coe, Homeomorph.setCongr_apply] using
    congrArg Subtype.val (upperSupportHomeomorph.symm_apply_apply p)

section Reparametrization

variable {E H M F H' N G H'' P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ G H''} [I''.Boundaryless]
  [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold I'' ∞ P]

omit [FiniteDimensional ℝ F] [I'.Boundaryless] [IsManifold I' ∞ N]
  [FiniteDimensional ℝ G] in
private theorem lagrangianEmbedding_comp_model
    {form : SmoothTwoForm I M} (hω : form.IsNondegenerate) {f : N → M}
    (hf : hω.IsLagrangianEmbedding I' f) (φ : P ≃ₘ⟮I'', I'⟯ N) :
    hω.IsLagrangianEmbedding I'' (f ∘ φ) := by
  refine ⟨?_,
    hf.isEmbedding.comp φ.toHomeomorph.isEmbedding,
    (hω.isLagrangianMap_comp_diffeomorph_iff φ (by simp)).mpr hf.isLagrangianMap⟩
  apply (hf.isImmersion.contMDiff.comp φ.contMDiff).isImmersion_of_injective_mfderiv
    (by simp)
  intro p
  rw [mfderiv_comp p (hf.isImmersion.contMDiff.mdifferentiable (by simp) _)
    (φ.mdifferentiable (by simp) _)]
  exact (hf.isImmersion.mfderiv_injective (by simp) _).comp
    ((φ.isInvertible_mfderiv (by simp)).injective)

omit [FiniteDimensional ℝ F] [I'.Boundaryless] [IsManifold I' ∞ N]
  [FiniteDimensional ℝ G] [IsManifold I'' ∞ P] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [I''.Boundaryless] in
private theorem range_mfderiv_comp_model {f : N → M}
    (hf : MDifferentiable I' I f) (φ : P ≃ₘ⟮I'', I'⟯ N) (p : P) :
    (mfderiv I'' I (f ∘ φ) p).range = (mfderiv I' I f (φ p)).range := by
  rw [mfderiv_comp p (hf _) (φ.mdifferentiable (by simp) _)]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (φ.isInvertible_mfderiv (by simp)).surjective)

end Reparametrization

/-- The common-model lower support inclusion is the actual compact Lagrangian boundary. -/
theorem lowerSupport_lagrangian (t : ℝ) :
    letI := lowerSupportCharts t
    blockNondegenerate.IsLagrangianEmbedding UpperModel
      (Subtype.val : vertexTorus t → (Fin 3 → UnitSphere)) := by
  let := lowerSupportCharts t
  let := lowerSupport_isManifold t
  have h := lagrangianEmbedding_comp_model blockNondegenerate
    (lowerParam_lagrangian t) (lowerSupportDiffeomorph t)
  have he : lowerParam t ∘ lowerSupportDiffeomorph t =
      (Subtype.val : vertexTorus t → (Fin 3 → UnitSphere)) :=
    funext (lowerSupportDiffeomorph_val t)
  rwa [he] at h

/-- The common-model upper support inclusion is the actual compact Lagrangian boundary. -/
theorem upperSupport_lagrangian :
    letI := upperSupportCharts
    blockNondegenerate.IsLagrangianEmbedding UpperModel
      (Subtype.val : ↥(trine : Set (Fin 3 → UnitSphere)) → (Fin 3 → UnitSphere)) := by
  let := upperSupportCharts
  let := upperSupport_isManifold
  have h := lagrangianEmbedding_comp_model blockNondegenerate
    upperParam_lagrangian upperSupportDiffeomorph
  have he : upperParam ∘ upperSupportDiffeomorph =
      (Subtype.val : ↥(trine : Set (Fin 3 → UnitSphere)) → (Fin 3 → UnitSphere)) :=
    funext upperSupportDiffeomorph_val
  rwa [he] at h

private theorem lowerTangent_congr {t : ℝ} {x y : Fin 3 → UnitSphere} (h : x = y) :
    lowerTangent t x = lowerTangent t y := by
  cases h
  rfl

private theorem upperTangent_congr {x y : Fin 3 → UnitSphere} (h : x = y) :
    upperTangent x = upperTangent y := by
  cases h
  rfl

/-- The lower support atlas realizes exactly the previously computed corner plane. -/
theorem lowerSupport_range_eq_tangent {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : vertexTorus t) (hp : p.val ∈ trine) :
    letI := lowerSupportCharts t
    (mfderiv UpperModel vertexModel (Subtype.val : vertexTorus t → _) p).range =
      lowerTangent t p.val := by
  let := lowerSupportCharts t
  let := lowerSupport_isManifold t
  have hr := range_mfderiv_comp_model
    ((contMDiff_lowerParam t).mdifferentiable (by simp)) (lowerSupportDiffeomorph t) p
  have he : lowerParam t ∘ lowerSupportDiffeomorph t =
      (Subtype.val : vertexTorus t → (Fin 3 → UnitSphere)) :=
    funext (lowerSupportDiffeomorph_val t)
  rw [he] at hr
  have h := lowerParam_range_eq_tangent ht0 ht (lowerSupportDiffeomorph t p)
    (by rwa [lowerSupportDiffeomorph_val])
  exact hr.trans (h.trans (lowerTangent_congr (lowerSupportDiffeomorph_val t p)))

/-- The upper support atlas realizes exactly the previously computed corner plane. -/
theorem upperSupport_range_eq_tangent {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : ↥(trine : Set (Fin 3 → UnitSphere))) (hp : p.val ∈ vertexTorus t) :
    letI := upperSupportCharts
    (mfderiv UpperModel vertexModel (Subtype.val : ↥(trine : Set _) → _) p).range =
      upperTangent p.val := by
  let := upperSupportCharts
  let := upperSupport_isManifold
  have hr := range_mfderiv_comp_model
    (contMDiff_upperParam.mdifferentiable (by simp)) upperSupportDiffeomorph p
  have he : upperParam ∘ upperSupportDiffeomorph =
      (Subtype.val : ↥(trine : Set (Fin 3 → UnitSphere)) → (Fin 3 → UnitSphere)) :=
    funext upperSupportDiffeomorph_val
  rw [he] at hr
  have h := upperParam_range_eq_tangent ht0 ht (upperSupportDiffeomorph p)
    (by rwa [upperSupportDiffeomorph_val])
  exact hr.trans (h.trans (upperTangent_congr (upperSupportDiffeomorph_val p)))

/-- Actual support inclusions are transverse in their common model at every corner. -/
theorem block_supports_transverse {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    letI := lowerSupportCharts t
    letI := upperSupportCharts
    ∀ (p : vertexTorus t) (q : ↥(trine : Set (Fin 3 → UnitSphere))), p.val = q.val →
      IsCompl
        (mfderiv UpperModel vertexModel (Subtype.val : vertexTorus t → _) p).range
        (mfderiv UpperModel vertexModel (Subtype.val : ↥(trine : Set _) → _) q).range := by
  intro p q hpq
  have hpu : p.val ∈ trine := hpq.symm ▸ q.property
  have hql : q.val ∈ vertexTorus t := hpq ▸ p.property
  rw [lowerSupport_range_eq_tangent ht0 ht p hpu,
    upperSupport_range_eq_tangent ht0 ht q hql, ← hpq]
  exact vertex_mvfderiv_isCompl ht0 ht p.val ⟨p.property, hpu⟩

/-- Compactness of the lower support uses its actual subspace topology. -/
theorem lowerSupport_compactSpace (t : ℝ) : CompactSpace (vertexTorus t) :=
  isCompact_iff_compactSpace.mp
    (range_lowerParam t ▸ isCompact_range (contMDiff_lowerParam t).continuous)

/-- Compactness of the upper support uses its actual subspace topology. -/
theorem upperSupport_compactSpace : CompactSpace ↥(trine : Set (Fin 3 → UnitSphere)) :=
  isCompact_iff_compactSpace.mp
    (range_upperParam ▸ isCompact_range contMDiff_upperParam.continuous)

end JainFirst.Native.Slice.Block
