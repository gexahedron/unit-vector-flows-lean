module

public import JainFirst.Floer.GraphRegroupingConstantRoundGeometry
public import JainFirst.Floer.GraphRegroupingPhysicalPi
public import JainFirst.Floer.GraphRegroupingPhysicalRegroup
public import JainFirst.Floer.GraphRegroupingBraneTangent
public import JainFirst.Floer.GraphStageDiscRegroup
public import JainFirst.Floer.GraphStageDiscNativeMarkedGeometry
public import JainFirst.Pairwise.StageBraneGeometry
public import JainFirst.Floer.RoundDiscProductTrineEquatorBrane
import all JainFirst.Floer.GraphRegroupingConstantRoundGeometry
import all JainFirst.Floer.GraphRegroupingPhysicalProduct
import all JainFirst.Floer.GraphRegroupingPhysicalPi
import all JainFirst.Floer.GraphRegroupingPhysicalRegroup
import all JainFirst.Floer.RoundDiscProductTrineEquatorBrane
import all JainFirst.Floer.GraphStageDiscRegroup
import all JainFirst.Floer.GraphStageDiscNativeMarkedGeometry
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.V4.Cards.Generators2Branes

/-! Genuine embedded edge presentations and the literal inverse dart
regrouping. These lemmas identify supports and derivatives, rather than
assuming a whole-stage tangent or physical-geometry certificate. -/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "I₂" => ModelWithCorners.prod (𝓡 2) (𝓡 2)

theorem graphRegroupingStageEquator_isSmoothEmbedding :
    IsSmoothEmbedding roundDiscEquatorEndpointBrane.model (𝓡 2) ∞
      roundDiscEquatorEndpointBrane.embedding := by
  change IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞
    (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val)
  have he : (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val) = equatorBraneParam := by
    funext z
    change roundRiemannSphere ((z : ℂ) : OnePoint ℂ) =
      OnePoint.homeomorphSphere ((z : ℂ) : OnePoint ℂ)
    exact roundRiemannSphere_apply _
  rw [he]
  exact ⟨contMDiff_equatorBraneParam.isImmersion_of_injective_mfderiv (by simp)
    TiltedTorus.equatorParam_injective_derivative, isEmbedding_equatorBraneParam⟩

def graphRegroupingStageEquatorPairBrane : BraneData I₂ (UnitSphere × UnitSphere) :=
  graphRegroupingProductBrane roundDiscEquatorEndpointBrane roundDiscEquatorEndpointBrane

theorem graphRegroupingStageEquatorPairBrane_support :
    graphRegroupingStageEquatorPairBrane.support =
      roundDiscSphereEquator ×ˢ roundDiscSphereEquator := by
  rw [graphRegroupingStageEquatorPairBrane, graphRegroupingProductBrane_support,
    roundDiscEquatorEndpointBrane_support]

theorem graphRegroupingStageEquatorPairBrane_isSmoothEmbedding :
    IsSmoothEmbedding graphRegroupingStageEquatorPairBrane.model I₂ ∞
      graphRegroupingStageEquatorPairBrane.embedding := by
  let : IsManifold roundDiscEquatorEndpointBrane.model ∞ roundDiscEquatorEndpointBrane.carrier := by
    change IsManifold (𝓡 1) ∞ Circle
    infer_instance
  exact graphRegroupingProductBrane_isSmoothEmbedding _ _
    graphRegroupingStageEquator_isSmoothEmbedding graphRegroupingStageEquator_isSmoothEmbedding

variable {E : Type} [Fintype E] [DecidableEq E]

def graphRegroupingStageEdgeBrane (s : Finset E) (j : E) :
    BraneData I₂ (UnitSphere × UnitSphere) :=
  if j ∈ s then graphRegroupingAntidiagonalBrane else graphRegroupingStageEquatorPairBrane

omit [Fintype E] in
private theorem graphRegroupingStageEdgeBrane_eq_active (s : Finset E) (j : E) (hj : j ∈ s) :
    graphRegroupingStageEdgeBrane s j = graphRegroupingAntidiagonalBrane := by
  unfold graphRegroupingStageEdgeBrane
  exact if_pos hj

omit [Fintype E] in
private theorem graphRegroupingStageEdgeBrane_eq_inactive (s : Finset E) (j : E) (hj : j ∉ s) :
    graphRegroupingStageEdgeBrane s j = graphRegroupingStageEquatorPairBrane := by
  unfold graphRegroupingStageEdgeBrane
  exact if_neg hj

instance graphRegroupingStageEdgeBrane_isManifold (s : Finset E) (j : E) :
    IsManifold (graphRegroupingStageEdgeBrane s j).model ∞
      (graphRegroupingStageEdgeBrane s j).carrier := by
  by_cases hj : j ∈ s
  · rw [graphRegroupingStageEdgeBrane_eq_active s j hj]
    change IsManifold (𝓡 2) ∞ UnitSphere
    infer_instance
  · rw [graphRegroupingStageEdgeBrane_eq_inactive s j hj]
    change IsManifold ((𝓡 1).prod (𝓡 1)) ∞ (Circle × Circle)
    infer_instance

instance graphRegroupingStageEdgeBrane_boundaryless (s : Finset E) (j : E) :
    (graphRegroupingStageEdgeBrane s j).model.Boundaryless := by
  by_cases hj : j ∈ s
  · rw [graphRegroupingStageEdgeBrane_eq_active s j hj]
    change (𝓡 2).Boundaryless
    infer_instance
  · rw [graphRegroupingStageEdgeBrane_eq_inactive s j hj]
    change ((𝓡 1).prod (𝓡 1)).Boundaryless
    infer_instance

theorem graphRegroupingStageEdgeBrane_isSmoothEmbedding (s : Finset E) (j : E) :
    IsSmoothEmbedding (graphRegroupingStageEdgeBrane s j).model I₂ ∞
      (graphRegroupingStageEdgeBrane s j).embedding := by
  by_cases hj : j ∈ s
  · rw [graphRegroupingStageEdgeBrane_eq_active s j hj]
    exact isLagrangianEmbedding_antidiagonal.isSmoothEmbedding
  · rw [graphRegroupingStageEdgeBrane_eq_inactive s j hj]
    exact graphRegroupingStageEquatorPairBrane_isSmoothEmbedding

omit [Fintype E] in
theorem graphRegroupingStageEdgeBrane_support (s : Finset E) (j : E) :
    (graphRegroupingStageEdgeBrane s j).support = graphStageNativeEdgeSupport s j := by
  by_cases hj : j ∈ s
  · rw [graphRegroupingStageEdgeBrane, ite_eq_left hj,
      graphRegroupingAntidiagonalBrane_support]
    ext y
    simp only [graphStageNativeEdgeSupport, mem_ofPred_eq, ite_eq_left hj]
    constructor
    · intro h
      simpa only [coe_neg_sphere] using congrArg Subtype.val h
    · intro h
      apply Subtype.ext
      simpa only [coe_neg_sphere] using h
  · rw [graphRegroupingStageEdgeBrane, ite_eq_right hj,
      graphRegroupingStageEquatorPairBrane_support]
    ext y
    simp only [graphStageNativeEdgeSupport, mem_ofPred_eq, ite_eq_right hj, mem_prod]

omit [DecidableEq E] in
theorem graphRegroupingStage_inverse_mfderiv (y : E → UnitSphere × UnitSphere) :
    mfderiv (ModelWithCorners.pi fun _ : E ↦ I₂) (sphereProductModel (Dart E))
      (graphStageRegroupDiffeomorph (E := E)).symm y =
      (graphStageRegroupLinear (E := E)).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  let Ψ := graphStageRegroupDiffeomorph (E := E)
  let R := graphStageRegroupLinear (E := E)
  have hi : Ψ ∘ Ψ.symm = id := funext Ψ.apply_symm_apply
  have h := mfderiv_comp y (Ψ.mdifferentiable (by simp) (Ψ.symm y))
    (Ψ.symm.mdifferentiable (by simp) y)
  rw [hi, mfderiv_id, graphStageRegroup_mfderiv] at h
  ext v
  apply R.injective
  have hv := DFunLike.congr_fun h v
  change R ((mfderiv (ModelWithCorners.pi fun _ : E ↦ I₂)
    (sphereProductModel (Dart E)) Ψ.symm y) v) = R (R.symm v)
  rw [R.apply_symm_apply]
  exact hv.symm

end JainFirst.NativeInterface.V2
