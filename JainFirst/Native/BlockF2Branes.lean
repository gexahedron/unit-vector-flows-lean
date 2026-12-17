module

public import JainFirst.Native.BlockFTangents
public import JainFirst.NativeInterface.V2.Ends
public import JainFirst.NativeInterface.V2.Data
import all JainFirst.Native.BlockFTangents
import all JainFirst.EquatorRelativeArea
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import all Mathlib.Geometry.Manifold.Instances.Sphere
import all TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import all Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import all Mathlib.Data.Bundle
import all Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Actual brane presentations for the V2 vertex block

The two boundary labels are presented by their existing compact smooth manifolds.
Their isotropy, embeddedness, tangent images and transverse identity flow are proved
for these maps. These are the geometric parts of prior pair regularity; no completed
strip derivative or nonlinear Sobolev chart is supplied by these finite-dimensional facts.
-/

public noncomputable section

open Function Module Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

/-- The actual round block form is nondegenerate. -/
abbrev blockNondegenerate :=
  (sphereProductForm_isSymplectic (Fin 3)).isNondegenerate

private theorem torus_isotropic :
    blockNondegenerate.IsIsotropicMap LowerModel (torusBraneParam (D := Fin 3)) := by
  rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff]
  intro p v w
  rw [sphereProductForm_eval]
  apply Finset.sum_eq_zero
  intro i _
  have hd (x : TangentSpace LowerModel p) :
      mfderiv LowerModel vertexModel (torusBraneParam (D := Fin 3)) p x i =
        mfderiv (𝓡 1) (𝓡 2) equatorBraneParam (p i) (x i) := by
    rw [mfderiv_pi (f := torusBraneParam (D := Fin 3)) (fun _ ↦
      (contMDiff_equatorBraneParam.comp contMDiff_apply).mdifferentiableAt (by simp))]
    change mfderiv LowerModel (𝓡 2)
      (equatorBraneParam ∘ fun q : Fin 3 → Circle ↦ q i) p x = _
    rw [mfderiv_comp p (contMDiff_equatorBraneParam.mdifferentiableAt (by simp))
      mdifferentiableAt_apply, TauCeti.mfderiv_apply]
    rfl
  rw [hd, hd]
  have hz := congrFun circle_pullback_area (p i)
  have he := congrArg (fun f ↦ f ![v i, w i]) hz
  change sphereAreaForm.val (equatorBraneParam (p i))
    ![mfderiv (𝓡 1) (𝓡 2) equatorBraneParam (p i) (v i),
      mfderiv (𝓡 1) (𝓡 2) equatorBraneParam (p i) (w i)] = 0
  rw [mpullback_apply] at he
  have hv : (fun j : Fin 2 ↦
      mfderiv (𝓡 1) (𝓡 2) roundCircleInclusion (p i) (![v i, w i] j)) =
      ![mfderiv (𝓡 1) (𝓡 2) roundCircleInclusion (p i) (v i),
        mfderiv (𝓡 1) (𝓡 2) roundCircleInclusion (p i) (w i)] := by
    funext j
    fin_cases j <;> rfl
  simpa [hv, equatorBraneParam] using he

/-- The actual tilted torus parametrization is a Lagrangian embedding. -/
theorem lowerParam_lagrangian (t : ℝ) :
    blockNondegenerate.IsLagrangianEmbedding LowerModel (lowerParam t) := by
  have hbase : blockNondegenerate.IsLagrangianEmbedding LowerModel
      (torusBraneParam (D := Fin 3)) := by
    apply torus_isotropic.isLagrangianEmbedding_of_finrank
    · refine ⟨?_, ?_⟩
      · apply contMDiff_torusBraneParam.isImmersion_of_injective_mfderiv (by simp)
        intro p
        have h := lowerParam_derivative_injective 0 p
        rw [lowerParam, mfderiv_comp p
          ((productRotation _).mdifferentiable (by simp) _)
          (contMDiff_torusBraneParam.mdifferentiableAt (by simp))] at h
        exact fun a b hab ↦ h (by
          change (mfderiv vertexModel vertexModel (productRotation _) _)
            (mfderiv LowerModel vertexModel torusBraneParam p a) = _
          rw [hab]
          rfl)
      · exact contMDiff_torusBraneParam.continuous.isClosedEmbedding
          injective_torusBraneParam |>.isEmbedding
    · norm_num [Module.finrank_pi_fintype]
  exact ((productRotation _).isLagrangianEmbedding_diffeomorph_comp_iff
    (mpullback_productRotation_form _)).2 hbase

private theorem upper_isotropic :
    blockNondegenerate.IsIsotropicMap UpperModel upperParam := by
  rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff]
  intro p v w
  let π : (Fin 3 → UnitSphere) → TrineProduct := fun q ↦ (q 0, q 1, q 2)
  have hπ : ContMDiff vertexModel
      ((𝓡 2).prod ((𝓡 2).prod (𝓡 2))) ∞ π :=
    contMDiff_apply.prodMk (contMDiff_apply.prodMk contMDiff_apply)
  have hd := mfderiv_comp p (hπ.mdifferentiableAt (by simp))
    (contMDiff_upperParam.mdifferentiableAt (by simp))
  have hzero := SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.1
    isLagrangianEmbedding_trineLevel.isLagrangianMap.isIsotropicMap p v w
  have heq : π ∘ upperParam = (Subtype.val : TrineLevel → TrineProduct) := rfl
  rw [← heq, hd] at hzero
  rw [sphereProductForm_eval, Fin.sum_univ_three]
  simp only [trineProductForm, SmoothTwoForm.eval₂_prod,
    ContinuousLinearMap.comp_apply, π,
    mfderiv_prodMk mdifferentiableAt_apply
      (mdifferentiableAt_apply.prodMk mdifferentiableAt_apply),
    mfderiv_prodMk mdifferentiableAt_apply mdifferentiableAt_apply,
    TauCeti.mfderiv_apply, Function.comp_apply] at hzero
  change sphereAreaForm.eval₂ (upperParam p 0)
      (mfderiv UpperModel vertexModel upperParam p v 0)
      (mfderiv UpperModel vertexModel upperParam p w 0) +
    (sphereAreaForm.eval₂ (upperParam p 1)
      (mfderiv UpperModel vertexModel upperParam p v 1)
      (mfderiv UpperModel vertexModel upperParam p w 1) +
    sphereAreaForm.eval₂ (upperParam p 2)
      (mfderiv UpperModel vertexModel upperParam p v 2)
      (mfderiv UpperModel vertexModel upperParam p w 2)) = 0 at hzero
  simpa only [add_assoc] using hzero

/-- The actual indexed trine inclusion is a Lagrangian embedding. -/
theorem upperParam_lagrangian :
    blockNondegenerate.IsLagrangianEmbedding UpperModel upperParam := by
  apply upper_isotropic.isLagrangianEmbedding_of_finrank
  · refine ⟨contMDiff_upperParam.isImmersion_of_injective_mfderiv (by simp)
      upperParam_derivative_injective, ?_⟩
    apply Topology.IsClosedEmbedding.isEmbedding
    apply contMDiff_upperParam.continuous.isClosedEmbedding
    intro p q hpq
    apply Subtype.ext
    exact Prod.ext (congrFun hpq 0)
      (Prod.ext (congrFun hpq 1) (congrFun hpq 2))
  · norm_num [Module.finrank_pi_fintype]

/-- The V2 presentation uses the actual circle-product source and lower map. -/
@[expose] def lowerBrane (t : ℝ) :
    NativeInterface.V2.BraneData vertexModel (Fin 3 → UnitSphere) where
  modelSpace := Fin 3 → EuclideanSpace ℝ (Fin 1)
  chartSpace := ModelPi (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1))
  model := LowerModel
  carrier := Fin 3 → Circle
  embedding := lowerParam t

/-- The V2 presentation uses the actual regular-level source and trine inclusion. -/
@[expose] def upperBrane :
    NativeInterface.V2.BraneData vertexModel (Fin 3 → UnitSphere) where
  modelSpace := Fin 3 → ℝ
  chartSpace := Fin 3 → ℝ
  model := UpperModel
  carrier := TrineLevel
  embedding := upperParam

/-- The lower presentation has exactly the prescribed tilted support. -/
@[simp] theorem lowerBrane_support (t : ℝ) :
    (lowerBrane t).support = vertexTorus t := range_lowerParam t

/-- The upper presentation has exactly the prescribed trine support. -/
@[simp] theorem upperBrane_support : upperBrane.support = trine := range_upperParam

/-- Both V2 presentations are compact smooth embedded Lagrangians. -/
theorem block_branes_valid (t : ℝ) :
    (lowerBrane t).Valid blockNondegenerate ∧ upperBrane.Valid blockNondegenerate := by
  change (IsManifold LowerModel ∞ (Fin 3 → Circle) ∧
    blockNondegenerate.IsLagrangianEmbedding LowerModel (lowerParam t) ∧
    IsCompact (range (lowerParam t))) ∧
    (IsManifold UpperModel ∞ TrineLevel ∧
    blockNondegenerate.IsLagrangianEmbedding UpperModel upperParam ∧
    IsCompact (range upperParam))
  constructor
  ·
    exact ⟨inferInstance, lowerParam_lagrangian t,
      isCompact_range (contMDiff_lowerParam t).continuous⟩
  ·
    exact ⟨inferInstance, upperParam_lagrangian,
      isCompact_range contMDiff_upperParam.continuous⟩

/-- P0 in V2 uses the actual embedded branes and the jointly smooth identity flow. -/
theorem block_nondegeneratePair_v2 {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    NativeInterface.V2.NondegeneratePair stripData blockNondegenerate
      (I₀ := LowerModel) (I₁ := UpperModel) (lowerParam t) upperParam
      (fun _ p ↦ p) := by
  apply NativeInterface.V2.nondegeneratePair_zero stripData blockNondegenerate
    (lowerParam t) upperParam (lowerParam_lagrangian t) upperParam_lagrangian
    stripData_hamiltonian
  intro a b hab
  have hal : lowerParam t a ∈ vertexTorus t := range_lowerParam t ▸ mem_range_self a
  have hbu : upperParam b ∈ trine := range_upperParam ▸ mem_range_self b
  have hau : lowerParam t a ∈ trine := hab.symm ▸ hbu
  have hbl : upperParam b ∈ vertexTorus t := hab ▸ hal
  rw [lowerParam_range_eq_tangent ht0 ht a hau,
    upperParam_range_eq_tangent ht0 ht b hbl]
  have heq : (upperTangent (upperParam b)).map
      (tangentSpaceCast vertexModel (upperParam b) (lowerParam t a)).toLinearMap =
      upperTangent (lowerParam t a) := by
    generalize hc : lowerParam t a = c at hab ⊢
    rw [← hab]
    exact Submodule.map_id _
  rw [heq]
  exact vertex_mvfderiv_isCompl ht0 ht (lowerParam t a) ⟨hal, hau⟩

end JainFirst.Native.Slice.Block
