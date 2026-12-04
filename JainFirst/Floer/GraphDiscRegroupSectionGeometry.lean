module

public import JainFirst.Floer.GraphDiscRegroupSection
public import JainFirst.Floer.GraphVertexDiscRegroup
public import JainFirst.Floer.GraphStageDiscRegroup
public import JainFirst.TiltedTorusRotations
import all JainFirst.Floer.GraphVertexDiscRegroup
import all JainFirst.Floer.GraphStageDiscRegroup
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.Triangle
import all JainFirst.SphereProductMaslovSections
import all JainFirst.TiltedTorusRotations
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import all JainFirst.Native.SliceBlockGeometry
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# The original round complex structure under actual graph regrouping

The grouped structure is pulled back from the single original graph
structure. Its action is proved to be exactly the existing trine or edge
pair structure in every coordinate, using the previously verified
physical regrouping derivatives. This supplies the geometric premise
of the genuine finite-product section construction.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

private theorem regroup_symm_derivative
    {E F H K M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F K}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]
    (R : E ≃L[ℝ] F) (φ : M ≃ₘ⟮I, I'⟯ N)
    (hd : ∀ x, mfderiv I I' φ x = R.toContinuousLinearMap) (y : N) :
    mfderiv I' I φ.symm y = R.symm.toContinuousLinearMap := by
  ext v
  apply R.injective
  have h := φ.symm.mfderiv_symm_apply_mfderiv_apply (by simp) y v
  change mfderiv I I' φ (φ.symm y) (mfderiv I' I φ.symm y v) = v at h
  rw [hd] at h
  exact h.trans (R.apply_symm_apply v).symm

local notation "F" => EuclideanSpace ℝ (Fin 2)

private theorem graphNestedCoordinates_mfderiv (p : TrineProduct)
    (v : TangentSpace triangleModel p) :
    mfderiv triangleModel 𝓘(ℝ, TrineComplexCoordinates) Floer.triangleCoordinates p v =
      (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) sphereDiffeomorph.symm p.1 v.1,
        mfderiv (𝓡 2) 𝓘(ℝ, ℂ) sphereDiffeomorph.symm p.2.1 v.2.1,
        mfderiv (𝓡 2) 𝓘(ℝ, ℂ) sphereDiffeomorph.symm p.2.2 v.2.2) := by
  change mfderiv triangleModel (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)))
    (Prod.map sphereDiffeomorph.symm (Prod.map sphereDiffeomorph.symm
      sphereDiffeomorph.symm)) p v = _
  rw [mfderiv_prodMap (sphereDiffeomorph.symm.mdifferentiable (by simp) _)
    ((sphereDiffeomorph.symm.mdifferentiable (by simp) _).prodMap
      (sphereDiffeomorph.symm.mdifferentiable (by simp) _)),
    mfderiv_prodMap (sphereDiffeomorph.symm.mdifferentiable (by simp) _)
      (sphereDiffeomorph.symm.mdifferentiable (by simp) _)]
  rfl

private theorem graphTriangleProductStructure_apply (p : TrineProduct)
    (v : TangentSpace triangleModel p) :
    triangleProductStructure p v =
      (TiltedTorus.sphereStructure p.1 v.1,
        TiltedTorus.sphereStructure p.2.1 v.2.1,
        TiltedTorus.sphereStructure p.2.2 v.2.2) := by
  have hcoords : sphereDiffeomorph = TiltedTorus.sphereCoordinates := by
    ext q
    rfl
  have hs (q : UnitSphere) (w : TangentSpace (𝓡 2) q) :
      Complex.I * (show ℂ from mfderiv (𝓡 2) 𝓘(ℝ, ℂ) sphereDiffeomorph.symm q w) =
        (show ℂ from mfderiv (𝓡 2) 𝓘(ℝ, ℂ) sphereDiffeomorph.symm q
          (TiltedTorus.sphereStructure q w)) := by
    have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply sphereDiffeomorph.symm
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) q w
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply] at h
    have hJ : SmoothAlmostComplexStructure.pullback sphereDiffeomorph.symm
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) =
          TiltedTorus.sphereStructure := by
      rw [hcoords]
      rfl
    rw [hJ] at h
    simpa only [smul_eq_mul] using h.symm
  apply (Floer.triangleCoordinates.isInvertible_mfderiv (by simp)).injective
  have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply Floer.triangleCoordinates
    (SmoothAlmostComplexStructure.ofComplexManifold TrineComplexCoordinates
      RiemannTrineProduct) p v
  change mfderiv triangleModel 𝓘(ℝ, TrineComplexCoordinates) Floer.triangleCoordinates p
    (triangleProductStructure p v) = _ at h
  rw [h, graphNestedCoordinates_mfderiv, graphNestedCoordinates_mfderiv,
    SmoothAlmostComplexStructure.ofComplexManifold_apply]
  apply Prod.ext
  · simpa only [Prod.smul_mk, smul_eq_mul] using hs p.1 v.1
  · apply Prod.ext
    · simpa only [Prod.smul_mk, smul_eq_mul] using hs p.2.1 v.2.1
    · simpa only [Prod.smul_mk, smul_eq_mul] using hs p.2.2 v.2.2


section Vertex

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ triangleModel)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Ψ" => graphVertexRegroupDiffeomorph G φ
local notation "R" => graphVertexRegroupLinear G φ

/-- The actual original round graph structure expressed in vertex coordinates. -/
def graphVertexGroupedStructure : SmoothAlmostComplexStructure Iᵥ (V → TrineProduct) :=
  SmoothAlmostComplexStructure.pullback (Ψ).symm (potentialProductStructure (Dart E))

theorem graphVertexRegroup_symm_mfderiv (y : V → TrineProduct) :
    mfderiv Iᵥ Iₛ (Ψ).symm y = (R).symm.toContinuousLinearEquiv.toContinuousLinearMap :=
  regroup_symm_derivative (R).toContinuousLinearEquiv Ψ (graphVertexRegroup_mfderiv G φ) y

/-- Every grouped vertex carries precisely the existing round trine structure. -/
theorem graphVertexGroupedStructure_apply (y : V → TrineProduct)
    (v : TangentSpace Iᵥ y) (t : V) :
    graphVertexGroupedStructure G φ y v t = triangleProductStructure (y t) (v t) := by
  have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply (Ψ).symm
    (potentialProductStructure (Dart E)) y v
  rw [graphVertexRegroup_symm_mfderiv] at h
  have h' := congrArg (fun w : Dart E → F ↦ (R) w t) h
  change (R) ((R).symm (graphVertexGroupedStructure G φ y v)) t = _ at h'
  rw [(R).apply_symm_apply] at h'
  rw [h', graphTriangleProductStructure_apply]
  change (potentialProductStructure (Dart E) ((Ψ).symm y) ((R).symm v)
      (vertexDartEquiv G φ (t, 0)),
    potentialProductStructure (Dart E) ((Ψ).symm y) ((R).symm v)
      (vertexDartEquiv G φ (t, 1)),
    potentialProductStructure (Dart E) ((Ψ).symm y) ((R).symm v)
      (vertexDartEquiv G φ (t, 2))) = _
  simp only [Native.Slice.Block.productStructure_apply]
  have hp := congrFun ((Ψ).apply_symm_apply y) t
  have hv := congrFun ((R).apply_symm_apply v) t
  have hp₀ := congrArg Prod.fst hp
  have hp₁ := congrArg (fun w : TrineProduct ↦ w.2.1) hp
  have hp₂ := congrArg (fun w : TrineProduct ↦ w.2.2) hp
  have hv₀ := congrArg Prod.fst hv
  have hv₁ := congrArg (fun w : F × F × F ↦ w.2.1) hv
  have hv₂ := congrArg (fun w : F × F × F ↦ w.2.2) hv
  change (Ψ).symm y (vertexDartEquiv G φ (t, 0)) = (y t).1 at hp₀
  change (Ψ).symm y (vertexDartEquiv G φ (t, 1)) = (y t).2.1 at hp₁
  change (Ψ).symm y (vertexDartEquiv G φ (t, 2)) = (y t).2.2 at hp₂
  change (R).symm v (vertexDartEquiv G φ (t, 0)) = (v t).1 at hv₀
  change (R).symm v (vertexDartEquiv G φ (t, 1)) = (v t).2.1 at hv₁
  change (R).symm v (vertexDartEquiv G φ (t, 2)) = (v t).2.2 at hv₂
  rw [hp₀, hp₁, hp₂, hv₀, hv₁, hv₂]

end Vertex

section Stage

variable {E : Type} [Fintype E]

local notation "I₂" => ModelWithCorners.prod (𝓡 2) (𝓡 2)
local notation "Iₑ" => ModelWithCorners.pi (fun _ : E ↦ I₂)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Ψ" => graphStageRegroupDiffeomorph (E := E)
local notation "R" => graphStageRegroupLinear (E := E)

/-- The actual original round graph structure expressed in edge coordinates. -/
def graphStageGroupedStructure : SmoothAlmostComplexStructure Iₑ (E → UnitSphere × UnitSphere) :=
  SmoothAlmostComplexStructure.pullback (Ψ).symm (potentialProductStructure (Dart E))

theorem graphStageRegroup_symm_mfderiv (y : E → UnitSphere × UnitSphere) :
    mfderiv Iₑ Iₛ (Ψ).symm y = (R).symm.toContinuousLinearEquiv.toContinuousLinearMap :=
  regroup_symm_derivative (R).toContinuousLinearEquiv Ψ graphStageRegroup_mfderiv y

/-- Every grouped edge carries precisely the existing round two-sphere structure. -/
theorem graphStageGroupedStructure_apply (y : E → UnitSphere × UnitSphere)
    (v : TangentSpace Iₑ y) (t : E) :
    graphStageGroupedStructure y v t =
      discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure (y t) (v t) := by
  have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply (Ψ).symm
    (potentialProductStructure (Dart E)) y v
  rw [graphStageRegroup_symm_mfderiv] at h
  have h' := congrArg (fun w : Dart E → F ↦ (R) w t) h
  change (R) ((R).symm (graphStageGroupedStructure y v)) t = _ at h'
  rw [(R).apply_symm_apply] at h'
  rw [h', discProductStructure_apply]
  change (potentialProductStructure (Dart E) ((Ψ).symm y) ((R).symm v) (t, false),
    potentialProductStructure (Dart E) ((Ψ).symm y) ((R).symm v) (t, true)) = _
  simp only [Native.Slice.Block.productStructure_apply]
  rfl

end Stage

end JainFirst.NativeInterface.V2
