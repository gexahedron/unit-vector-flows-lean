module

public import JainFirst.Native.BlockC2Building
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Native.SliceBlockGeometry
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Floer.DiscAnalysis
import all TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic

/-!
# Rejection of unstable actual sphere ghosts by the repaired V2 carrier

The repaired V2 carrier distinguishes sphere and disc weights and deduplicates
actual flags. These concrete product-complex spheres test the rejection of a
constant sphere with two nodes and a ghost with repeated flags. Sphere
stability requires three distinct special points, as in the already
integrated `Floer.MarkedDiscTree.Stable` and Frauenfelder--Zehmisch,
arXiv:1403.6139v2, PDF page 3. This file does not change the interface.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open scoped BigOperators ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private def factorSphereComplex (z : OnePoint ℂ) : Fin 3 → OnePoint ℂ :=
  fun i ↦ if i = 0 then z else (0 : ℂ)

private theorem factorSphereComplex_holomorphic :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) factorSphereComplex := by
  rw [← pi_self_model ℂ ℂ (Fin 3)]
  apply mdifferentiable_pi_iff.mpr
  intro i
  by_cases hi : i = 0
  · simp only [factorSphereComplex, hi, ite_true]
    exact mdifferentiable_id
  · simpa only [factorSphereComplex, hi, ite_false] using
      (mdifferentiable_const : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
        (fun _ : OnePoint ℂ ↦ ((0 : ℂ) : OnePoint ℂ)))

private def factorSphereMap : OnePoint ℂ → Fin 3 → UnitSphere :=
  (potentialSphereCoordinates (Fin 3)).symm ∘ factorSphereComplex

private theorem factorSphereMap_smooth :
    ContMDiff 𝓘(ℝ, ℂ) (sphereProductModel (Fin 3)) ∞ factorSphereMap := by
  apply (potentialSphereCoordinates (Fin 3)).symm.contMDiff.comp
  rw [← pi_self_model ℝ ℂ (Fin 3)]
  apply contMDiff_pi_iff.mpr
  intro i
  by_cases hi : i = 0
  · simp only [factorSphereComplex, hi, ite_true]
    exact contMDiff_id
  · simpa only [factorSphereComplex, hi, ite_false] using
      (contMDiff_const : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (fun _ : OnePoint ℂ ↦ ((0 : ℂ) : OnePoint ℂ)))

private theorem factorSphereMap_pseudoholomorphic (z : OnePoint ℂ) :
    IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (potentialProductStructure (Fin 3)) factorSphereMap z := by
  let F := potentialSphereCoordinates (Fin 3)
  let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) (Fin 3 → OnePoint ℂ)
  have hf : IsPseudoholomorphicAt
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J
      (F ∘ factorSphereMap) z := by
    have he : F ∘ factorSphereMap = factorSphereComplex := by
      funext w
      exact F.apply_symm_apply _
    rw [he]
    exact isPseudoholomorphicAt_ofComplexManifold_iff.mpr
      (factorSphereComplex_holomorphic z)
  have hF : IsPseudoholomorphicAt (potentialProductStructure (Fin 3)) J F
      (factorSphereMap z) :=
    isPseudoholomorphicAt_iff_mfderiv.mpr
      ⟨F.mdifferentiable (by simp) _, fun v ↦
        SmoothAlmostComplexStructure.mfderiv_pullback_apply F J _ v⟩
  exact hf.of_comp hF ((F.isInvertible_mfderiv (by simp)).injective)
    (factorSphereMap_smooth.mdifferentiable (by simp) _)

private def actualFactorSphere : HolomorphicSphere (potentialProductStructure (Fin 3)) := by
  refine ⟨factorSphereMap, factorSphereMap_smooth, fun z ↦ ?_⟩
  have hc : IsPseudoholomorphicAt
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ)
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      ((↑) : ℂ → OnePoint ℂ) z :=
    isPseudoholomorphicAt_ofComplexManifold_iff.mpr
      ((OnePoint.contMDiff_coe (𝕜 := ℂ)).mdifferentiable (by simp) z)
  have h := ((factorSphereMap_pseudoholomorphic (z : OnePoint ℂ)).comp hc).mfderiv_apply_commute
    (1 : ℂ)
  simpa only [SmoothAlmostComplexStructure.ofComplexManifold_apply, smul_eq_mul, mul_one,
    Function.comp_def]
    using h

private theorem actualFactorSphere_nonconstant :
    ∃ x y, actualFactorSphere.val x ≠ actualFactorSphere.val y := by
  refine ⟨((0 : ℂ) : OnePoint ℂ), OnePoint.infty, fun h ↦ ?_⟩
  have he := congrArg (fun p ↦ potentialSphereCoordinates (Fin 3) p 0) h
  have hzero : ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
    simpa only [actualFactorSphere, factorSphereMap, comp_apply,
      Diffeomorph.apply_symm_apply, factorSphereComplex, ite_true] using he
  exact OnePoint.coe_ne_infty (0 : ℂ) hzero

private def ghostSphere : HolomorphicSphere (potentialProductStructure (Fin 3)) :=
  ⟨fun _ ↦ actualFactorSphere.val ((0 : ℂ) : OnePoint ℂ), contMDiff_const,
    fun _ ↦ by simp [mfderiv_const]⟩

variable {t : ℝ}
  (D : NativeInterface.Geometry (form := sphereProductForm (Fin 3))
    (stripLabels (TiltedTorus.vertexTorus t) trine))

/-- Explicit full V2 data with a constant sphere carrying exactly two distinct nodes. -/
def twoNodeGhostData : NativeInterface.V2.FullBuildingData D
    (fun _ ↦ potentialProductStructure (Fin 3)) where
  edges := 2
  component := fun v ↦ if v = 0 then .sphere false _ ghostSphere
    else .sphere false _ actualFactorSphere
  parent := fun _ ↦ 0
  link := fun e ↦ if e = 0 then
    .node ((0 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ)
    else .node ((1 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ)

/-- The repaired V2 carrier rejects the actual two-node sphere ghost. -/
theorem twoNodeGhostData_not_valid : ¬(twoNodeGhostData D).Valid D
    (fun _ ↦ potentialProductStructure (Fin 3)) := by
  intro h
  have hc : ∃ x, ∀ w ∈ ((twoNodeGhostData D).component 0).source D
      (fun _ ↦ potentialProductStructure (Fin 3)),
      ((twoNodeGhostData D).component 0).map D
        (fun _ ↦ potentialProductStructure (Fin 3)) w = x := by
    refine ⟨actualFactorSphere.val ((0 : ℂ) : OnePoint ℂ), fun w _ ↦ ?_⟩
    simp only [twoNodeGhostData, ite_true, NativeInterface.V2.BuildingComponent.map,
      ghostSphere]
  have hs := h.2.2.2.2 0 hc
  have h₀₁ : ((0 : ℂ) : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) :=
    fun he ↦ (zero_ne_one : (0 : ℂ) ≠ 1) (OnePoint.coe_injective he)
  dsimp only [twoNodeGhostData] at hs
  norm_num [NativeInterface.V2.BuildingComponent.stabilityThreshold,
    NativeInterface.V2.BuildingComponent.ends, NativeInterface.V2.BuildingComponent.boundary,
    NativeInterface.V2.graphFlags, NativeInterface.V2.specialPointCount,
    List.ofFn_succ, h₀₁] at hs

/-- Three raw edges at a single actual ghost flag, before validation. -/
def repeatedNodeGhostData : NativeInterface.V2.FullBuildingData D
    (fun _ ↦ potentialProductStructure (Fin 3)) where
  edges := 3
  component := fun v ↦ if v = 0 then .sphere false _ ghostSphere
    else .sphere false _ actualFactorSphere
  parent := fun _ ↦ 0
  link := fun _ ↦ .node ((0 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ)

/-- The repaired V2 count rejects three edges repeating a single actual sphere flag. -/
theorem repeatedNodeGhostData_not_valid : ¬(repeatedNodeGhostData D).Valid D
    (fun _ ↦ potentialProductStructure (Fin 3)) := by
  intro h
  have hc : ∃ x, ∀ w ∈ ((repeatedNodeGhostData D).component 0).source D
      (fun _ ↦ potentialProductStructure (Fin 3)),
      ((repeatedNodeGhostData D).component 0).map D
        (fun _ ↦ potentialProductStructure (Fin 3)) w = x := by
    refine ⟨actualFactorSphere.val ((0 : ℂ) : OnePoint ℂ), fun w _ ↦ ?_⟩
    simp only [repeatedNodeGhostData, ite_true, NativeInterface.V2.BuildingComponent.map,
      ghostSphere]
  have hs := h.2.2.2.2 0 hc
  dsimp only [repeatedNodeGhostData] at hs
  norm_num [NativeInterface.V2.BuildingComponent.stabilityThreshold,
    NativeInterface.V2.BuildingComponent.ends, NativeInterface.V2.BuildingComponent.boundary,
    NativeInterface.V2.graphFlags, NativeInterface.V2.specialPointCount, List.ofFn_succ] at hs

/-- The repeated-node ghost has only one distinct root nodal point. -/
theorem repeatedNodeGhostData_root_flags :
    {p : OnePoint ℂ | ∃ (e : Fin (repeatedNodeGhostData D).edges) (q : OnePoint ℂ),
      (repeatedNodeGhostData D).parent e = 0 ∧
        (repeatedNodeGhostData D).link e = .node p q} = {((0 : ℂ) : OnePoint ℂ)} := by
  ext p
  simp [repeatedNodeGhostData]

end JainFirst.Native.Slice.Block
