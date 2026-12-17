module

public import JainFirst.Pairwise.TrineGlobalEmbeddings
public import JainFirst.Pairwise.StripNativeLabelledClass
import TauCeti.Geometry.Manifold.Diffeomorph.ChartLinear
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import all TauCeti.Geometry.Manifold.ModelTransport.Finrank
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-! Smooth embedded structures on the two actual labels of the native trine pair. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "T" => (Circle × (Circle × Circle))
local notation "W" => (EuclideanSpace ℝ (Fin 1) ×
  (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
local notation "IW" => 𝓘(ℝ, W)

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩

local instance : ChartedSpace W T :=
  inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1))
    (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))) T)

private theorem productTorusModel_eq :
    (𝓡 1).prod ((𝓡 1).prod (𝓡 1)) = IW := by
  rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod]

private theorem torus_finrank : Module.finrank ℝ W = Module.finrank ℝ (Fin 3 → ℝ) := by
  simp [Module.finrank_prod]

private def torusToLabel : T ≃ₜ globalEquators :=
  globalTorusParam_lagrangian.isSmoothEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_globalTorusParam)

private theorem torusToLabel_val (p : T) : (torusToLabel p : TrineProduct) = globalTorusParam p := rfl

@[instance_reducible] private def equatorProductCharts : ChartedSpace W globalEquators :=
  Homeomorph.pullbackChartedSpace (H := W) torusToLabel.symm

attribute [local instance] equatorProductCharts

private theorem isManifold_torus : IsManifold IW ∞ T := by
  rw [← productTorusModel_eq]
  have : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) (by simp)
  have : IsManifold ((𝓡 1).prod (𝓡 1)) ∞ (Circle × Circle) :=
    IsManifold.prod Circle Circle
  exact IsManifold.prod Circle (Circle × Circle)

/-- The product circle atlas transported to the literal equator label and recharted on
the same three-dimensional model as the trine. -/
@[instance_reducible] def globalEquatorCharts : ChartedSpace (Fin 3 → ℝ) globalEquators :=
  ChartedSpace.ofFinrankEq globalEquators torus_finrank

theorem globalEquatorCharts_isManifold :
    letI := globalEquatorCharts
    IsManifold Iₜ ∞ globalEquators := by
  have := isManifold_torus
  have : IsManifold IW ∞ globalEquators := torusToLabel.symm.pullback_isManifold IW ∞
  exact (ContinuousLinearEquiv.ofFinrankEq torus_finrank).toDiffeomorph.isManifold_chartedSpaceComp _

private def torusLabelDiffeomorph :
    letI := globalEquatorCharts
    T ≃ₘ⟮IW, Iₜ⟯ globalEquators := by
  let := globalEquatorCharts
  refine torusToLabel.toDiffeomorphOfChartAt (ContinuousLinearEquiv.ofFinrankEq torus_finrank)
    (fun p ↦ Filter.Eventually.of_forall fun q ↦ ?_) ∞
  rw [show chartAt (Fin 3 → ℝ) (torusToLabel p) =
      chartAt W (torusToLabel p) ≫ₕ
        (ContinuousLinearEquiv.ofFinrankEq torus_finrank).toHomeomorph.toOpenPartialHomeomorph from
      ChartedSpace.chartAt_ofFinrankEq torus_finrank _]
  rw [show chartAt W (torusToLabel p) =
      torusToLabel.symm.transOpenPartialHomeomorph (chartAt W (torusToLabel.symm (torusToLabel p))) from
      Homeomorph.pullbackChartedSpace_chartAt _ _]
  change (ContinuousLinearEquiv.ofFinrankEq torus_finrank)
    (chartAt W (torusToLabel.symm (torusToLabel p)) (torusToLabel.symm (torusToLabel q))) = _
  rw [torusToLabel.symm_apply_apply, torusToLabel.symm_apply_apply]

private theorem globalEquator_val_eq :
    letI := globalEquatorCharts
    (Subtype.val : globalEquators → TrineProduct) = globalTorusParam ∘ torusLabelDiffeomorph.symm := by
  let := globalEquatorCharts
  funext p
  have he : (torusLabelDiffeomorph : T → globalEquators) = torusToLabel := by
    simp only [torusLabelDiffeomorph, Homeomorph.coe_toDiffeomorphOfChartAt]
  change p.val = globalTorusParam (torusLabelDiffeomorph.symm p)
  rw [← torusToLabel_val, ← he, torusLabelDiffeomorph.apply_symm_apply]

private theorem globalEquator_val_isSmoothEmbedding :
    letI := globalEquatorCharts
    IsSmoothEmbedding Iₜ I₃ ∞ (Subtype.val : globalEquators → TrineProduct) := by
  let := globalEquatorCharts
  have := isManifold_torus
  have := globalEquatorCharts_isManifold
  have h : IsSmoothEmbedding IW I₃ ∞ globalTorusParam := by
    rw [← productTorusModel_eq]
    exact globalTorusParam_lagrangian.isSmoothEmbedding
  rw [globalEquator_val_eq]
  refine ⟨(h.contMDiff.comp torusLabelDiffeomorph.symm.contMDiff).isImmersion_of_injective_mfderiv
    (by simp) fun p ↦ ?_, h.isEmbedding.comp torusLabelDiffeomorph.symm.toHomeomorph.isEmbedding⟩
  rw [mfderiv_comp p (h.contMDiff.mdifferentiableAt (by simp))
    (torusLabelDiffeomorph.symm.mdifferentiable (by simp) p)]
  exact (h.isImmersion.mfderiv_injective (by simp) _).comp
    ((torusLabelDiffeomorph.symm.isLocalDiffeomorph p).isInvertible_mfderiv (by simp)).injective

private theorem globalEquator_val_mpullback_eq_zero :
    letI := globalEquatorCharts
    mpullback Iₜ I₃ (Subtype.val : globalEquators → TrineProduct) trineProductForm.val = 0 := by
  let := globalEquatorCharts
  have := isManifold_torus
  have := globalEquatorCharts_isManifold
  have h : ContMDiff IW I₃ ∞ globalTorusParam := by
    rw [← productTorusModel_eq]
    exact globalTorusParam_lagrangian.isImmersion.contMDiff
  have hω : mpullback IW I₃ globalTorusParam trineProductForm.val = 0 := by
    rw [← productTorusModel_eq]
    have hIso := (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero
      globalTorusParam_lagrangian.isImmersion.contMDiff).mp
      globalTorusParam_lagrangian.isLagrangianMap.isIsotropicMap
    simpa only [SmoothForm.coe_mpullback, Submodule.coe_zero] using congrArg Subtype.val hIso
  rw [globalEquator_val_eq, mpullback_comp (torusLabelDiffeomorph.symm.mdifferentiable (by simp))
    (h.mdifferentiable (by simp)), hω, mpullback_zero]

/-- The actual two labels in the order used by the native strip area evaluation. -/
@[instance_reducible] def trineLabelCharts (j : Fin 2) :
    ChartedSpace (Fin 3 → ℝ) (nativeTwoLabels globalTrine globalEquators j) := by
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun k ↦ k.elim0) i) j
  · exact trineLevelChartedSpace
  · exact globalEquatorCharts

theorem trineLabel_isManifold (j : Fin 2) :
    letI := trineLabelCharts j
    IsManifold Iₜ ∞ (nativeTwoLabels globalTrine globalEquators j) := by
  fin_cases j
  · exact trineLevelIsManifold
  · exact globalEquatorCharts_isManifold

theorem trineLabel_sigmaCompact (j : Fin 2) :
    SigmaCompactSpace (nativeTwoLabels globalTrine globalEquators j) := by
  fin_cases j
  · exact inferInstanceAs (SigmaCompactSpace TrineLevel)
  · have : CompactSpace globalEquators := isCompact_iff_compactSpace.mp isCompact_globalEquators
    exact inferInstanceAs (SigmaCompactSpace globalEquators)

theorem trineLabel_isSmoothEmbedding (j : Fin 2) :
    letI := trineLabelCharts j
    IsSmoothEmbedding Iₜ I₃ ∞ (Subtype.val : nativeTwoLabels globalTrine globalEquators j → TrineProduct) := by
  fin_cases j
  · exact isLagrangianEmbedding_trineLevel.isSmoothEmbedding
  · exact globalEquator_val_isSmoothEmbedding

theorem trineLabel_mpullback_eq_zero (j : Fin 2) :
    letI := trineLabelCharts j
    mpullback Iₜ I₃ (Subtype.val : nativeTwoLabels globalTrine globalEquators j → TrineProduct)
      trineProductForm.val = 0 := by
  fin_cases j
  · change mpullback Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct) trineProductForm.val = 0
    have hIso := (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero
      isLagrangianEmbedding_trineLevel.isImmersion.contMDiff).mp
      isLagrangianEmbedding_trineLevel.isLagrangianMap.isIsotropicMap
    simpa only [SmoothForm.coe_mpullback, Submodule.coe_zero] using congrArg Subtype.val hIso
  · exact globalEquator_val_mpullback_eq_zero

end JainFirst.Pairwise.TrineAmbient
