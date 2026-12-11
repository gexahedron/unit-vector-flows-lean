module

public import JainFirst.NativeInterface.V2.Data
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension
import all JainFirst.NativeInterface.V2.Data

/-!
# Intrinsic brane tangents from locally equal embedded supports

Smooth embeddings with the same support near a physical point have the same
tangent vectors there, even when their carriers, models and records differ.
The proof lifts one original embedding locally through the other and
differentiates that actual factorization.

The smooth-embedding hypotheses are essential geometric inputs. Equality of
sets alone is not treated as equality of BraneData or of arbitrary tangent
presentations. No compactness, dimension identity or boundaryless hypothesis
is added to the local factorization theorem.

Uncompiled source candidate.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]

private theorem tangentAt_imp_of_support_subsetOn
    (B₀ B₁ : BraneData I M)
    (hB₀ : IsSmoothEmbedding B₀.model I ∞ B₀.embedding)
    (hB₁ : IsSmoothEmbedding B₁.model I ∞ B₁.embedding)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hSupport : ∀ y ∈ U, y ∈ B₀.support → y ∈ B₁.support)
    (v : TangentSpace I x) (hv : B₀.TangentAt x v) :
    B₁.TangentAt x v := by
  obtain ⟨a, ha, hv⟩ := hv
  have haU : B₀.embedding a ∈ U := ha.symm ▸ hx
  obtain ⟨b, hb⟩ := hSupport (B₀.embedding a) haU ⟨a, rfl⟩
  have hSmooth : ContMDiffAt B₀.model I ∞ B₀.embedding a :=
    hB₀.isImmersion.contMDiff a
  have hRange : ∀ᶠ q in 𝓝 a, B₀.embedding q ∈ range B₁.embedding := by
    filter_upwards [hSmooth.continuousAt.preimage_mem_nhds (hU.mem_nhds haU)]
      with q hq
    exact hSupport (B₀.embedding q) hq ⟨q, rfl⟩
  obtain ⟨τ, hτ, hτa, hFactor⟩ :=
    IsImmersionAt.exists_contMDiffAt_comp_eventuallyEq
      (hB₁.isImmersion.isImmersionAt b) hB₁.isEmbedding hSmooth hb.symm hRange
  have hDerivative := hFactor.mfderiv_eq (I := B₀.model) (I' := I)
  rw [mfderiv_comp a
    (hτa.symm ▸ (hB₁.isImmersion.contMDiff b).mdifferentiableAt (by simp))
    (hτ.mdifferentiableAt (by simp)), hτa] at hDerivative
  change (v : E) ∈ (B₀.tangent a : Submodule ℝ E).map
    (LinearMap.id : E →ₗ[ℝ] E) at hv
  rw [Submodule.map_id] at hv
  obtain ⟨w, hw⟩ := hv
  refine ⟨b, hb.trans ha, ?_⟩
  change (v : E) ∈ (B₁.tangent b : Submodule ℝ E).map
    (LinearMap.id : E →ₗ[ℝ] E)
  rw [Submodule.map_id]
  refine ⟨mfderiv B₀.model B₁.model τ a w, ?_⟩
  exact (DFunLike.congr_fun hDerivative w).trans hw

/-- Equality of the actual embedded supports on a neighborhood identifies
their tangent vectors at the same physical point. It does not identify the
brane records or their parameter spaces. -/
theorem BraneData.tangentAt_iff_of_support_eqOn
    (B₀ B₁ : BraneData I M)
    (hB₀ : IsSmoothEmbedding B₀.model I ∞ B₀.embedding)
    (hB₁ : IsSmoothEmbedding B₁.model I ∞ B₁.embedding)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hSupport : ∀ y ∈ U, y ∈ B₀.support ↔ y ∈ B₁.support)
    (v : TangentSpace I x) :
    B₀.TangentAt x v ↔ B₁.TangentAt x v := by
  constructor
  · exact tangentAt_imp_of_support_subsetOn B₀ B₁ hB₀ hB₁ hU hx
      (fun y hy ↦ (hSupport y hy).1) v
  · exact tangentAt_imp_of_support_subsetOn B₁ B₀ hB₁ hB₀ hU hx
      (fun y hy ↦ (hSupport y hy).2) v

/-- Global support equality is a convenient specialization of the local
intrinsic tangent statement. Smooth embeddedness of both original records
remains an explicit geometric requirement. -/
theorem BraneData.tangentAt_iff_of_support_eq
    (B₀ B₁ : BraneData I M)
    (hB₀ : IsSmoothEmbedding B₀.model I ∞ B₀.embedding)
    (hB₁ : IsSmoothEmbedding B₁.model I ∞ B₁.embedding)
    (hSupport : B₀.support = B₁.support)
    (x : M) (v : TangentSpace I x) :
    B₀.TangentAt x v ↔ B₁.TangentAt x v := by
  apply BraneData.tangentAt_iff_of_support_eqOn B₀ B₁ hB₀ hB₁
    isOpen_univ (mem_univ x)
  intro y _
  rw [hSupport]

end JainFirst.NativeInterface.V2
