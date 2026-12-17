module

public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
public import JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.NativeInterface.V2.Data

/-!
# Exact brane tangent planes in a spatial fibre chart

A smooth fibre chart preserving a plane in an embedded brane
differentiates into the brane's actual tangent. The reverse membership
follows from the injective derivative and the exact dimensions.
-/

public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- At an interior point of a brane-preserving fibre chart, the inverse of
the actual derivative reads exactly the brane tangent. -/
theorem spatialFiberBoundary_tangentAt
    (B : BraneData I M) [B.model.Boundaryless] [IsManifold B.model ∞ B.carrier]
    (hB : IsSmoothEmbedding B.model I ∞ B.embedding)
    (f : E → M) (Q : Submodule ℝ E) (r : ℝ)
    (hf : ContMDiffOn 𝓘(ℝ, E) I ∞ f (ball 0 r))
    (himage : ∀ q ∈ (Q : Set E) ∩ ball 0 r, f q ∈ B.support)
    (hDim : finrank ℝ Q = finrank ℝ B.modelSpace) {q : E}
    (hq : q ∈ Q) (hr : q ∈ ball 0 r)
    (e : E ≃L[ℝ] TangentSpace I (f q))
    (he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ, E) I f q) :
    ∀ v : TangentSpace I (f q), e.symm v ∈ Q ↔ B.TangentAt (f q) v := by
  obtain ⟨a, ha⟩ := himage q ⟨hq, hr⟩
  let P : Submodule ℝ E := B.tangent a
  let e₀ : E ≃L[ℝ] E := e
  have hfm : ContMDiffAt 𝓘(ℝ, E) I ∞ f q :=
    (hf q hr).contMDiffAt (isOpen_ball.mem_nhds hr)
  have hmap : Q.map e₀.toLinearMap ≤ P := by
    rintro _ ⟨w, hw, rfl⟩
    let η (t : ℝ) : E := q + t • w
    have hη : HasFDerivAt η ((1 : ℝ →L[ℝ] ℝ).smulRight w) 0 :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const w).const_add q
    have hηs : ContDiff ℝ ∞ η := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hη₀ : η 0 = q := by simp [η]
    let g : ℝ → M := f ∘ η
    have hg : ContMDiffAt 𝓘(ℝ) I ∞ g 0 :=
      (hη₀.symm ▸ hfm).comp 0 hηs.contDiffAt.contMDiffAt
    have hg₀ : g 0 = B.embedding a := by
      change f (η 0) = _
      rw [hη₀, ha]
    have hgrange : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ range B.embedding := by
      have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), η t ∈ ball 0 r :=
        hηs.continuous.continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (hη₀.symm ▸ hr))
      filter_upwards [hnear] with t ht
      exact himage _ ⟨Q.add_mem hq (Q.smul_mem t hw), ht⟩
    obtain ⟨c, hc, hc₀, hic⟩ := IsImmersionAt.exists_contMDiffAt_comp_eventuallyEq
      (hB.isImmersion.isImmersionAt a) hB.isEmbedding hg hg₀ hgrange
    have hder := hic.mfderiv_eq (I := 𝓘(ℝ)) (I' := I)
    rw [mfderiv_comp _ (hc₀.symm ▸ (hB.isImmersion.contMDiff a).mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)), hc₀] at hder
    have hgD : mfderiv 𝓘(ℝ) I g 0 1 = e w := by
      rw [mfderiv_comp 0 (hη₀.symm ▸ hfm.mdifferentiableAt (by simp))
        hη.hasMFDerivAt.mdifferentiableAt]
      change (mfderiv 𝓘(ℝ, E) I f (η 0)) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η 0 1) = _
      have hηV : (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) η 0 1 : E) = w := by
        rw [mfderiv_eq_fderiv, hη.fderiv]
        change (1 : ℝ) • w = w
        exact one_smul ℝ w
      have h₁ := congrArg (fun v : E ↦ (mfderiv 𝓘(ℝ, E) I f (η 0) v : E)) hηV
      have h₂ := congrArg (fun z : E ↦ (mfderiv 𝓘(ℝ, E) I f z w : E)) hη₀
      exact h₁.trans (h₂.trans (DFunLike.congr_fun he w).symm)
    refine ⟨mfderiv 𝓘(ℝ) B.model c 0 1, ?_⟩
    exact (DFunLike.congr_fun hder (1 : ℝ)).trans hgD
  have hRank : finrank ℝ P = finrank ℝ B.modelSpace :=
    (LinearEquiv.ofInjective
      (mfderiv B.model I B.embedding a).toLinearMap
      (hB.isImmersion.mfderiv_injective (by simp) a)).finrank_eq.symm
  have hEq : Q.map e₀.toLinearMap = P := by
    apply Submodule.eq_of_le_of_finrank_le hmap
    rw [e₀.toLinearEquiv.finrank_map_eq, hRank, hDim]
  intro v
  rw [tangentAt_iff_mem_tangent B hB.isEmbedding.injective a ha]
  change e₀.symm v ∈ Q ↔ v ∈ P
  rw [← hEq]
  constructor
  · intro hv
    exact ⟨e₀.symm v, hv, e₀.apply_symm_apply v⟩
  · rintro ⟨w, hw, rfl⟩
    change e₀.symm (e₀ w) ∈ Q
    rwa [e₀.symm_apply_apply]

end JainFirst.Floer.V4
