module

public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundary
import all JainFirst.NativeInterface.V2.Data
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension

/-!
# A brane-preserving fibre restriction has relatively open image

A local smooth brane lift of the fibre restriction has injective derivative.
Equal dimensions give a local inverse in the actual brane carrier.
-/

public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]

/-- The plane ball fills a neighbourhood inside the literal brane support
at each of its fibre points. -/
theorem spatialFiberBoundary_image_mem_nhdsWithin
    (B : BraneData I M) [B.model.Boundaryless] [IsManifold B.model ∞ B.carrier]
    [FiniteDimensional ℝ B.modelSpace] (hB : IsSmoothEmbedding B.model I ∞ B.embedding)
    (f : E → M) (Q : Submodule ℝ E) (r : ℝ)
    (hf : ContMDiffOn 𝓘(ℝ, E) I ∞ f (ball 0 r))
    (himage : ∀ q ∈ (Q : Set E) ∩ ball 0 r, f q ∈ B.support)
    (hDim : finrank ℝ Q = finrank ℝ B.modelSpace) {q : E}
    (hq : q ∈ Q) (hr : q ∈ ball 0 r)
    (hVert : Injective (mfderiv 𝓘(ℝ, E) I f q)) :
    f '' ((Q : Set E) ∩ ball 0 r) ∈ 𝓝[B.support] (f q) := by
  obtain ⟨a, ha⟩ := himage q ⟨hq, hr⟩
  let x : Q := ⟨q, hq⟩
  let i : Q → E := Q.subtypeL
  have hi : ContMDiff 𝓘(ℝ, Q) 𝓘(ℝ, E) ∞ i := Q.subtypeL.contDiff.contMDiff
  have hfx : ContMDiffAt 𝓘(ℝ, E) I ∞ f q :=
    (hf q hr).contMDiffAt (isOpen_ball.mem_nhds hr)
  have hg : ContMDiffAt 𝓘(ℝ, Q) I ∞ (f ∘ i) x := hfx.comp x hi.contMDiffAt
  have hBall : ∀ᶠ w in 𝓝 x, i w ∈ ball (0 : E) r :=
    hi.continuous.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (show i x ∈ ball (0 : E) r from hr))
  have hrange : ∀ᶠ w in 𝓝 x, (f ∘ i) w ∈ range B.embedding := by
    filter_upwards [hBall] with w hw
    exact himage (i w) ⟨w.property, hw⟩
  obtain ⟨c, hc, hca, hEq⟩ := IsImmersionAt.exists_contMDiffAt_comp_eventuallyEq
    (hB.isImmersion.isImmersionAt a) hB.isEmbedding hg ha.symm hrange
  have hiD : mfderiv 𝓘(ℝ, Q) 𝓘(ℝ, E) i x = Q.subtypeL := by
    rw [mfderiv_eq_fderiv, Q.subtypeL.fderiv]
    ext v
    rfl
  have hBdiff : MDifferentiableAt B.model I B.embedding (c x) :=
    hca.symm ▸ (hB.isImmersion.contMDiff a).mdifferentiableAt (by simp)
  have hD := hEq.mfderiv_eq (I := 𝓘(ℝ, Q)) (I' := I)
  rw [mfderiv_comp x hBdiff (hc.mdifferentiableAt (by simp)), hca,
    mfderiv_comp x (hfx.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp)), hiD] at hD
  have hcInj : Injective (mfderiv 𝓘(ℝ, Q) B.model c x) := by
    intro y z hy
    have happ (w : Q) :
        mfderiv B.model I B.embedding a (mfderiv 𝓘(ℝ, Q) B.model c x w) =
          mfderiv 𝓘(ℝ, E) I f q (w : E) := DFunLike.congr_fun hD w
    apply Subtype.ext
    exact hVert ((happ y).symm.trans ((congrArg (mfderiv B.model I B.embedding a) hy).trans (happ z)))
  have hc₁ : ContMDiffAt 𝓘(ℝ, Q) B.model 1 c x := hc.of_le (by simp)
  obtain ⟨U, hU, hcU⟩ := (contMDiffAt_iff_contMDiffOn_nhds (n := 1) (by simp)).mp hc₁
  obtain ⟨O, hOU, hOo, hxO⟩ := _root_.mem_nhds_iff.mp hU
  have hLocal := isLocalDiffeomorphAt_of_injective_mfderiv (hcU.mono hOU) hOo hxO
    BoundarylessManifold.isInteriorPoint le_rfl hcInj hDim
  let ψ := hLocal.localInverse
  have haψ : a ∈ ψ.source := by
    simpa only [hca] using hLocal.localInverse_mem_source
  have hψa : ψ a = x := by
    simpa only [hca] using hLocal.localInverse_left_inv hLocal.localInverse_mem_target
  have hCont : ContinuousAt (fun y : B.carrier ↦ ψ y) a := by
    simpa only [hca] using hLocal.continuousAt_localInverse
  have hNear : ∀ᶠ y in 𝓝 a, ψ y ∈ {v : Q | i v ∈ ball (0 : E) r ∧
      B.embedding (c v) = f (i v)} := by
    apply hCont.preimage_mem_nhds
    rw [hψa]
    filter_upwards [hBall, hEq] with v hv he
    exact ⟨hv, he⟩
  rw [← ha]
  change f '' ((Q : Set E) ∩ ball 0 r) ∈ 𝓝[range B.embedding] (B.embedding a)
  rw [← hB.isEmbedding.isInducing.map_nhds_eq]
  change ∀ᶠ y in 𝓝 a, B.embedding y ∈ f '' ((Q : Set E) ∩ ball 0 r)
  filter_upwards [ψ.open_source.mem_nhds haψ, hNear] with y hy hy'
  have hcy : c (ψ y) = y := hLocal.localInverse_right_inv hy
  exact ⟨i (ψ y), ⟨(ψ y).property, hy'.1⟩, hy'.2.symm.trans (congrArg B.embedding hcy)⟩

end JainFirst.Floer.V4
