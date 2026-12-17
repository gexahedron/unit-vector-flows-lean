module

public import JainFirst.NativeInterface.V2.Strips
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.Floer.Strip
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Longitudinal differentiation along the actual brane

A smooth path in an embedded brane lifts smoothly through its given
embedding. The horizontal derivative of a closed strip is the derivative
of its horizontal path, including at both boundary times.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "Point" => (ℝ × ℝ)

omit [IsManifold I ∞ M] in
/-- The derivative along an actual smooth curve in a brane support lies
in its literal embedded tangent space. -/
theorem BraneData.tangentAt_of_smooth_curve (B : BraneData I M)
    (hEmb : IsSmoothEmbedding B.model I ∞ B.embedding)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hRange : ∀ t : ℝ, γ t ∈ B.support) (s : ℝ) :
    B.TangentAt (γ s) (mfderiv 𝓘(ℝ) I γ s (1 : ℝ)) := by
  classical
  let η (t : ℝ) := (hRange t).choose
  have hη (t : ℝ) : B.embedding (η t) = γ t := (hRange t).choose_spec
  have hComp : B.embedding ∘ η = γ := funext hη
  have hηs : ContMDiff 𝓘(ℝ) B.model ∞ η :=
    (hEmb.contMDiff_iff_comp).2 (hComp.symm ▸ hγ)
  have hD := mfderiv_comp s (hEmb.contMDiff.mdifferentiableAt (by simp))
    (hηs.mdifferentiableAt (by simp))
  rw [hComp] at hD
  have hD' : (mfderiv 𝓘(ℝ) I γ s 1 : E) =
      mfderiv B.model I B.embedding (η s) (mfderiv 𝓘(ℝ) B.model η s 1) :=
    DFunLike.congr_fun hD (1 : ℝ)
  refine ⟨η s, hη s, ?_⟩
  change (mfderiv 𝓘(ℝ) I γ s 1 : E) ∈ (B.tangent (η s) : Submodule ℝ E).map (LinearMap.id : E →ₗ[ℝ] E)
  rw [Submodule.map_id, hD']
  exact ⟨mfderiv 𝓘(ℝ) B.model η s 1, rfl⟩

omit [IsManifold I ∞ M] in
/-- At any closed-strip time where the entire horizontal curve lies in
the brane, its genuine within-strip longitudinal derivative is tangent. -/
theorem BraneData.tangentAt_of_strip_longitudinal (B : BraneData I M)
    (hEmb : IsSmoothEmbedding B.model I ∞ B.embedding)
    {u : Point → M} (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ u Floer.closedStrip)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hRange : ∀ s : ℝ, u (s, t) ∈ B.support) (s : ℝ) :
    B.TangentAt (u (s, t)) (mfderivWithin 𝓘(ℝ, Point) I u Floer.closedStrip (s, t) (1, 0)) := by
  let line (r : ℝ) : Point := (r, t)
  have hLine : MapsTo line univ Floer.closedStrip := fun _ _ ↦ ht
  have hLines : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Point) ∞ line :=
    (show ContDiff ℝ ∞ line from contDiff_id.prodMk contDiff_const).contMDiff
  have hγ : ContMDiff 𝓘(ℝ) I ∞ (u ∘ line) :=
    contMDiffOn_univ.mp (hu.comp hLines.contMDiffOn hLine)
  have h := B.tangentAt_of_smooth_curve hEmb hγ hRange s
  let L : ℝ →L[ℝ] Point := (ContinuousLinearMap.id ℝ ℝ).prod 0
  have hf : HasFDerivAt line L s := (hasFDerivAt_id s).prodMk (hasFDerivAt_const t s)
  have hfM : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Point) line s L := hf.hasMFDerivAt
  have hDu : HasMFDerivWithinAt 𝓘(ℝ, Point) I u Floer.closedStrip (s, t)
      (mfderivWithin 𝓘(ℝ, Point) I u Floer.closedStrip (s, t)) :=
    (hu.mdifferentiableOn (by simp) (s, t) ht).hasMFDerivWithinAt
  have hD := hDu.comp s hfM.hasMFDerivWithinAt hLine
  let D : Point →L[ℝ] E := mfderivWithin 𝓘(ℝ, Point) I u Floer.closedStrip (s, t)
  have hD' : (mfderiv 𝓘(ℝ) I (u ∘ line) s (1 : ℝ) : E) = D (L 1) :=
    congrArg (fun A : ℝ →L[ℝ] E ↦ A (1 : ℝ)) (hasMFDerivWithinAt_univ.mp hD).mfderiv
  rw [hD'] at h
  change B.TangentAt (u (s, t)) (D (L 1)) at h
  rw [show L (1 : ℝ) = (1, 0) from rfl] at h
  exact h

end JainFirst.NativeInterface.V2

