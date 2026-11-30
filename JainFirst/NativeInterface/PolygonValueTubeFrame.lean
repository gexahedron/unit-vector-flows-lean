module

public import JainFirst.NativeInterface.PolygonValueTube
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! Smooth sections in the actual off-shell polygon frame follow from the
tangent map of its geometric tube, also at the original boundary. -/

public noncomputable section

open Bundle Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : Domain n} {S : SobolevData} {F : Fin (n + 1) → ℂ → Submodule ℝ E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : PolygonValueTube (I := I) (M := M) d S F p)
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "W" => PolygonW1p S d F p

omit [IsManifold I ∞ M] in
private theorem mfderivWithin_tube_vertical (w : ℂ) (hw : w ∈ d.surface) (a v : E) :
    mfderivWithin 𝓘(ℝ, ℂ × E) I T.tube (d.surface ×ˢ univ) (w, a) (0, v) =
      mfderiv 𝓘(ℝ, E) I (fun b ↦ T.tube (w, b)) a v := by
  have hv : HasFDerivAt (fun b : E ↦ (w, b)) (ContinuousLinearMap.inr ℝ ℂ E) a :=
    (hasFDerivAt_const w a).prodMk (hasFDerivAt_id a)
  have hc := mfderivWithin_comp a
    (T.tube_smooth.mdifferentiableOn (by simp) (w, a) ⟨hw, mem_univ _⟩)
    hv.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    (fun _ _ ↦ ⟨hw, mem_univ _⟩) (uniqueMDiffWithinAt_univ (I := 𝓘(ℝ, E)) (x := a))
  rw [mfderivWithin_univ, mfderivWithin_univ, mfderiv_eq_fderiv, hv.fderiv] at hc
  exact (DFunLike.congr_fun hc v).symm

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The actual model vectors give smooth sections via the inverse frame
along every literal smooth raw-jet state. -/
theorem contMDiffOn_frame_symm_apply {U : Set P} {b : W × P} (hb : b ∈ T.region U)
    (ξ η : ℂ → E) (hξ : ContDiffOn ℝ ∞ ξ d.surface) (hη : ContDiffOn ℝ ∞ η d.surface)
    (hreal : (b.1.val : ℂ → E × E × E) =ᵐ[S.measure] weightedJet S d ξ) :
    ContMDiffOn 𝓘(ℝ, ℂ) I.tangent ∞
      (fun w ↦ TotalSpace.mk' E (T.map b.1 w) ((T.frame b.1 w).symm (η w))) d.surface := by
  let I' := 𝓘(ℝ, ℂ × E)
  have hArg' : ContMDiffOn 𝓘(ℝ, ℂ) I'.tangent ∞
      (fun w ↦ (⟨(w, ξ w), (0, η w)⟩ : TangentBundle I' (ℂ × E))) d.surface := by
    have h₁ : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (fun w : ℂ ↦ (w, ξ w)) d.surface :=
      (contDiffOn_id.prodMk hξ).contMDiffOn
    have h₂ : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (fun w : ℂ ↦ ((0 : ℂ), η w)) d.surface :=
      (contDiffOn_const.prodMk hη).contMDiffOn
    have h := h₁.prodMk h₂
    rw [chartedSpaceSelf_prod] at h
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := I')).comp_contMDiffOn h
  have hU : UniqueMDiffOn I' (d.surface ×ˢ (univ : Set E)) :=
    (d.uniqueDiffOn_surface.prod uniqueDiffOn_univ).uniqueMDiffOn
  have htan := T.tube_smooth.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU
  have h := htan.comp hArg' (fun w hw ↦ (show (w, ξ w) ∈ d.surface ×ˢ (univ : Set E) from
    ⟨hw, mem_univ _⟩))
  refine h.congr fun w hw ↦ ?_
  have hval : T.valueAt b.1 w = ξ w :=
    (T.valueAt_eq hw b.1).trans (T.read_realizes ξ b.1 hξ hreal ⟨w, hw⟩)
  have hball := T.valueAt_ball hb hw
  rw [T.frame_eq hball, ContinuousLinearEquiv.symm_symm]
  change (⟨T.tube (w, T.valueAt b.1 w), T.vertical w _ hball (η w)⟩ : TangentBundle I M) =
    ⟨T.tube (w, ξ w), mfderivWithin I' I T.tube (d.surface ×ˢ univ) (w, ξ w) (0, η w)⟩
  have hd := DFunLike.congr_fun (T.vertical_eq w (T.valueAt b.1 w) hball) (η w)
  rw [show T.vertical w (T.valueAt b.1 w) hball (η w) =
      mfderiv 𝓘(ℝ, E) I (fun a ↦ T.tube (w, a)) (T.valueAt b.1 w) (η w) from hd,
    hval, mfderivWithin_tube_vertical T w hw]

end JainFirst.NativeInterface.PolygonValueTube
