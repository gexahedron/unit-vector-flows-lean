module

public import JainFirst.Pairwise.NativeOutgoingCollar

@[expose] public noncomputable section

open Set Topology Filter TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

/-- A graph of an actual differential in the global trace area coordinates. -/
def exactTraceGraph (F : ℝ → ℝ) (σ : ℝ) (ν : ℂ) (f : TraceBase → ℝ) :
    TraceBase → ℂ × ℂ := graphAreaChart F σ ν ∘ differentialGraph f

def nativeExactTraceGraph (U : Opens TraceBase) (F : ℝ → ℝ)
    (σ : ℝ) (ν : ℂ) (f : TraceBase → ℝ) (z : U) : ℂ × ℂ :=
  exactTraceGraph F σ ν f z

theorem contDiffAt_exactTraceGraph {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (σ : ℝ) (ν : ℂ) {f : TraceBase → ℝ} {z : TraceBase}
    (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (exactTraceGraph F σ ν f) z :=
  (contDiff_graphAreaChart hF σ ν).contDiffAt.comp z
    (contDiffAt_differentialGraph hf)

theorem contMDiff_nativeExactTraceGraph (U : Opens TraceBase)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (σ : ℝ) (ν : ℂ)
    {f : TraceBase → ℝ} (hf : ∀ z ∈ U, ContDiffAt ℝ ∞ f z) :
    ContMDiff 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (nativeExactTraceGraph U F σ ν f) := by
  intro z
  have hg := contDiffAt_exactTraceGraph hF σ ν (hf z z.property)
  exact (hg.fst.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt).prodMk
    (hg.snd.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt)

theorem nativeExactTraceGraph_isEmbedding (U : Opens TraceBase)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (σ : ℝ)
    {ν : ℂ} (hν : ν ≠ 0) {f : TraceBase → ℝ}
    (hf : ∀ z ∈ U, ContDiffAt ℝ ∞ f z) :
    Topology.IsEmbedding (nativeExactTraceGraph U F σ ν f) :=
  (graphAreaDiffeomorph hF σ ν hν).toHomeomorph.isEmbedding.comp
    (differentialGraph_isEmbedding hf)

theorem exactTraceGraph_fderiv_injective {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (σ : ℝ) {ν : ℂ} (hν : ν ≠ 0) {f : TraceBase → ℝ} {z : TraceBase}
    (hf : ContDiffAt ℝ ∞ f z) :
    Function.Injective (fderiv ℝ (exactTraceGraph F σ ν f) z) := by
  rw [exactTraceGraph, fderiv_comp z
    ((contDiff_graphAreaChart hF σ ν).differentiable (by simp) _)
    ((contDiffAt_differentialGraph hf).differentiableAt (by simp))]
  exact (graphAreaChart_fderiv_injective hF σ hν _).comp
    (differentialGraph_fderiv_injective hf)

/-- The native product derivative is the ordinary derivative, expressed through
the canonical tangent-space identification. -/
theorem complexPair_native_fderiv {g : TraceBase → ℂ × ℂ}
    {z : TraceBase} (hg : DifferentiableAt ℝ g z)
    (u : TangentSpace 𝓘(ℝ, TraceBase) z) :
    mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) g z u =
      nativeComplexPairTangent (g z) (fderiv ℝ g z u) := by
  have hl := hg.fst.mdifferentiableAt
  have hr := hg.snd.mdifferentiableAt
  change mfderiv _ _ (fun z => ((g z).1, (g z).2)) z u = _
  erw [mfderiv_prodMk hl hr]
  unfold nativeComplexPairTangent
  rw [Manifold.tangentSpaceProdEquiv_symm_apply]
  apply Prod.ext
  · change mfderiv 𝓘(ℝ, TraceBase) 𝓘(ℝ, ℂ) (fun z => (g z).1) z u =
      (fderiv ℝ g z u).1
    erw [mfderiv_eq_fderiv, fderiv.fst hg]
    rfl
  · change mfderiv 𝓘(ℝ, TraceBase) 𝓘(ℝ, ℂ) (fun z => (g z).2) z u =
      (fderiv ℝ g z u).2
    erw [mfderiv_eq_fderiv, fderiv.snd hg]
    rfl

theorem exactTraceGraph_area {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (σ : ℝ)
    {ν : ℂ} (hν : Complex.normSq ν = 1) {f : TraceBase → ℝ} {z : TraceBase}
    (hf : ContDiffAt ℝ ∞ f z) (u w : TraceBase) :
    (show ℝ from nativeComplexPairForm.eval₂ (exactTraceGraph F σ ν f z)
      (nativeComplexPairTangent _ (fderiv ℝ (exactTraceGraph F σ ν f) z u))
      (nativeComplexPairTangent _ (fderiv ℝ (exactTraceGraph F σ ν f) z w))) = 0 := by
  have hd := fderiv_comp z
    ((contDiff_graphAreaChart hF σ ν).differentiable (by simp) _)
    ((contDiffAt_differentialGraph hf).differentiableAt (by simp))
  unfold exactTraceGraph
  erw [hd]
  exact (graphAreaChart_area hF σ hν _ _ _).trans
    (differentialGraph_pullback_zero hf u w)

theorem nativeExactTraceGraph_derivative (U : Opens TraceBase)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (σ : ℝ) (ν : ℂ)
    {f : TraceBase → ℝ} (hf : ∀ z ∈ U, ContDiffAt ℝ ∞ f z)
    (z : U) (u : TangentSpace 𝓘(ℝ, TraceBase) z) :
    mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (nativeExactTraceGraph U F σ ν f) z u =
      nativeComplexPairTangent (nativeExactTraceGraph U F σ ν f z)
        (fderiv ℝ (exactTraceGraph F σ ν f) z (show TraceBase from u)) := by
  have hg := contDiffAt_exactTraceGraph hF σ ν (hf z z.property)
  have hl := hg.fst.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt
  have hr := hg.snd.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt
  change mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
    (fun z : U => ((exactTraceGraph F σ ν f z).1,
      (exactTraceGraph F σ ν f z).2)) z u = _
  erw [mfderiv_prodMk (hl.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp))]
  unfold nativeComplexPairTangent
  rw [Manifold.tangentSpaceProdEquiv_symm_apply]
  apply Prod.ext
  · change mfderiv 𝓘(ℝ, TraceBase) 𝓘(ℝ, ℂ)
      ((fun x : TraceBase => (exactTraceGraph F σ ν f x).1) ∘ Subtype.val) z u = _
    rw [Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv,
      fderiv.fst (hg.differentiableAt (by simp))]
    rfl
  · change mfderiv 𝓘(ℝ, TraceBase) 𝓘(ℝ, ℂ)
      ((fun x : TraceBase => (exactTraceGraph F σ ν f x).2) ∘ Subtype.val) z u = _
    rw [Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv,
      fderiv.snd (hg.differentiableAt (by simp))]
    rfl

theorem nativeExactTraceGraph_area (U : Opens TraceBase)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (σ : ℝ)
    {ν : ℂ} (hν : Complex.normSq ν = 1) {f : TraceBase → ℝ}
    (hf : ∀ z ∈ U, ContDiffAt ℝ ∞ f z)
    (z : U) (u w : TangentSpace 𝓘(ℝ, TraceBase) z) :
    (show ℝ from nativeComplexPairForm.eval₂ (nativeExactTraceGraph U F σ ν f z)
      (mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (nativeExactTraceGraph U F σ ν f) z u)
      (mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (nativeExactTraceGraph U F σ ν f) z w)) = 0 := by
  rw [nativeExactTraceGraph_derivative U hF σ ν hf,
    nativeExactTraceGraph_derivative U hF σ ν hf]
  have hd := fderiv_comp (z : TraceBase)
    ((contDiff_graphAreaChart hF σ ν).differentiable (by simp) _)
    ((contDiffAt_differentialGraph (hf z z.property)).differentiableAt (by simp))
  change nativeComplexPairForm.eval₂
    (graphAreaChart F σ ν (differentialGraph f z))
    (nativeComplexPairTangent _ ((fderiv ℝ (graphAreaChart F σ ν ∘ differentialGraph f) z) u))
    (nativeComplexPairTangent _ ((fderiv ℝ (graphAreaChart F σ ν ∘ differentialGraph f) z) w)) = 0
  erw [hd]
  exact (graphAreaChart_area hF σ hν _ _ _).trans
    (differentialGraph_pullback_zero (hf z z.property) u w)

/-- Any smooth exact graph in the trace coordinates is a native Lagrangian
embedding on its actual open domain. -/
theorem nativeExactTraceGraph_isLagrangianEmbedding (U : Opens TraceBase)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (σ : ℝ)
    {ν : ℂ} (hν : Complex.normSq ν = 1) {f : TraceBase → ℝ}
    (hf : ∀ z ∈ U, ContDiffAt ℝ ∞ f z) :
    nativeComplexPairNondegenerate.IsLagrangianEmbedding 𝓘(ℝ, TraceBase)
      (nativeExactTraceGraph U F σ ν f) := by
  have hn : ν ≠ 0 := by intro h; simp [h] at hν
  have hi : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, TraceBase)
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (nativeExactTraceGraph U F σ ν f) z) := by
    intro z u w he
    rw [nativeExactTraceGraph_derivative U hF σ ν hf,
      nativeExactTraceGraph_derivative U hF σ ν hf] at he
    have he' := (Manifold.tangentSpaceProdEquiv _).symm.injective he
    exact exactTraceGraph_fderiv_injective hF σ hn (hf z z.property) he'
  have hiso : nativeComplexPairNondegenerate.IsIsotropicMap 𝓘(ℝ, TraceBase)
      (nativeExactTraceGraph U F σ ν f) :=
    SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mpr
      (fun z u w => nativeExactTraceGraph_area U hF σ hν hf z u w)
  apply hiso.isLagrangianEmbedding_of_finrank
    ⟨(contMDiff_nativeExactTraceGraph U hF σ ν hf).isImmersion_of_injective_mfderiv
      (by simp) hi, nativeExactTraceGraph_isEmbedding U hF σ hn hf⟩
  simp [TraceBase, Module.finrank_prod, Complex.finrank_real_complex]

theorem handleAmbientBase_exactTraceGraph (F : ℝ → ℝ) (σ : ℝ)
    {ν : ℂ} (hν : ν ≠ 0) (f : TraceBase → ℝ) (z : TraceBase) :
    handleAmbientBase ν (exactTraceGraph F σ ν f z) = z :=
  congrArg Prod.fst (graphAreaChart_left_inv F σ hν (differentialGraph f z))

end JainFirst.Pairwise.GraphTrace
