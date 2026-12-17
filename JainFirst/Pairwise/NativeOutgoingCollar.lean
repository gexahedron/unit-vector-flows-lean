module

public import JainFirst.Pairwise.OutgoingCollarExtension

@[expose] public noncomputable section

open Set Topology Filter TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

/-- The complete outgoing half-plane, including the old positive collar. -/
def outgoingCollarDomain (R : ℝ) : Opens TraceBase :=
  ⟨{z | z.1 < R / 4}, isOpen_lt continuous_fst continuous_const⟩

def nativeOutgoingCollar (R σ : ℝ) (ν : ℂ) (z : outgoingCollarDomain R) : ℂ × ℂ :=
  outgoingGraph R σ ν z

theorem contMDiff_nativeOutgoingCollar {R : ℝ} (hR : 0 < R) (σ : ℝ) (ν : ℂ) :
    ContMDiff 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (nativeOutgoingCollar R σ ν) := by
  intro z
  have hf := contDiffAt_outgoingGraph hR σ ν (z : TraceBase) z.property
  exact (hf.fst.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt).prodMk
    (hf.snd.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt)

theorem nativeOutgoingCollar_isEmbedding {R : ℝ} (hR : 0 < R)
    (σ : ℝ) {ν : ℂ} (hν : ν ≠ 0) :
    Topology.IsEmbedding (nativeOutgoingCollar R σ ν) :=
  (graphAreaDiffeomorph (contDiff_scaled R) σ ν hν).toHomeomorph.isEmbedding.comp
    (differentialGraph_isEmbedding (U := {z : TraceBase | z.1 < R / 4})
      (fun z hz => contDiffAt_outgoingPrimitive hR σ z hz))

theorem outgoingGraph_fderiv_injective {R : ℝ} (hR : 0 < R)
    (σ : ℝ) {ν : ℂ} (hν : ν ≠ 0) (z : TraceBase) (hz : z.1 < R / 4) :
    Function.Injective (fderiv ℝ (outgoingGraph R σ ν) z) := by
  rw [outgoingGraph, fderiv_comp z
    ((contDiff_graphAreaChart (contDiff_scaled R) σ ν).differentiable (by simp) _)
    ((contDiffAt_differentialGraph (contDiffAt_outgoingPrimitive hR σ z hz)).differentiableAt
      (by simp))]
  exact (graphAreaChart_fderiv_injective (contDiff_scaled R) σ hν _).comp
    (differentialGraph_fderiv_injective (contDiffAt_outgoingPrimitive hR σ z hz))

theorem nativeOutgoingCollar_derivative {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (ν : ℂ) (z : outgoingCollarDomain R)
    (u : TangentSpace 𝓘(ℝ, TraceBase) z) :
    mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (nativeOutgoingCollar R σ ν) z u =
      nativeComplexPairTangent (nativeOutgoingCollar R σ ν z)
        (fderiv ℝ (outgoingGraph R σ ν) z (show TraceBase from u)) := by
  have hf := contDiffAt_outgoingGraph hR σ ν (z : TraceBase) z.property
  have hl := hf.fst.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt
  have hr := hf.snd.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt
  change mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
    (fun z : outgoingCollarDomain R => ((outgoingGraph R σ ν z).1,
      (outgoingGraph R σ ν z).2)) z u = _
  erw [mfderiv_prodMk (hl.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp))]
  unfold nativeComplexPairTangent
  rw [Manifold.tangentSpaceProdEquiv_symm_apply]
  apply Prod.ext
  · change mfderiv 𝓘(ℝ, TraceBase) 𝓘(ℝ, ℂ)
      ((fun x : TraceBase => (outgoingGraph R σ ν x).1) ∘ Subtype.val) z u = _
    rw [Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv,
      fderiv.fst (hf.differentiableAt (by simp))]
    rfl
  · change mfderiv 𝓘(ℝ, TraceBase) 𝓘(ℝ, ℂ)
      ((fun x : TraceBase => (outgoingGraph R σ ν x).2) ∘ Subtype.val) z u = _
    rw [Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv,
      fderiv.snd (hf.differentiableAt (by simp))]
    rfl

theorem nativeOutgoingCollar_area {R : ℝ} (hR : 0 < R)
    (σ : ℝ) {ν : ℂ} (hν : Complex.normSq ν = 1) (z : outgoingCollarDomain R)
    (u w : TangentSpace 𝓘(ℝ, TraceBase) z) :
    (show ℝ from nativeComplexPairForm.eval₂ (nativeOutgoingCollar R σ ν z)
      (mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (nativeOutgoingCollar R σ ν) z u)
      (mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (nativeOutgoingCollar R σ ν) z w)) = 0 := by
  rw [nativeOutgoingCollar_derivative hR, nativeOutgoingCollar_derivative hR]
  have hd := fderiv_comp (z : TraceBase)
    ((contDiff_graphAreaChart (contDiff_scaled R) σ ν).differentiable (by simp) _)
    ((contDiffAt_differentialGraph (contDiffAt_outgoingPrimitive hR σ z z.property)).differentiableAt
      (by simp))
  change nativeComplexPairForm.eval₂
    (graphAreaChart (scaled R) σ ν (differentialGraph (outgoingPrimitive R σ) z))
    (nativeComplexPairTangent _ ((fderiv ℝ (graphAreaChart (scaled R) σ ν ∘
      differentialGraph (outgoingPrimitive R σ)) z) u))
    (nativeComplexPairTangent _ ((fderiv ℝ (graphAreaChart (scaled R) σ ν ∘
      differentialGraph (outgoingPrimitive R σ)) z) w)) = 0
  erw [hd]
  exact (graphAreaChart_area (contDiff_scaled R) σ hν _ _ _).trans
    (differentialGraph_pullback_zero (contDiffAt_outgoingPrimitive hR σ z z.property) u w)

/-- The whole outgoing extension is a native Lagrangian embedding. -/
theorem nativeOutgoingCollar_isLagrangianEmbedding {R : ℝ} (hR : 0 < R)
    (σ : ℝ) {ν : ℂ} (hν : Complex.normSq ν = 1) :
    nativeComplexPairNondegenerate.IsLagrangianEmbedding 𝓘(ℝ, TraceBase)
      (nativeOutgoingCollar R σ ν) := by
  have hn : ν ≠ 0 := by intro h; simp [h] at hν
  have hi : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, TraceBase)
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (nativeOutgoingCollar R σ ν) z) := by
    intro z u w he
    rw [nativeOutgoingCollar_derivative hR, nativeOutgoingCollar_derivative hR] at he
    have he' := (Manifold.tangentSpaceProdEquiv _).symm.injective he
    exact outgoingGraph_fderiv_injective hR σ hn z z.property he'
  have hiso : nativeComplexPairNondegenerate.IsIsotropicMap 𝓘(ℝ, TraceBase)
      (nativeOutgoingCollar R σ ν) :=
    SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mpr
      (fun z u w => nativeOutgoingCollar_area hR σ hν z u w)
  apply hiso.isLagrangianEmbedding_of_finrank
    ⟨(contMDiff_nativeOutgoingCollar hR σ ν).isImmersion_of_injective_mfderiv
      (by simp) hi, nativeOutgoingCollar_isEmbedding hR σ hn⟩
  simp [TraceBase, Module.finrank_prod, Complex.finrank_real_complex]

/-- The extension retains the same literal base projection on its whole domain. -/
theorem handleAmbientBase_outgoingGraph (R σ : ℝ) {ν : ℂ} (hν : ν ≠ 0)
    (z : TraceBase) : handleAmbientBase ν (outgoingGraph R σ ν z) = z :=
  congrArg Prod.fst
    (graphAreaChart_left_inv (scaled R) σ hν (differentialGraph (outgoingPrimitive R σ) z))

/-- The ambient open half-space containing the whole extended collar. -/
def outgoingAmbientDomain (R : ℝ) (ν : ℂ) : Opens (ℂ × ℂ) :=
  ⟨{w | (handleAmbientBase ν w).1 < R / 4},
    isOpen_lt (continuous_handleAmbientBase ν).fst continuous_const⟩

def outgoingAmbientProjection (R : ℝ) (ν : ℂ)
    (w : outgoingAmbientDomain R ν) : outgoingCollarDomain R :=
  ⟨handleAmbientBase ν w, w.property⟩

theorem continuous_outgoingAmbientProjection (R : ℝ) (ν : ℂ) :
    Continuous (outgoingAmbientProjection R ν) :=
  ((continuous_handleAmbientBase ν).comp continuous_subtype_val).subtype_mk _

def outgoingCollarInAmbient (R σ : ℝ) (ν : ℂ) (hν : ν ≠ 0)
    (z : outgoingCollarDomain R) : outgoingAmbientDomain R ν :=
  ⟨nativeOutgoingCollar R σ ν z, by
    change (handleAmbientBase ν (outgoingGraph R σ ν z)).1 < R / 4
    rw [handleAmbientBase_outgoingGraph R σ hν]
    exact z.property⟩

/-- Relative properness in the actual ambient half-space follows from the
continuous left inverse, with no compactness certificate supplied. -/
theorem outgoingCollarInAmbient_isProperMap {R : ℝ} (hR : 0 < R)
    (σ : ℝ) {ν : ℂ} (hν : ν ≠ 0) :
    IsProperMap (outgoingCollarInAmbient R σ ν hν) := by
  have hc : Continuous (outgoingCollarInAmbient R σ ν hν) :=
    (contMDiff_nativeOutgoingCollar hR σ ν).continuous.subtype_mk _
  apply isProperMap_of_comp_of_t2 hc (continuous_outgoingAmbientProjection R ν)
  have he : outgoingAmbientProjection R ν ∘ outgoingCollarInAmbient R σ ν hν = id := by
    funext z
    apply Subtype.ext
    exact handleAmbientBase_outgoingGraph R σ hν z
  rw [he]
  exact isProperMap_id

theorem outgoingCollarInAmbient_isClosedEmbedding {R : ℝ} (hR : 0 < R)
    (σ : ℝ) {ν : ℂ} (hν : ν ≠ 0) :
    IsClosedEmbedding (outgoingCollarInAmbient R σ ν hν) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    ((contMDiff_nativeOutgoingCollar hR σ ν).continuous.subtype_mk _)
    _ (outgoingCollarInAmbient_isProperMap hR σ hν).isClosedMap
  intro z w he
  exact (nativeOutgoingCollar_isEmbedding hR σ hν).injective
    (congrArg Subtype.val he)

end JainFirst.Pairwise.GraphTrace
