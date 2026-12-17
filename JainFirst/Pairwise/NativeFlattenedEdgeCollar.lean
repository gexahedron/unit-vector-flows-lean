module

public import JainFirst.Pairwise.NativeGraphAreaForm
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
import all TauCeti.Geometry.Symplectic.Manifold.TwoForm

@[expose] public section

noncomputable section

open Set TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

/-- The area chart is an immersion because its displayed inverse is smooth. -/
theorem graphAreaChart_fderiv_injective {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (σ : ℝ) {ν : ℂ} (hν : ν ≠ 0) (z : TraceCotangent) :
    Function.Injective (fderiv ℝ (graphAreaChart F σ ν) z) := by
  have hf := (contDiff_graphAreaChart hF σ ν).differentiable (by simp) z
  have hg := (contDiff_graphAreaChartInv hF σ ν).differentiable (by simp)
    (graphAreaChart F σ ν z)
  have he : graphAreaChartInv F σ ν ∘ graphAreaChart F σ ν = id :=
    funext (graphAreaChart_left_inv F σ hν)
  have hd := congrArg (fun f : TraceCotangent → TraceCotangent => fderiv ℝ f z) he
  rw [fderiv_comp z hg hf, fderiv_id] at hd
  have hp (u : TraceCotangent) :
      fderiv ℝ (graphAreaChartInv F σ ν) (graphAreaChart F σ ν z)
        (fderiv ℝ (graphAreaChart F σ ν) z u) = u := by
    change (fderiv ℝ (graphAreaChartInv F σ ν) (graphAreaChart F σ ν z)).comp
      (fderiv ℝ (graphAreaChart F σ ν) z) u = _
    rw [hd]
    rfl
  intro u w huv
  have hh := congrArg (fderiv ℝ (graphAreaChartInv F σ ν) (graphAreaChart F σ ν z)) huv
  simpa only [hp] using hh

/-- The open collar of the concrete surgery trace. -/
def graphCollarDomain (R : ℝ) : Opens TraceBase :=
  ⟨{z | |z.1| < R / 4}, isOpen_lt (continuous_abs.comp continuous_fst) continuous_const⟩

/-- The flattened collar as an actual map into the two complex ambient factors. -/
def complexFlattenedGraph (R σ v : ℝ) (ν : ℂ) : TraceBase → ℂ × ℂ :=
  graphAreaChart (scaled R) σ ν ∘ canonicalFlattenedGraph R σ v

def nativeFlattenedCollar (R σ v : ℝ) (ν : ℂ) (z : graphCollarDomain R) : ℂ × ℂ :=
  complexFlattenedGraph R σ v ν z

theorem contDiffAt_complexFlattenedGraph {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) (z : TraceBase) (hz : |z.1| < R / 4) :
    ContDiffAt ℝ ∞ (complexFlattenedGraph R σ v ν) z :=
  (contDiff_graphAreaChart (contDiff_scaled R) σ ν).contDiffAt.comp z
    (contDiffAt_concreteFlattenedGraph hR σ (R / 8) v z hz)

theorem contMDiff_nativeFlattenedCollar {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) :
    ContMDiff 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (nativeFlattenedCollar R σ v ν) := by
  intro z
  have hf := contDiffAt_complexFlattenedGraph hR σ v ν (z : TraceBase) z.property
  exact ((hf.fst.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt).prodMk
    (hf.snd.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt))

theorem nativeFlattenedCollar_isEmbedding {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) {ν : ℂ} (hν : ν ≠ 0) :
    Topology.IsEmbedding (nativeFlattenedCollar R σ v ν) :=
  (graphAreaDiffeomorph (contDiff_scaled R) σ ν hν).toHomeomorph.isEmbedding.comp
    (concreteFlattenedGraph_isEmbedding hR σ (R / 8) v)

theorem complexFlattenedGraph_fderiv_injective {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) {ν : ℂ} (hν : ν ≠ 0) (z : TraceBase) (hz : |z.1| < R / 4) :
    Function.Injective (fderiv ℝ (complexFlattenedGraph R σ v ν) z) := by
  rw [complexFlattenedGraph, canonicalFlattenedGraph, fderiv_comp z
    ((contDiff_graphAreaChart (contDiff_scaled R) σ ν).differentiable (by simp) _)
    ((contDiffAt_concreteFlattenedGraph hR σ (R / 8) v z hz).differentiableAt (by simp))]
  exact (graphAreaChart_fderiv_injective (contDiff_scaled R) σ hν _).comp
    (concreteFlattenedGraph_fderiv_injective hR σ (R / 8) v z hz)

/-- The native derivative of the actual flattened collar, including the open-source
and product-target tangent identifications. -/
theorem nativeFlattenedCollar_derivative {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) (z : graphCollarDomain R)
    (u : TangentSpace 𝓘(ℝ, TraceBase) z) :
    mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (nativeFlattenedCollar R σ v ν) z u =
      nativeComplexPairTangent (nativeFlattenedCollar R σ v ν z)
        (fderiv ℝ (complexFlattenedGraph R σ v ν) z (show TraceBase from u)) := by
  have hf := contDiffAt_complexFlattenedGraph hR σ v ν (z : TraceBase) z.property
  have hl := hf.fst.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt
  have hr := hf.snd.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt
  change mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
    (fun z : graphCollarDomain R => ((complexFlattenedGraph R σ v ν z).1,
      (complexFlattenedGraph R σ v ν z).2)) z u = _
  erw [mfderiv_prodMk (hl.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp))]
  unfold nativeComplexPairTangent
  rw [Manifold.tangentSpaceProdEquiv_symm_apply]
  apply Prod.ext
  · change mfderiv 𝓘(ℝ, TraceBase) 𝓘(ℝ, ℂ)
      ((fun x : TraceBase => (complexFlattenedGraph R σ v ν x).1) ∘ Subtype.val) z u = _
    rw [Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv,
      fderiv.fst (hf.differentiableAt (by simp))]
    rfl
  · change mfderiv 𝓘(ℝ, TraceBase) 𝓘(ℝ, ℂ)
      ((fun x : TraceBase => (complexFlattenedGraph R σ v ν x).2) ∘ Subtype.val) z u = _
    rw [Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv,
      fderiv.snd (hf.differentiableAt (by simp))]
    rfl

/-- The actual native product form vanishes on the actual native tangent image. -/
theorem nativeFlattenedCollar_area {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) {ν : ℂ} (hν : Complex.normSq ν = 1) (z : graphCollarDomain R)
    (u w : TangentSpace 𝓘(ℝ, TraceBase) z) :
    (show ℝ from nativeComplexPairForm.eval₂ (nativeFlattenedCollar R σ v ν z)
      (mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (nativeFlattenedCollar R σ v ν) z u)
      (mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (nativeFlattenedCollar R σ v ν) z w)) = 0 := by
  rw [nativeFlattenedCollar_derivative hR, nativeFlattenedCollar_derivative hR]
  have hd := fderiv_comp (z : TraceBase)
    ((contDiff_graphAreaChart (contDiff_scaled R) σ ν).differentiable (by simp) _)
    ((contDiffAt_concreteFlattenedGraph hR σ (R / 8) v z z.property).differentiableAt (by simp))
  change nativeComplexPairForm.eval₂
    (graphAreaChart (scaled R) σ ν (canonicalFlattenedGraph R σ v z))
    (nativeComplexPairTangent _ ((fderiv ℝ (graphAreaChart (scaled R) σ ν ∘
      canonicalFlattenedGraph R σ v) z) u))
    (nativeComplexPairTangent _ ((fderiv ℝ (graphAreaChart (scaled R) σ ν ∘
      canonicalFlattenedGraph R σ v) z) w)) = 0
  unfold canonicalFlattenedGraph
  erw [hd]
  exact (graphAreaChart_area (contDiff_scaled R) σ hν _ _ _).trans
    (concreteFlattenedGraph_pullback_zero hR σ (R / 8) v z z.property u w)

/-- The area identity in the ordinary coordinate derivative, for subsequent
native compositions with the lifted sphere map. -/
theorem complexFlattenedGraph_area {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) {ν : ℂ} (hν : Complex.normSq ν = 1)
    (z : TraceBase) (hz : |z.1| < R / 4) (u w : TraceBase) :
    stdComplexSymplecticForm (fderiv ℝ (complexFlattenedGraph R σ v ν) z u).1
        (fderiv ℝ (complexFlattenedGraph R σ v ν) z w).1 +
      stdComplexSymplecticForm (fderiv ℝ (complexFlattenedGraph R σ v ν) z u).2
        (fderiv ℝ (complexFlattenedGraph R σ v ν) z w).2 = 0 := by
  have h := nativeFlattenedCollar_area hR σ v hν (⟨z, hz⟩ : graphCollarDomain R) u w
  erw [nativeFlattenedCollar_derivative hR, nativeFlattenedCollar_derivative hR,
    nativeComplexPairForm_eval] at h
  exact h

/-- The native nondegeneracy proof for the actual complex product form. -/
theorem nativeComplexPairNondegenerate : nativeComplexPairForm.IsNondegenerate :=
  (SymplecticForm.isNondegenerate_constSmooth stdComplexSymplecticForm).prod
    (SymplecticForm.isNondegenerate_constSmooth stdComplexSymplecticForm)

/-- A concrete Lagrangian embedding into the actual ambient complex product. -/
theorem nativeFlattenedCollar_isLagrangianEmbedding {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) {ν : ℂ} (hν : Complex.normSq ν = 1) :
    nativeComplexPairNondegenerate.IsLagrangianEmbedding 𝓘(ℝ, TraceBase)
      (nativeFlattenedCollar R σ v ν) := by
  have hn : ν ≠ 0 := by intro h; simp [h] at hν
  have hi : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, TraceBase)
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (nativeFlattenedCollar R σ v ν) z) := by
    intro z u w he
    rw [nativeFlattenedCollar_derivative hR, nativeFlattenedCollar_derivative hR] at he
    have he' := (Manifold.tangentSpaceProdEquiv _).symm.injective he
    exact complexFlattenedGraph_fderiv_injective hR σ v hn z z.property he'
  have hiso : nativeComplexPairNondegenerate.IsIsotropicMap 𝓘(ℝ, TraceBase)
      (nativeFlattenedCollar R σ v ν) :=
    SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mpr
      (fun z u w => nativeFlattenedCollar_area hR σ v hν z u w)
  apply hiso.isLagrangianEmbedding_of_finrank
    ⟨(contMDiff_nativeFlattenedCollar hR σ v ν).isImmersion_of_injective_mfderiv
      (by simp) hi, nativeFlattenedCollar_isEmbedding hR σ v hn⟩
  simp [TraceBase, Module.finrank_prod, Complex.finrank_real_complex]

/-- The outgoing collar is an explicit product; this is equality of actual maps. -/
theorem nativeFlattenedCollar_product {R : ℝ} (hR : 0 < R) (σ : ℝ) (ν : ℂ)
    (z : graphCollarDomain R) (hz : |(z : TraceBase).1| < R / 16) :
    nativeFlattenedCollar R σ 1 ν z =
      (ν * ((z : TraceBase).1 : ℂ),
       ν * (((σ * scaled R (z : TraceBase).2 : ℝ) : ℂ) -
         Complex.I * ((z : TraceBase).2 : ℂ))) := by
  change graphAreaChart (scaled R) σ ν (concreteFlattenedGraph R σ (R / 8) 1 z) = _
  rw [concreteFlattenedGraph_zero_section (by positivity : 0 < R / 8)
    (by convert hz using 1; ring)]
  simp [graphAreaChart]

/-- On the open overlap the actual ambient collar is exactly the original trace. -/
theorem nativeFlattenedCollar_overlap {R : ℝ} (hR : 0 < R) (σ : ℝ)
    (hσ : σ ^ 2 = 1) (v : ℝ) (ν : ℂ) (z : graphCollarDomain R)
    (hz : R / 8 < |(z : TraceBase).1|) :
    nativeFlattenedCollar R σ v ν z =
      graphAreaChart (scaled R) σ ν (concreteEdgeGraph R σ z) := by
  change graphAreaChart (scaled R) σ ν (concreteFlattenedGraph R σ (R / 8) v z) = _
  rw [concreteFlattenedGraph_unchanged hR σ hσ (by positivity : 0 < R / 8)
    v z z.property hz]

end JainFirst.Pairwise.GraphTrace
