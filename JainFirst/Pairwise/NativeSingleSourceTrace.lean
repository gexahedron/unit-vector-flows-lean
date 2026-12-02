module

public import JainFirst.Pairwise.SingleSourceTrace

@[expose] public noncomputable section

open Set Topology Filter TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

set_option backward.isDefEq.respectTransparency false

private theorem baseDerivative_congr {f g : ℝ × Circle → TraceBase}
    {p : ℝ × Circle} (he : f =ᶠ[𝓝 p] g)
    (u : TangentSpace (𝓘(ℝ).prod (𝓡 1)) p) :
    mfderiv (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, TraceBase) f p u =
      mfderiv (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, TraceBase) g p u := by
  have hh := he.mfderiv_eq (I := 𝓘(ℝ).prod (𝓡 1)) (I' := 𝓘(ℝ, TraceBase))
  exact congrArg (fun L => L u) hh

private theorem traceDerivative_congr {f g : ℝ × Circle → ℂ × ℂ}
    {p : ℝ × Circle} (he : f =ᶠ[𝓝 p] g)
    (u : TangentSpace (𝓘(ℝ).prod (𝓡 1)) p) :
    mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) f p u =
      mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) g p u := by
  have hh := he.mfderiv_eq (I := 𝓘(ℝ).prod (𝓡 1))
    (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
  exact congrArg (fun L => L u) hh

private theorem cosineCoordinates_fderiv (p u : TraceBase) :
    fderiv ℝ (fun z : TraceBase => (z.1, Real.cos z.2)) p u =
      (u.1, -Real.sin p.2 * u.2) := by
  have hc := (Real.hasDerivAt_cos p.2).hasFDerivAt.comp p
    (hasFDerivAt_snd : HasFDerivAt (Prod.snd : TraceBase → ℝ) _ p)
  have hd := (hasFDerivAt_fst : HasFDerivAt (Prod.fst : TraceBase → ℝ) _ p).prodMk hc
  change HasFDerivAt (fun z : TraceBase => (z.1, Real.cos z.2)) _ p at hd
  rw [hd.fderiv]
  simp [mul_comm]

theorem handleRealCoordinates_mfderiv_injective (p : ℝ × Circle)
    (hp : (p.2 : ℂ).im ≠ 0) :
    Function.Injective (mfderiv (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, TraceBase)
      handleRealCoordinates p) := by
  obtain ⟨a, rfl⟩ := roundedHandleCover_surjective p
  have hs : Real.sin a.2 ≠ 0 := by
    simpa [roundedHandleCover, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using hp
  have he : handleRealCoordinates ∘ roundedHandleCover =
      fun z : TraceBase => (z.1, Real.cos z.2) := by
    funext z
    simp [handleRealCoordinates, roundedHandleCover, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re]
  have hg : ContDiff ℝ ∞ (fun z : TraceBase => (z.1, Real.cos z.2)) := by fun_prop
  have hd : IsLocalDiffeomorphAt 𝓘(ℝ, TraceBase) 𝓘(ℝ, TraceBase) ∞
      (fun z : TraceBase => (z.1, Real.cos z.2)) a := by
    apply isLocalDiffeomorphAt_of_injective_mfderiv hg.contMDiff.contMDiffOn
      isOpen_univ (mem_univ a) (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, TraceBase)))
      (by simp) _ (by simp)
    rw [mfderiv_eq_fderiv]
    intro u v huv
    change (fderiv ℝ (fun z : TraceBase => (z.1, Real.cos z.2)) a) u =
      (fderiv ℝ (fun z : TraceBase => (z.1, Real.cos z.2)) a) v at huv
    rw [cosineCoordinates_fderiv, cosineCoordinates_fderiv] at huv
    have ht := congrArg (Prod.fst : TraceBase → ℝ) huv
    have hangle := congrArg (Prod.snd : TraceBase → ℝ) huv
    change u.1 = v.1 at ht
    change -Real.sin a.2 * u.2 = -Real.sin a.2 * v.2 at hangle
    exact Prod.ext ht (mul_left_cancel₀ (neg_ne_zero.mpr hs) hangle)
  have hcoord : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, TraceBase) ∞
      handleRealCoordinates (roundedHandleCover a) := by
    apply (roundedHandleCover_isLocalDiffeomorph a).comp_iff_right.mp
    rw [he]
    exact hd
  exact (hcoord.mfderivToContinuousLinearEquiv (by simp)).injective

theorem stretchedHandleBase_mfderiv_injective {R : ℝ} (hR : 0 < R)
    (p : ℝ × Circle) (hp : (p.2 : ℂ).re ∈ Ioo (-1 : ℝ) 0) :
    Function.Injective (mfderiv (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, TraceBase)
      (stretchedHandleBase R) p) := by
  have him : (p.2 : ℂ).im ≠ 0 := by
    have hc : (p.2 : ℂ).re ^ 2 + (p.2 : ℂ).im ^ 2 = 1 := by
      simpa only [Complex.normSq_apply, pow_two] using Circle.normSq_coe p.2
    intro he
    rw [he] at hc
    nlinarith [hp.1, hp.2]
  let g : TraceBase → TraceBase := fun z => (z.1, roundedHandleSign p * z.2)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hs : roundedHandleSign =ᶠ[𝓝 p] fun _ => roundedHandleSign p := by
    have hc : Continuous (fun q : ℝ × Circle => (q.2 : ℂ).im) := by fun_prop
    by_cases h : (p.2 : ℂ).im < 0
    · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with z hz
      simp [roundedHandleSign, h, hz]
    · have h' : 0 < (p.2 : ℂ).im := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm him)
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h'] with z hz
      simp [roundedHandleSign, h, not_lt_of_ge hz.le]
  have he : outgoingBase R ∘ handleRealCoordinates =ᶠ[𝓝 p] g ∘ stretchedHandleBase R := by
    filter_upwards [hs] with z hz
    change outgoingBase R (z.1, (z.2 : ℂ).re) =
      ((stretchedHandleBase R z).1, roundedHandleSign p * (stretchedHandleBase R z).2)
    rw [stretchedHandleBase_branch_coordinates, hz]
  have hb := (contMDiffAt_stretchedHandleBase R p hp.1).mdifferentiableAt (by simp)
  have hc := contMDiff_handleRealCoordinates.mdifferentiableAt (x := p) (by simp)
  have ho := (contDiffAt_outgoingBase R (handleRealCoordinates p)
    ⟨hp.1, by change (p.2 : ℂ).re < 1; linarith [hp.2]⟩).contMDiffAt.mdifferentiableAt (by simp)
  intro u v huv
  have hh : mfderiv (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, TraceBase)
      (outgoingBase R ∘ handleRealCoordinates) p u =
      mfderiv (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, TraceBase)
        (outgoingBase R ∘ handleRealCoordinates) p v := by
    rw [baseDerivative_congr he u, baseDerivative_congr he v,
      mfderiv_comp_apply p (hg.contMDiff.mdifferentiableAt (by simp)) hb,
      mfderiv_comp_apply p (hg.contMDiff.mdifferentiableAt (by simp)) hb, huv]
  rw [mfderiv_comp_apply p ho hc, mfderiv_comp_apply p ho hc, mfderiv_eq_fderiv] at hh
  exact handleRealCoordinates_mfderiv_injective p him
    (outgoingBase_fderiv_injective hR (handleRealCoordinates p) hp hh)

private theorem horizontalOutgoingGraph_mfderiv_injective {R : ℝ} (hR : 0 < R)
    (σ : ℝ) {ν : ℂ} (hν : ν ≠ 0) (z : TraceBase) (hz : z.1 < R / 4) :
    Function.Injective (mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (horizontalOutgoingGraph R σ ν) z) := by
  have hg := (contDiffAt_horizontalOutgoingGraph hR σ ν z hz).differentiableAt (by simp)
  intro u v he
  rw [complexPair_native_fderiv hg, complexPair_native_fderiv hg] at he
  exact exactTraceGraph_fderiv_injective (contDiff_scaled R) σ hν
    (contDiffAt_horizontalOutgoingPrimitive hR σ z hz)
    ((Manifold.tangentSpaceProdEquiv _).symm.injective he)

theorem completedHandle_mfderiv_injective {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (p : ℝ × Circle) (hp : -1 < (p.2 : ℂ).re) :
    Function.Injective (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (completedHandle R ν) p) := by
  by_cases hr : (p.2 : ℂ).re < 0
  · have he := completedHandle_local_outer R ν p ⟨hp, hr⟩
    have hq : (stretchedHandleBase R p).1 < R / 4 :=
      (stretchedHandleBase_first_neg hR p ⟨hp, hr⟩).trans (by positivity)
    have hg := contDiffAt_horizontalOutgoingGraph hR (roundedHandleSign p) ν _ hq
    have hm := (hg.fst.contMDiffAt.prodMk hg.snd.contMDiffAt).mdifferentiableAt (by simp)
    rw [he.mfderiv_eq, mfderiv_comp p hm
      ((contMDiffAt_stretchedHandleBase R p hp).mdifferentiableAt (by simp))]
    exact (horizontalOutgoingGraph_mfderiv_injective hR _ hν _ hq).comp
      (stretchedHandleBase_mfderiv_injective hR p ⟨hp, hr⟩)
  · rw [(completedHandle_local_inner hR ν p (le_of_not_gt hr)).mfderiv_eq]
    exact horizontalIncomingHandle_mfderiv_injective hR hν p

theorem completedLocalTrace_mfderiv_injective {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (p : completedTraceDomain) :
    Function.Injective (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (completedLocalTrace R ν) p) := by
  intro u v he
  change mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
    (completedHandle R ν ∘ Subtype.val) p u =
    mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (completedHandle R ν ∘ Subtype.val) p v at he
  rw [Manifold.mfderiv_comp_subtype_val_apply, Manifold.mfderiv_comp_subtype_val_apply] at he
  exact completedHandle_mfderiv_injective hR hν p p.property he

private theorem outgoingGraph_composed_stretchedBase_derivative {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (ν : ℂ) (p : ℝ × Circle) (hp : -1 < (p.2 : ℂ).re)
    (hq : (stretchedHandleBase R p).1 < R / 4)
    (u : TangentSpace (𝓘(ℝ).prod (𝓡 1)) p) :
    mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (horizontalOutgoingGraph R σ ν ∘ stretchedHandleBase R) p u =
      nativeComplexPairTangent _
        (fderiv ℝ (horizontalOutgoingGraph R σ ν) (stretchedHandleBase R p)
          (mfderiv (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, TraceBase) (stretchedHandleBase R) p u)) := by
  have hg := contDiffAt_horizontalOutgoingGraph hR σ ν _ hq
  rw [mfderiv_comp_apply p
    ((hg.fst.contMDiffAt.prodMk hg.snd.contMDiffAt).mdifferentiableAt (by simp))
    ((contMDiffAt_stretchedHandleBase R p hp).mdifferentiableAt (by simp)),
    complexPair_native_fderiv (hg.differentiableAt (by simp))]
  rfl

theorem completedHandle_area {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : Complex.normSq ν = 1) (p : ℝ × Circle)
    (hp : -1 < (p.2 : ℂ).re) (u v : TangentSpace (𝓘(ℝ).prod (𝓡 1)) p) :
    (show ℝ from nativeComplexPairForm.eval₂ (completedHandle R ν p)
      (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (completedHandle R ν) p u)
      (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (completedHandle R ν) p v)) = 0 := by
  by_cases hr : (p.2 : ℂ).re < 0
  · have he := completedHandle_local_outer R ν p ⟨hp, hr⟩
    have hq : (stretchedHandleBase R p).1 < R / 4 :=
      (stretchedHandleBase_first_neg hR p ⟨hp, hr⟩).trans (by positivity)
    rw [traceDerivative_congr he u, traceDerivative_congr he v,
      outgoingGraph_composed_stretchedBase_derivative hR _ ν p hp hq,
      outgoingGraph_composed_stretchedBase_derivative hR _ ν p hp hq,
      he.eq_of_nhds]
    exact exactTraceGraph_area (contDiff_scaled R) _ hν
      (contDiffAt_horizontalOutgoingPrimitive hR _ _ hq) _ _
  · have he := completedHandle_local_inner hR ν p (le_of_not_gt hr)
    rw [he.mfderiv_eq, he.eq_of_nhds]
    exact horizontalIncomingHandle_area hR hν p u v

theorem completedLocalTrace_area {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : Complex.normSq ν = 1) (p : completedTraceDomain)
    (u v : TangentSpace (𝓘(ℝ).prod (𝓡 1)) p) :
    (show ℝ from nativeComplexPairForm.eval₂ (completedLocalTrace R ν p)
      (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (completedLocalTrace R ν) p u)
      (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (completedLocalTrace R ν) p v)) = 0 := by
  change (show ℝ from nativeComplexPairForm.eval₂ (completedHandle R ν p)
    (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (completedHandle R ν ∘ Subtype.val) p u)
    (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (completedHandle R ν ∘ Subtype.val) p v)) = 0
  rw [Manifold.mfderiv_comp_subtype_val_apply, Manifold.mfderiv_comp_subtype_val_apply]
  exact completedHandle_area hR hν p p.property u v

/-- A single proper native Lagrangian embedding carries the entire completed
local trace, including its two incoming and both outgoing chart pieces. -/
theorem completedLocalTrace_isLagrangianEmbedding {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : Complex.normSq ν = 1) :
    nativeComplexPairNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod (𝓡 1))
      (completedLocalTrace R ν) := by
  have hn : ν ≠ 0 := by intro h; simp [h] at hν
  have hiso : nativeComplexPairNondegenerate.IsIsotropicMap (𝓘(ℝ).prod (𝓡 1))
      (completedLocalTrace R ν) :=
    SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mpr
      (fun p u v => completedLocalTrace_area hR hν p u v)
  apply hiso.isLagrangianEmbedding_of_finrank
    ⟨(contMDiff_completedLocalTrace hR ν).isImmersion_of_injective_mfderiv
      (by simp) (completedLocalTrace_mfderiv_injective hR hn),
      (completedLocalTrace_isClosedEmbedding hR hn).isEmbedding⟩
  simp [Module.finrank_prod, Complex.finrank_real_complex]

end JainFirst.Pairwise.GraphTrace
