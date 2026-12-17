module

public import JainFirst.Pairwise.RoundedSurgeryHandle
public import JainFirst.Pairwise.NativeCircleLift

@[expose] public noncomputable section

open Set Topology TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue SphereCylinder

/-- Real angular coordinates for the whole rounded handle. -/
def roundedHandleAngular (R : ℝ) (ν : ℂ) (p : TraceBase) : ℂ × ℂ :=
  (ν * (((scaled R p.1 : ℂ) - Complex.I * (p.1 : ℂ)) * (Real.cos p.2 : ℂ)),
   ν * (((scaled R p.1 : ℂ) - Complex.I * (p.1 : ℂ)) * (Real.sin p.2 : ℂ)))

theorem contDiff_roundedHandleAngular (R : ℝ) (ν : ℂ) :
    ContDiff ℝ ∞ (roundedHandleAngular R ν) := by
  have hF := contDiff_scaled R
  have hc : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  unfold roundedHandleAngular
  fun_prop

/-- The literal differential in angular coordinates. -/
def roundedHandleAngularDerivative (R : ℝ) (ν : ℂ) (p u : TraceBase) : ℂ × ℂ :=
  (ν * (((((deriv (scaled R) p.1 : ℝ) : ℂ) - Complex.I) * (u.1 : ℂ)) *
      (Real.cos p.2 : ℂ) - ((scaled R p.1 : ℂ) - Complex.I * (p.1 : ℂ)) *
      (Real.sin p.2 : ℂ) * (u.2 : ℂ)),
   ν * (((((deriv (scaled R) p.1 : ℝ) : ℂ) - Complex.I) * (u.1 : ℂ)) *
      (Real.sin p.2 : ℂ) + ((scaled R p.1 : ℂ) - Complex.I * (p.1 : ℂ)) *
      (Real.cos p.2 : ℂ) * (u.2 : ℂ)))

theorem roundedHandleAngular_hasDerivAt_line (R : ℝ) (ν : ℂ) (p u : TraceBase) :
    HasDerivAt (fun s : ℝ => roundedHandleAngular R ν (p + s • u))
      (roundedHandleAngularDerivative R ν p u) 0 := by
  have hv (c d : ℝ) : HasDerivAt (fun s : ℝ => c + s * d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  have hf : HasDerivAt (scaled R) (deriv (scaled R) p.1) (p.1 + (0 : ℝ) * u.1) := by
    simpa using ((contDiff_scaled R).differentiable (by simp) p.1).hasDerivAt
  have hcos : HasDerivAt Real.cos (-Real.sin p.2) (p.2 + (0 : ℝ) * u.2) := by
    simpa using Real.hasDerivAt_cos p.2
  have hsin : HasDerivAt Real.sin (Real.cos p.2) (p.2 + (0 : ℝ) * u.2) := by
    simpa using Real.hasDerivAt_sin p.2
  have hh := ((hf.comp (0 : ℝ) (hv p.1 u.1)).ofReal_comp.sub
    ((hv p.1 u.1).ofReal_comp.const_mul Complex.I))
  have hl := (hh.mul ((hcos.comp (0 : ℝ) (hv p.2 u.2)).ofReal_comp)).const_mul ν
  have hr := (hh.mul ((hsin.comp (0 : ℝ) (hv p.2 u.2)).ofReal_comp)).const_mul ν
  convert hl.prodMk hr using 1
  · ext s <;> simp [roundedHandleAngular]
  · simp only [roundedHandleAngularDerivative]
    apply Prod.ext <;> simp only [Function.comp_apply, Pi.sub_apply, zero_mul, add_zero]
      <;> push_cast <;> ring

theorem roundedHandleAngular_fderiv (R : ℝ) (ν : ℂ) (p u : TraceBase) :
    fderiv ℝ (roundedHandleAngular R ν) p u = roundedHandleAngularDerivative R ν p u := by
  have hl : HasDerivAt (fun s : ℝ => p + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
  have hd : HasFDerivAt (roundedHandleAngular R ν)
      (fderiv ℝ (roundedHandleAngular R ν) p) (p + (0 : ℝ) • u) := by
    simpa using ((contDiff_roundedHandleAngular R ν).differentiable (by simp) p).hasFDerivAt
  have hd' := hd.comp_hasDerivAt (0 : ℝ) hl
  exact hd'.unique (roundedHandleAngular_hasDerivAt_line R ν p u)

private theorem roundedHandleAngularDerivative_radial (R : ℝ) (ν : ℂ)
    (p u : TraceBase) :
    (Real.cos p.2 : ℂ) * (roundedHandleAngularDerivative R ν p u).1 +
      (Real.sin p.2 : ℂ) * (roundedHandleAngularDerivative R ν p u).2 =
      ν * ((((deriv (scaled R) p.1 : ℝ) : ℂ) - Complex.I) * (u.1 : ℂ)) := by
  have hc : (Real.cos p.2 : ℂ) ^ 2 + (Real.sin p.2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq p.2
  simp only [roundedHandleAngularDerivative]
  linear_combination (ν * ((((deriv (scaled R) p.1 : ℝ) : ℂ) - Complex.I) * (u.1 : ℂ))) * hc

private theorem roundedHandleAngularDerivative_angular (R : ℝ) (ν : ℂ)
    (p u : TraceBase) :
    -(Real.sin p.2 : ℂ) * (roundedHandleAngularDerivative R ν p u).1 +
      (Real.cos p.2 : ℂ) * (roundedHandleAngularDerivative R ν p u).2 =
      ν * (((scaled R p.1 : ℂ) - Complex.I * (p.1 : ℂ)) * (u.2 : ℂ)) := by
  have hc : (Real.cos p.2 : ℂ) ^ 2 + (Real.sin p.2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq p.2
  simp only [roundedHandleAngularDerivative]
  linear_combination (ν * (((scaled R p.1 : ℂ) - Complex.I * (p.1 : ℂ)) * (u.2 : ℂ))) * hc

theorem roundedHandleAngular_fderiv_injective {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (p : TraceBase) :
    Function.Injective (fderiv ℝ (roundedHandleAngular R ν) p) := by
  intro u w he
  rw [roundedHandleAngular_fderiv, roundedHandleAngular_fderiv] at he
  have hr := congrArg (fun z : ℂ × ℂ =>
    (Real.cos p.2 : ℂ) * z.1 + (Real.sin p.2 : ℂ) * z.2) he
  rw [roundedHandleAngularDerivative_radial, roundedHandleAngularDerivative_radial] at hr
  have hr' := congrArg Complex.im (mul_left_cancel₀ hν hr)
  have ht : u.1 = w.1 := by simpa using hr'
  have ha := congrArg (fun z : ℂ × ℂ =>
    -(Real.sin p.2 : ℂ) * z.1 + (Real.cos p.2 : ℂ) * z.2) he
  rw [roundedHandleAngularDerivative_angular, roundedHandleAngularDerivative_angular] at ha
  have ha' := congrArg Complex.re (mul_left_cancel₀ hν ha)
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero] at ha'
  exact Prod.ext ht (mul_left_cancel₀ (scaled_pos hR p.1).ne' ha')

theorem roundedHandleAngular_area (R : ℝ) {ν : ℂ} (hν : Complex.normSq ν = 1)
    (p u w : TraceBase) :
    stdComplexSymplecticForm (fderiv ℝ (roundedHandleAngular R ν) p u).1
        (fderiv ℝ (roundedHandleAngular R ν) p w).1 +
      stdComplexSymplecticForm (fderiv ℝ (roundedHandleAngular R ν) p u).2
        (fderiv ℝ (roundedHandleAngular R ν) p w).2 = 0 := by
  rw [roundedHandleAngular_fderiv, roundedHandleAngular_fderiv]
  simp only [roundedHandleAngularDerivative, complexArea_unit_mul hν,
    stdComplexSymplecticForm_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- The actual standard angular covering of the complete handle source. -/
def roundedHandleCover (p : TraceBase) : ℝ × Circle := (p.1, Circle.exp p.2)

theorem roundedHandleCover_surjective : Function.Surjective roundedHandleCover :=
  Function.surjective_id.prodMap Circle.exp_surjective

theorem roundedHandleCover_isLocalDiffeomorph :
    IsLocalDiffeomorph 𝓘(ℝ, TraceBase) (𝓘(ℝ).prod (𝓡 1)) ∞ roundedHandleCover := by
  have hc := (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph.prodMap
    circleExp_isLocalDiffeomorph
  let d : TraceBase ≃ₘ⟮𝓘(ℝ, TraceBase), 𝓘(ℝ).prod 𝓘(ℝ)⟯ (ℝ × ℝ) :=
    { toEquiv := Equiv.refl _
      contMDiff_toFun := contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff
      contMDiff_invFun := contMDiff_fst.prodMk_space contMDiff_snd }
  intro p
  exact (d.isLocalDiffeomorph p).comp (𝓘(ℝ).prod (𝓡 1)) (ℝ × Circle) (hc (d p))

theorem rotatedRoundedHandle_comp_cover (R : ℝ) (ν : ℂ) :
    rotatedRoundedHandle R ν ∘ roundedHandleCover = roundedHandleAngular R ν := by
  funext p
  simp [rotatedRoundedHandle, roundedHandle, roundedHandleCover, roundedHandleAngular,
    Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem contMDiff_roundedHandleAngular (R : ℝ) (ν : ℂ) :
    ContMDiff 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (roundedHandleAngular R ν) :=
  (contDiff_roundedHandleAngular R ν).fst.contMDiff.prodMk
    (contDiff_roundedHandleAngular R ν).snd.contMDiff

theorem contMDiff_rotatedRoundedHandle (R : ℝ) (ν : ℂ) :
    ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (rotatedRoundedHandle R ν) := by
  apply (roundedHandleCover_isLocalDiffeomorph.contMDiff_comp_iff
    roundedHandleCover_surjective le_rfl).mp
  rw [rotatedRoundedHandle_comp_cover]
  exact contMDiff_roundedHandleAngular R ν

theorem roundedHandleAngular_mfderiv (R : ℝ) (ν : ℂ) (p : TraceBase)
    (u : TangentSpace 𝓘(ℝ, TraceBase) p) :
    mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (roundedHandleAngular R ν) p u =
      nativeComplexPairTangent (roundedHandleAngular R ν p)
        (fderiv ℝ (roundedHandleAngular R ν) p u) := by
  have hf := (contDiff_roundedHandleAngular R ν).differentiable (by simp) p
  have hl : MDifferentiableAt 𝓘(ℝ, TraceBase) 𝓘(ℝ, ℂ)
      (fun z => (roundedHandleAngular R ν z).1) p :=
    (contDiff_roundedHandleAngular R ν).fst.contMDiff.mdifferentiableAt (by simp)
  have hr : MDifferentiableAt 𝓘(ℝ, TraceBase) 𝓘(ℝ, ℂ)
      (fun z => (roundedHandleAngular R ν z).2) p :=
    (contDiff_roundedHandleAngular R ν).snd.contMDiff.mdifferentiableAt (by simp)
  change mfderiv _ _ (fun z => ((roundedHandleAngular R ν z).1,
    (roundedHandleAngular R ν z).2)) p u = _
  erw [mfderiv_prodMk hl hr]
  unfold nativeComplexPairTangent
  rw [Manifold.tangentSpaceProdEquiv_symm_apply]
  apply Prod.ext
  · change mfderiv 𝓘(ℝ, TraceBase) 𝓘(ℝ, ℂ)
      (fun z => (roundedHandleAngular R ν z).1) p u =
        (fderiv ℝ (roundedHandleAngular R ν) p u).1
    erw [mfderiv_eq_fderiv, fderiv.fst hf]
    rfl
  · change mfderiv 𝓘(ℝ, TraceBase) 𝓘(ℝ, ℂ)
      (fun z => (roundedHandleAngular R ν z).2) p u =
        (fderiv ℝ (roundedHandleAngular R ν) p u).2
    erw [mfderiv_eq_fderiv, fderiv.snd hf]
    rfl

theorem rotatedRoundedHandle_mfderiv_injective {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (p : ℝ × Circle) :
    Function.Injective (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (rotatedRoundedHandle R ν) p) := by
  obtain ⟨a, rfl⟩ := roundedHandleCover_surjective p
  let d := (roundedHandleCover_isLocalDiffeomorph a).mfderivToContinuousLinearEquiv (by simp)
  intro u w he
  obtain ⟨u', rfl⟩ := d.surjective u
  obtain ⟨w', rfl⟩ := d.surjective w
  apply congrArg d
  have hc : mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (rotatedRoundedHandle R ν ∘ roundedHandleCover) a u' =
      mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (rotatedRoundedHandle R ν ∘ roundedHandleCover) a w' := by
    rw [mfderiv_comp_apply a (contMDiff_rotatedRoundedHandle R ν |>.mdifferentiableAt (by simp))
      (roundedHandleCover_isLocalDiffeomorph.mdifferentiable (by simp) a),
      mfderiv_comp_apply a (contMDiff_rotatedRoundedHandle R ν |>.mdifferentiableAt (by simp))
      (roundedHandleCover_isLocalDiffeomorph.mdifferentiable (by simp) a)]
    exact he
  rw [rotatedRoundedHandle_comp_cover, roundedHandleAngular_mfderiv,
    roundedHandleAngular_mfderiv] at hc
  apply roundedHandleAngular_fderiv_injective hR hν a
  exact (Manifold.tangentSpaceProdEquiv _).symm.injective hc

theorem rotatedRoundedHandle_area (R : ℝ) {ν : ℂ} (hν : Complex.normSq ν = 1)
    (p : ℝ × Circle) (u w : TangentSpace (𝓘(ℝ).prod (𝓡 1)) p) :
    (show ℝ from nativeComplexPairForm.eval₂ (rotatedRoundedHandle R ν p)
      (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (rotatedRoundedHandle R ν) p u)
      (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (rotatedRoundedHandle R ν) p w)) = 0 := by
  obtain ⟨a, rfl⟩ := roundedHandleCover_surjective p
  let d := (roundedHandleCover_isLocalDiffeomorph a).mfderivToContinuousLinearEquiv (by simp)
  obtain ⟨u', rfl⟩ := d.surjective u
  obtain ⟨w', rfl⟩ := d.surjective w
  have hcomp (v : TangentSpace 𝓘(ℝ, TraceBase) a) :
      mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (rotatedRoundedHandle R ν) (roundedHandleCover a) (d v) =
      nativeComplexPairTangent (rotatedRoundedHandle R ν (roundedHandleCover a))
        (fderiv ℝ (roundedHandleAngular R ν) a v) := by
    have hh := mfderiv_comp_apply a
      (contMDiff_rotatedRoundedHandle R ν |>.mdifferentiableAt (by simp))
      (roundedHandleCover_isLocalDiffeomorph.mdifferentiable (by simp) a) v
    rw [rotatedRoundedHandle_comp_cover, roundedHandleAngular_mfderiv] at hh
    have hp := congrFun (rotatedRoundedHandle_comp_cover R ν) a
    dsimp only [Function.comp_apply] at hp
    rw [← hp] at hh
    exact hh.symm
  rw [hcomp, hcomp, nativeComplexPairForm_eval]
  exact roundedHandleAngular_area R hν a u' w'

/-- The complete explicit rounded handle is a native proper Lagrangian embedding. -/
theorem rotatedRoundedHandle_isLagrangianEmbedding {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : Complex.normSq ν = 1) :
    nativeComplexPairNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod (𝓡 1))
      (rotatedRoundedHandle R ν) := by
  have hn : ν ≠ 0 := by intro h; simp [h] at hν
  have hiso : nativeComplexPairNondegenerate.IsIsotropicMap (𝓘(ℝ).prod (𝓡 1))
      (rotatedRoundedHandle R ν) :=
    SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mpr
      (fun p u w => rotatedRoundedHandle_area R hν p u w)
  apply hiso.isLagrangianEmbedding_of_finrank
    ⟨(contMDiff_rotatedRoundedHandle R ν).isImmersion_of_injective_mfderiv
      (by simp) (rotatedRoundedHandle_mfderiv_injective hR hn),
      (rotatedRoundedHandle_isClosedEmbedding hR hn).isEmbedding⟩
  simp [Module.finrank_prod, Complex.finrank_real_complex]

end JainFirst.Pairwise.GraphTrace
