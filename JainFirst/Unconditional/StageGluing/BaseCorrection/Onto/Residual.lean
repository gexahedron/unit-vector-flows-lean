module

public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.TubeSmooth

/-!
# The tube residual with an ambient Hamiltonian term (package O1)

A copy of the tube-residual calculus of `CylindricalRegularity/Conjugacy/TubeResidual.lean` and of
`contDiffAt_tubeResidual` (`Conjugacy/TubeSmooth.lean`) carrying an ambient Hamiltonian field
`X : ℝ × W → W`: the ambient Cauchy–Riemann residual of a slice is

  `∂ₛM + Jt(w.2, M)(∂ₜM − X(w.2, M))`.

Every lemma of the originals that does not mention the residual (`timeVariation`,
`hasDerivAt_sliceDerivative`, `vertical`, `horizontal`, `pointJet`, `tubeFamily`,
`fderiv_tube_section_apply`, `contDiffAt_tubeFamily`, `timeVariation_tubeFamily`,
`isOpen_injective_frames`, `smoothLeftInverse_eq_of_range_eq`, `vertical_eq_comp_inr`,
`horizontal_eq_comp_inl`) is reused, not copied.

* `sliceResidualH`, `ambientVariationH`, `tubeAmbientResidualH`, `tubeResidualH`;
* `hasDerivAt_sliceResidualH`, `ambientVariationH_congr`, `contDiffAt_tubeResidualH`,
  `tubeResidualH_hasFDerivAt_apply`, `tubeResidualH_derivative_conjugate`: the statements of the
  originals with `X` and its differentiability (`C¹` where smoothness of the residual is concluded);
* `sliceResidualH_zero`, `ambientVariationH_zero`, `tubeAmbientResidualH_zero`,
  `tubeResidualH_zero`: with `X = 0` the new definitions are the original ones.
-/

@[expose] public noncomputable section

open Filter Function Set Topology
open scoped ContDiff InnerProductSpace

namespace JainFirst.Unconditional.StageGluing.BaseCorrection.Onto

open JainFirst.Pairwise JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false

local notation "Point" => (ℝ × ℝ)

section Variation

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The ambient Cauchy–Riemann residual of the slice `M (t, ·)` at the point `w`, with the ambient
Hamiltonian field `X`. -/
def sliceResidualH (Jt : ℝ × W → W →L[ℝ] W) (X : ℝ × W → W) (M : ℝ × Point → W) (w : Point)
    (t : ℝ) : W :=
  fderiv ℝ (fun w' ↦ M (t, w')) w (1, 0) +
    Jt (w.2, M (t, w)) (fderiv ℝ (fun w' ↦ M (t, w')) w (0, 1) - X (w.2, M (t, w)))

/-- The variation of the slice residual, through the centre slice and the variation field only. -/
def ambientVariationH (Jt : ℝ × W → W →L[ℝ] W) (X : ℝ × W → W) (M : ℝ × Point → W)
    (w : Point) : W :=
  fderiv ℝ (timeVariation M) w (1, 0) +
    (fderiv ℝ Jt (w.2, M (0, w)) (0, timeVariation M w)
        (fderiv ℝ (fun w' ↦ M (0, w')) w (0, 1) - X (w.2, M (0, w))) +
      Jt (w.2, M (0, w)) (fderiv ℝ (timeVariation M) w (0, 1) -
        fderiv ℝ X (w.2, M (0, w)) (0, timeVariation M w)))

/-- With `X = 0` the slice residual is the original one. -/
theorem sliceResidualH_zero (Jt : ℝ × W → W →L[ℝ] W) (M : ℝ × Point → W) (w : Point) :
    sliceResidualH Jt 0 M w = sliceResidual Jt M w := by
  funext t
  simp only [sliceResidualH, sliceResidual, Pi.zero_apply, sub_zero]

/-- With `X = 0` the ambient variation is the original one. -/
theorem ambientVariationH_zero (Jt : ℝ × W → W →L[ℝ] W) (M : ℝ × Point → W) (w : Point) :
    ambientVariationH Jt 0 M w = ambientVariation Jt M w := by
  simp only [ambientVariationH, ambientVariation, Pi.zero_apply, sub_zero, fderiv_zero,
    zero_apply]

/-- **The variation of the slice residual.** -/
theorem hasDerivAt_sliceResidualH {Jt : ℝ × W → W →L[ℝ] W} {X : ℝ × W → W} {M : ℝ × Point → W}
    {w : Point} (hM : ContDiffAt ℝ 2 M (0, w)) (hJ : DifferentiableAt ℝ Jt (w.2, M (0, w)))
    (hX : DifferentiableAt ℝ X (w.2, M (0, w))) :
    HasDerivAt (sliceResidualH Jt X M w) (ambientVariationH Jt X M w) 0 := by
  have hA₁ := hasDerivAt_sliceDerivative hM (1, 0)
  have hA₂ := hasDerivAt_sliceDerivative hM (0, 1)
  have hMt : HasDerivAt (fun t : ℝ ↦ M (t, w)) (timeVariation M w) 0 :=
    (hM.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
      (f := fun t : ℝ ↦ ((t, w) : ℝ × Point)) (hasDerivAt_path w)
  have hpt : HasDerivAt (fun t : ℝ ↦ ((w.2, M (t, w)) : ℝ × W)) ((0 : ℝ), timeVariation M w) 0 :=
    (hasDerivAt_const (0 : ℝ) w.2).prodMk hMt
  have hJt : HasDerivAt (fun t : ℝ ↦ Jt (w.2, M (t, w)))
      (fderiv ℝ Jt (w.2, M (0, w)) (0, timeVariation M w)) 0 :=
    hJ.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun t : ℝ ↦ (w.2, M (t, w))) hpt
  have hXt : HasDerivAt (fun t : ℝ ↦ X (w.2, M (t, w)))
      (fderiv ℝ X (w.2, M (0, w)) (0, timeVariation M w)) 0 :=
    hX.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun t : ℝ ↦ (w.2, M (t, w))) hpt
  exact hA₁.add (hJt.clm_apply (hA₂.sub hXt))

/-- The slice residual at `t = 0` depends only on the centre slice near `w`. -/
theorem sliceResidualH_zero_congr {Jt : ℝ × W → W →L[ℝ] W} {X : ℝ × W → W}
    {M₁ M₂ : ℝ × Point → W} {w : Point}
    (h0 : (fun w' ↦ M₁ (0, w')) =ᶠ[𝓝 w] fun w' ↦ M₂ (0, w')) :
    sliceResidualH Jt X M₁ w 0 = sliceResidualH Jt X M₂ w 0 := by
  have hw : M₁ (0, w) = M₂ (0, w) := h0.self_of_nhds
  simp only [sliceResidualH, h0.fderiv_eq, hw]

/-- **Independence of the ambient variation**: it depends only on the centre slice and the variation
field near `w`. -/
theorem ambientVariationH_congr {Jt : ℝ × W → W →L[ℝ] W} {X : ℝ × W → W}
    {M₁ M₂ : ℝ × Point → W} {w : Point}
    (h0 : (fun w' ↦ M₁ (0, w')) =ᶠ[𝓝 w] fun w' ↦ M₂ (0, w'))
    (hv : timeVariation M₁ =ᶠ[𝓝 w] timeVariation M₂) :
    ambientVariationH Jt X M₁ w = ambientVariationH Jt X M₂ w := by
  have hw : M₁ (0, w) = M₂ (0, w) := h0.self_of_nhds
  have hvw : timeVariation M₁ w = timeVariation M₂ w := hv.self_of_nhds
  simp only [ambientVariationH, h0.fderiv_eq, hv.fderiv_eq, hw, hvw]

end Variation

section Tube

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The ambient residual (with the Hamiltonian field `X`) of the map `w ↦ τ (w, x w)` written
through the value and the two strip derivatives `q = (x w, ∂ₛ x w, ∂ₜ x w)` of the fibre
coordinate. -/
def tubeAmbientResidualH (Jt : ℝ × W → W →L[ℝ] W) (X : ℝ × W → W) (τ : Point × E → W)
    (w : Point) (q : E × E × E) : W :=
  horizontal τ w q.1 (1, 0) + vertical τ w q.1 q.2.1 +
    Jt (w.2, τ (w, q.1)) (horizontal τ w q.1 (0, 1) + vertical τ w q.1 q.2.2 - X (w.2, τ (w, q.1)))

/-- Its readout in the vertical frame (Gram left inverse of the fibre derivative). -/
def tubeResidualH (Jt : ℝ × W → W →L[ℝ] W) (X : ℝ × W → W) (τ : Point × E → W) (w : Point)
    (q : E × E × E) : E :=
  cobordismFixedBoundary_smoothLeftInverse (vertical τ w q.1) (tubeAmbientResidualH Jt X τ w q)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- With `X = 0` the ambient tube residual is the original one. -/
theorem tubeAmbientResidualH_zero (Jt : ℝ × W → W →L[ℝ] W) (τ : Point × E → W) (w : Point) :
    tubeAmbientResidualH Jt 0 τ w = tubeAmbientResidual Jt τ w := by
  funext q
  simp only [tubeAmbientResidualH, tubeAmbientResidual, Pi.zero_apply, sub_zero]

/-- With `X = 0` the residual readout is the original one. -/
theorem tubeResidualH_zero (Jt : ℝ × W → W →L[ℝ] W) (τ : Point × E → W) :
    tubeResidualH Jt 0 τ = tubeResidual Jt τ := by
  funext w q
  simp only [tubeResidualH, tubeResidual, tubeAmbientResidualH_zero]

/-- **The derivative of the residual readout at an actual zero** is the readout of the ambient
variation. -/
theorem tubeResidualH_hasFDerivAt_apply {Jt : ℝ × W → W →L[ℝ] W} {X : ℝ × W → W}
    {τ : Point × E → W} {x η : Point → E} {w : Point}
    (hτ : ContDiffAt ℝ 2 τ (w, x w)) (hx : ContDiffAt ℝ 2 x w) (hη : ContDiffAt ℝ 2 η w)
    (hJ : DifferentiableAt ℝ Jt (w.2, τ (w, x w)))
    (hX : DifferentiableAt ℝ X (w.2, τ (w, x w)))
    (hinj : Injective (vertical τ w (x w)))
    (hzero : tubeAmbientResidualH Jt X τ w (pointJet x w) = 0)
    {D : E × E × E →L[ℝ] E} (hD : HasFDerivAt (tubeResidualH Jt X τ w) D (pointJet x w)) :
    D (pointJet η w) = cobordismFixedBoundary_smoothLeftInverse (vertical τ w (x w))
      (ambientVariationH Jt X (tubeFamily τ x η) w) := by
  set M := tubeFamily τ x η with hMdef
  have hM : ContDiffAt ℝ 2 M (0, w) := contDiffAt_tubeFamily hτ hx hη
  have hM0 : M (0, w) = τ (w, x w) := by simp [hMdef, tubeFamily]
  have hxd : DifferentiableAt ℝ x w := hx.differentiableAt (by norm_num)
  have hηd : DifferentiableAt ℝ η w := hη.differentiableAt (by norm_num)
  -- the affine path of jets
  let q : ℝ → E × E × E := fun t ↦ pointJet x w + t • pointJet η w
  have hq : HasDerivAt q (pointJet η w) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (pointJet η w)).const_add (pointJet x w)
    rw [one_smul] at h
    exact h
  have hR : HasDerivAt (fun t ↦ tubeResidualH Jt X τ w (q t)) (D (pointJet η w)) 0 :=
    hD.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hq (by simp [q])
  -- eventually the residual along the path is the readout of the slice residual
  have hτev : ∀ᶠ p in 𝓝 (w, x w), DifferentiableAt ℝ τ p :=
    (hτ.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hpath : Tendsto (fun t : ℝ ↦ ((w, x w + t • η w) : Point × E)) (𝓝 0) (𝓝 (w, x w)) := by
    have hc : Continuous (fun t : ℝ ↦ ((w, x w + t • η w) : Point × E)) :=
      continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
    simpa using hc.tendsto 0
  have hevA : ∀ᶠ t in 𝓝 (0 : ℝ),
      tubeAmbientResidualH Jt X τ w (q t) = sliceResidualH Jt X M w t := by
    filter_upwards [hpath.eventually hτev] with t ht
    have hy : DifferentiableAt ℝ (fun w' ↦ x w' + t • η w') w := hxd.add (hηd.const_smul t)
    have hfy : fderiv ℝ (fun w' ↦ x w' + t • η w') w = fderiv ℝ x w + t • fderiv ℝ η w :=
      (hxd.hasFDerivAt.add (hηd.hasFDerivAt.const_smul t)).fderiv
    have hs (v : Point) : fderiv ℝ (fun w' ↦ τ (w', x w' + t • η w')) w v =
        horizontal τ w (x w + t • η w) v +
          vertical τ w (x w + t • η w) (fderiv ℝ x w v + t • fderiv ℝ η w v) := by
      have h := fderiv_tube_section_apply (y := fun w' ↦ x w' + t • η w') ht hy v
      rw [hfy] at h
      exact h
    simp only [sliceResidualH, tubeAmbientResidualH, q, pointJet, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hMdef, tubeFamily]
    rw [hs (1, 0), hs (0, 1)]
  have hev : (fun t ↦ tubeResidualH Jt X τ w (q t)) =ᶠ[𝓝 0] fun t ↦
      cobordismFixedBoundary_smoothLeftInverse (vertical τ w (x w + t • η w))
        (sliceResidualH Jt X M w t) := by
    filter_upwards [hevA] with t ht
    rw [tubeResidualH, ht]
    simp only [q, pointJet, Prod.fst_add, Prod.smul_fst]
  -- the derivative of the readout along the path
  have hvert : ContDiffAt ℝ 1 (vertical τ w) (x w) := by
    have h : ContDiffAt ℝ 2 (fun y : E ↦ τ (w, y)) (x w) :=
      hτ.comp (x w) (contDiffAt_const.prodMk contDiffAt_id)
    exact h.fderiv_right (by norm_num)
  have hL : DifferentiableAt ℝ (cobordismFixedBoundary_smoothLeftInverse (E := E) (W := W))
      (vertical τ w (x w)) :=
    (contDiffOn_cobordismFixedBoundary_smoothLeftInverse.contDiffAt
      (isOpen_injective_frames.mem_nhds hinj)).differentiableAt (by simp)
  have hpathE : HasDerivAt (fun t : ℝ ↦ x w + t • η w) (η w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (η w)).const_add (x w)
  have hA : HasDerivAt (fun t : ℝ ↦ cobordismFixedBoundary_smoothLeftInverse
      (vertical τ w (x w + t • η w)))
      (fderiv ℝ cobordismFixedBoundary_smoothLeftInverse (vertical τ w (x w))
        (fderiv ℝ (vertical τ w) (x w) (η w))) 0 := by
    have h1 := (hvert.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
      (x := (0 : ℝ)) hpathE (by simp)
    exact hL.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) h1 (by simp)
  have hS := hasDerivAt_sliceResidualH (Jt := Jt) (X := X) hM (by rw [hM0]; exact hJ)
    (by rw [hM0]; exact hX)
  have hS0 : sliceResidualH Jt X M w 0 = 0 := by
    rw [← hevA.self_of_nhds]
    simpa [q] using hzero
  have hP := hA.clm_apply hS
  rw [hS0, map_zero, zero_add] at hP
  have h2 := hR.congr_of_eventuallyEq hev.symm
  rw [h2.unique hP]
  simp only [zero_smul, add_zero]

/-- **The residual readout is `C¹` in the jet.** -/
theorem contDiffAt_tubeResidualH {Jt : ℝ × W → W →L[ℝ] W} {X : ℝ × W → W} {τ : Point × E → W}
    {w : Point} {x : E}
    (hτ : ContDiffAt ℝ 2 τ (w, x)) (hJ : ContDiffAt ℝ 1 Jt (w.2, τ (w, x)))
    (hX : ContDiffAt ℝ 1 X (w.2, τ (w, x)))
    (hinj : Injective (vertical τ w x)) (p : E × E) :
    ContDiffAt ℝ 1 (tubeResidualH Jt X τ w) (x, p) := by
  let g : E → (Point × E) →L[ℝ] W := fun y ↦ fderiv ℝ τ (w, y)
  have hsl : ContDiffAt ℝ 2 (fun y : E ↦ ((w, y) : Point × E)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have hg : ContDiffAt ℝ 1 g x :=
    (hτ.fderiv_right (m := 1) (by norm_num)).comp x (hsl.of_le (by norm_num))
  have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ τ (w, y) := by
    have hc : Tendsto (fun y : E ↦ ((w, y) : Point × E)) (𝓝 x) (𝓝 (w, x)) :=
      (continuous_const.prodMk continuous_id).tendsto x
    exact hc.eventually ((hτ.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by norm_num))
  let F : E × E × E → E := fun q ↦
    cobordismFixedBoundary_smoothLeftInverse ((g q.1).comp (ContinuousLinearMap.inr ℝ Point E))
      ((g q.1).comp (ContinuousLinearMap.inl ℝ Point E) (1, 0) +
        (g q.1).comp (ContinuousLinearMap.inr ℝ Point E) q.2.1 +
        Jt (w.2, τ (w, q.1)) ((g q.1).comp (ContinuousLinearMap.inl ℝ Point E) (0, 1) +
          (g q.1).comp (ContinuousLinearMap.inr ℝ Point E) q.2.2 - X (w.2, τ (w, q.1))))
  have hev : tubeResidualH Jt X τ w =ᶠ[𝓝 (x, p)] F := by
    have hc : Tendsto (fun q : E × E × E ↦ q.1) (𝓝 (x, p)) (𝓝 x) := continuous_fst.tendsto _
    filter_upwards [hc.eventually hdiff] with q hq
    simp only [tubeResidualH, tubeAmbientResidualH, F, g, vertical_eq_comp_inr hq,
      horizontal_eq_comp_inl hq]
  have hfst : ContDiffAt ℝ 1 (fun q : E × E × E ↦ g q.1) (x, p) :=
    hg.comp (f := fun q : E × E × E ↦ q.1) (x, p) contDiffAt_fst
  have hV : ContDiffAt ℝ 1 (fun q : E × E × E ↦ (g q.1).comp (ContinuousLinearMap.inr ℝ Point E))
      (x, p) := hfst.clm_comp contDiffAt_const
  have hH : ContDiffAt ℝ 1 (fun q : E × E × E ↦ (g q.1).comp (ContinuousLinearMap.inl ℝ Point E))
      (x, p) := hfst.clm_comp contDiffAt_const
  have hpt : ContDiffAt ℝ 1 (fun q : E × E × E ↦ ((w.2, τ (w, q.1)) : ℝ × W)) (x, p) :=
    contDiffAt_const.prodMk
      ((hτ.of_le (by norm_num)).comp (x, p) (contDiffAt_const.prodMk contDiffAt_fst))
  have hJq : ContDiffAt ℝ 1 (fun q : E × E × E ↦ Jt (w.2, τ (w, q.1))) (x, p) :=
    hJ.comp (x, p) hpt
  have hXq : ContDiffAt ℝ 1 (fun q : E × E × E ↦ X (w.2, τ (w, q.1))) (x, p) :=
    hX.comp (x, p) hpt
  have hinj' : Injective ((g x).comp (ContinuousLinearMap.inr ℝ Point E)) := by
    rwa [← vertical_eq_comp_inr hdiff.self_of_nhds]
  have hL : ContDiffAt ℝ 1 (cobordismFixedBoundary_smoothLeftInverse (E := E) (W := W))
      ((g x).comp (ContinuousLinearMap.inr ℝ Point E)) :=
    (contDiffOn_cobordismFixedBoundary_smoothLeftInverse.contDiffAt
      (isOpen_injective_frames.mem_nhds hinj')).of_le (by simp)
  have hR : ContDiffAt ℝ 1 (fun q : E × E × E ↦
      (g q.1).comp (ContinuousLinearMap.inl ℝ Point E) (1, 0) +
        (g q.1).comp (ContinuousLinearMap.inr ℝ Point E) q.2.1 +
        Jt (w.2, τ (w, q.1)) ((g q.1).comp (ContinuousLinearMap.inl ℝ Point E) (0, 1) +
          (g q.1).comp (ContinuousLinearMap.inr ℝ Point E) q.2.2 - X (w.2, τ (w, q.1)))) (x, p) :=
    ((hH.clm_apply contDiffAt_const).add (hV.clm_apply contDiffAt_snd.fst)).add
      (hJq.clm_apply (((hH.clm_apply contDiffAt_const).add
        (hV.clm_apply contDiffAt_snd.snd)).sub hXq))
  have hF : ContDiffAt ℝ 1 F (x, p) :=
    (ContDiffAt.comp (g := cobordismFixedBoundary_smoothLeftInverse)
      (f := fun q : E × E × E ↦ (g q.1).comp (ContinuousLinearMap.inr ℝ Point E)) (x, p) hL
        hV).clm_apply hR
  exact hF.congr_of_eventuallyEq hev

end Tube

section Readout

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Conjugacy of the two residual derivatives** (with the ambient Hamiltonian field `X`). Two tubes
describing the same map and the same variation field near `w`, at an actual zero, with injective
fibre derivatives of the same range at the centre: the derivative of the first readout in the jet of
`η₁` is the change of frame `readout₁ ∘ vertical₂` applied to the derivative of the second readout in
the jet of `η₂`. -/
theorem tubeResidualH_derivative_conjugate {Jt : ℝ × W → W →L[ℝ] W} {X : ℝ × W → W}
    {τ₁ τ₂ : Point × E → W} {x₁ x₂ η₁ η₂ : Point → E} {w : Point}
    (hτ₁ : ContDiffAt ℝ 2 τ₁ (w, x₁ w)) (hτ₂ : ContDiffAt ℝ 2 τ₂ (w, x₂ w))
    (hx₁ : ContDiffAt ℝ 2 x₁ w) (hx₂ : ContDiffAt ℝ 2 x₂ w)
    (hη₁ : ContDiffAt ℝ 2 η₁ w) (hη₂ : ContDiffAt ℝ 2 η₂ w)
    (hJ : DifferentiableAt ℝ Jt (w.2, τ₁ (w, x₁ w)))
    (hX : DifferentiableAt ℝ X (w.2, τ₁ (w, x₁ w)))
    (hinj₁ : Injective (vertical τ₁ w (x₁ w))) (hinj₂ : Injective (vertical τ₂ w (x₂ w)))
    (hrange : LinearMap.range (vertical τ₁ w (x₁ w) : E →ₗ[ℝ] W) =
      LinearMap.range (vertical τ₂ w (x₂ w) : E →ₗ[ℝ] W))
    (hmap : (fun w' ↦ τ₁ (w', x₁ w')) =ᶠ[𝓝 w] fun w' ↦ τ₂ (w', x₂ w'))
    (hvar : (fun w' ↦ vertical τ₁ w' (x₁ w') (η₁ w')) =ᶠ[𝓝 w]
      fun w' ↦ vertical τ₂ w' (x₂ w') (η₂ w'))
    (hzero : tubeAmbientResidualH Jt X τ₁ w (pointJet x₁ w) = 0)
    {D₁ D₂ : E × E × E →L[ℝ] E}
    (hD₁ : HasFDerivAt (tubeResidualH Jt X τ₁ w) D₁ (pointJet x₁ w))
    (hD₂ : HasFDerivAt (tubeResidualH Jt X τ₂ w) D₂ (pointJet x₂ w)) :
    D₁ (pointJet η₁ w) = cobordismFixedBoundary_smoothLeftInverse (vertical τ₁ w (x₁ w))
      (vertical τ₂ w (x₂ w) (D₂ (pointJet η₂ w))) := by
  have hM₁ : ContDiffAt ℝ 2 (tubeFamily τ₁ x₁ η₁) (0, w) := contDiffAt_tubeFamily hτ₁ hx₁ hη₁
  have hM₂ : ContDiffAt ℝ 2 (tubeFamily τ₂ x₂ η₂) (0, w) := contDiffAt_tubeFamily hτ₂ hx₂ hη₂
  have h0 : (fun w' ↦ tubeFamily τ₁ x₁ η₁ (0, w')) =ᶠ[𝓝 w]
      fun w' ↦ tubeFamily τ₂ x₂ η₂ (0, w') := by
    filter_upwards [hmap] with w' hw'
    simpa [tubeFamily] using hw'
  -- the variation fields agree near `w`
  have hcont (M : ℝ × Point → W) (hM : ContDiffAt ℝ 2 M (0, w)) :
      ∀ᶠ w' in 𝓝 w, DifferentiableAt ℝ M (0, w') := by
    have hc : Tendsto (fun w' : Point ↦ ((0 : ℝ), w')) (𝓝 w) (𝓝 (0, w)) :=
      (continuous_const.prodMk continuous_id).tendsto w
    exact hc.eventually ((hM.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
  have hτev (τ : Point × E → W) (x : Point → E) (hτ : ContDiffAt ℝ 2 τ (w, x w))
      (hx : ContDiffAt ℝ 2 x w) : ∀ᶠ w' in 𝓝 w, DifferentiableAt ℝ τ (w', x w') := by
    have hc : Tendsto (fun w' : Point ↦ (w', x w')) (𝓝 w) (𝓝 (w, x w)) :=
      (continuousAt_id.prodMk hx.continuousAt).tendsto
    exact hc.eventually ((hτ.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
  have hv : timeVariation (tubeFamily τ₁ x₁ η₁) =ᶠ[𝓝 w] timeVariation (tubeFamily τ₂ x₂ η₂) := by
    filter_upwards [hcont _ hM₁, hcont _ hM₂, hτev τ₁ x₁ hτ₁ hx₁, hτev τ₂ x₂ hτ₂ hx₂, hvar]
      with w' h₁ h₂ h₃ h₄ h₅
    rw [timeVariation_tubeFamily h₃ h₁, timeVariation_tubeFamily h₄ h₂]
    exact h₅
  have hρ := ambientVariationH_congr (Jt := Jt) (X := X) h0 hv
  have hw : τ₁ (w, x₁ w) = τ₂ (w, x₂ w) := hmap.self_of_nhds
  have hzero₂ : tubeAmbientResidualH Jt X τ₂ w (pointJet x₂ w) = 0 := by
    have hx₁d : DifferentiableAt ℝ x₁ w := hx₁.differentiableAt (by norm_num)
    have hx₂d : DifferentiableAt ℝ x₂ w := hx₂.differentiableAt (by norm_num)
    have e₁ (v : Point) := fderiv_tube_section_apply (τ := τ₁) (y := x₁)
      (hτ₁.differentiableAt two_ne_zero) hx₁d v
    have e₂ (v : Point) := fderiv_tube_section_apply (τ := τ₂) (y := x₂)
      (hτ₂.differentiableAt two_ne_zero) hx₂d v
    have hf := hmap.fderiv_eq (𝕜 := ℝ)
    have h₁ : tubeAmbientResidualH Jt X τ₁ w (pointJet x₁ w) =
        fderiv ℝ (fun w' ↦ τ₁ (w', x₁ w')) w (1, 0) +
          Jt (w.2, τ₁ (w, x₁ w)) (fderiv ℝ (fun w' ↦ τ₁ (w', x₁ w')) w (0, 1) -
            X (w.2, τ₁ (w, x₁ w))) := by
      rw [e₁, e₁]; simp only [tubeAmbientResidualH, pointJet]
    have h₂ : tubeAmbientResidualH Jt X τ₂ w (pointJet x₂ w) =
        fderiv ℝ (fun w' ↦ τ₂ (w', x₂ w')) w (1, 0) +
          Jt (w.2, τ₂ (w, x₂ w)) (fderiv ℝ (fun w' ↦ τ₂ (w', x₂ w')) w (0, 1) -
            X (w.2, τ₂ (w, x₂ w))) := by
      rw [e₂, e₂]; simp only [tubeAmbientResidualH, pointJet]
    rw [h₂, ← hf, ← hw, ← h₁, hzero]
  have hJ₂ : DifferentiableAt ℝ Jt (w.2, τ₂ (w, x₂ w)) := by
    rw [← hw]; exact hJ
  have hX₂ : DifferentiableAt ℝ X (w.2, τ₂ (w, x₂ w)) := by
    rw [← hw]; exact hX
  rw [tubeResidualH_hasFDerivAt_apply hτ₁ hx₁ hη₁ hJ hX hinj₁ hzero hD₁,
    tubeResidualH_hasFDerivAt_apply hτ₂ hx₂ hη₂ hJ₂ hX₂ hinj₂ hzero₂ hD₂, hρ]
  exact smoothLeftInverse_eq_of_range_eq _ _ hinj₂ hrange _

end Readout

end JainFirst.Unconditional.StageGluing.BaseCorrection.Onto
