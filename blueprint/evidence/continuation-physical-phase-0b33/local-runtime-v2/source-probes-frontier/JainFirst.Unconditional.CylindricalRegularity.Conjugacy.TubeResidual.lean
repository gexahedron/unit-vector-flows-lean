module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientLeftInverse

/-!
# The vertical readout of the ambient Cauchy–Riemann residual of a tube (package X5, step C3)

Normed-space calculus only. A *tube* is a map `τ : Point × E → W` (strip point, fibre coordinate ↦ ambient
point); the residual of the map `w ↦ τ (w, x w)` is read through the derivative of the strip and the fibre
derivative of the tube:

* `tubeAmbientResidual Jt τ w q` (ambient, `q` = value and the two strip derivatives of the fibre
  coordinate) and `tubeResidual Jt τ w q`, its vertical readout through the smooth Gram left inverse;
* `tubeResidual_hasFDerivAt_apply`: at an actual zero, the derivative of `tubeResidual` in the jet of a
  variation `η` is the readout of the **ambient variation** `ambientVariation Jt (tubeFamily τ x η) w`;
* `ambientVariation_congr`: the ambient variation depends only on the centre map and the variation field
  near `w` (symmetric second derivatives);
* `smoothLeftInverse_eq_of_range_eq`: two Gram readouts of injective frames with the same range differ by
  the change of frame;
* `tubeResidual_derivative_conjugate`: the derivatives of the residual readouts of two tubes describing the
  same strip and the same variation are conjugate by `readout₁ ∘ vertical₂`.
-/

@[expose] public noncomputable section

open Filter Function Set Topology
open scoped ContDiff InnerProductSpace

namespace JainFirst.Unconditional.CylindricalRegularity.Conjugacy

open JainFirst.Pairwise

set_option autoImplicit false

local notation "Point" => (ℝ × ℝ)

section Variation

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The time derivative at `t = 0` of a two-parameter family of maps. -/
def timeVariation (M : ℝ × Point → W) (w : Point) : W := fderiv ℝ M (0, w) (1, 0)

/-- The ambient Cauchy–Riemann residual of the slice `M (t, ·)` at the point `w`. -/
def sliceResidual (Jt : ℝ × W → W →L[ℝ] W) (M : ℝ × Point → W) (w : Point) (t : ℝ) : W :=
  fderiv ℝ (fun w' ↦ M (t, w')) w (1, 0) +
    Jt (w.2, M (t, w)) (fderiv ℝ (fun w' ↦ M (t, w')) w (0, 1))

/-- The variation of the slice residual, through the centre slice and the variation field only. -/
def ambientVariation (Jt : ℝ × W → W →L[ℝ] W) (M : ℝ × Point → W) (w : Point) : W :=
  fderiv ℝ (timeVariation M) w (1, 0) +
    (fderiv ℝ Jt (w.2, M (0, w)) (0, timeVariation M w) (fderiv ℝ (fun w' ↦ M (0, w')) w (0, 1)) +
      Jt (w.2, M (0, w)) (fderiv ℝ (timeVariation M) w (0, 1)))

theorem hasDerivAt_path (w : Point) :
    HasDerivAt (fun t : ℝ ↦ ((t, w) : ℝ × Point)) ((1 : ℝ), (0 : Point)) 0 :=
  (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) w)

/-- **Mixed derivative.** The `t`-derivative of the strip derivative of the slice is the strip derivative
of the variation field (symmetry of second derivatives). -/
theorem hasDerivAt_sliceDerivative {M : ℝ × Point → W} {w : Point} (hM : ContDiffAt ℝ 2 M (0, w))
    (v : Point) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fun w' ↦ M (t, w')) w v)
      (fderiv ℝ (timeVariation M) w v) 0 := by
  set f := fderiv ℝ M with hfdef
  have hf1 : ContDiffAt ℝ 1 f (0, w) := hM.fderiv_right (by norm_num)
  have hfd : HasFDerivAt f (fderiv ℝ f (0, w)) (0, w) := (hf1.differentiableAt one_ne_zero).hasFDerivAt
  have hdiff : ∀ᶠ p in 𝓝 ((0 : ℝ), w), DifferentiableAt ℝ M p :=
    (hM.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hcont : Tendsto (fun t : ℝ ↦ ((t, w) : ℝ × Point)) (𝓝 0) (𝓝 (0, w)) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  have hev : (fun t : ℝ ↦ fderiv ℝ (fun w' ↦ M (t, w')) w v) =ᶠ[𝓝 0]
      fun t ↦ f (t, w) (0, v) := by
    filter_upwards [hcont.eventually hdiff] with t ht
    have h := ht.hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)
    rw [show (fun w' ↦ M (t, w')) = M ∘ fun w' ↦ (t, w') from rfl, h.fderiv]
    rfl
  have h1 : HasDerivAt (fun t : ℝ ↦ f (t, w)) (fderiv ℝ f (0, w) (1, 0)) 0 :=
    hfd.comp_hasDerivAt (x := (0 : ℝ)) (f := fun t : ℝ ↦ ((t, w) : ℝ × Point)) (hasDerivAt_path w)
  have h2 : HasDerivAt (fun t : ℝ ↦ f (t, w) (0, v)) (fderiv ℝ f (0, w) (1, 0) (0, v)) 0 := by
    have h := h1.clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ), v))
    simpa using h
  have hsym := hM.isSymmSndFDerivAt (by simp)
  have hval : fderiv ℝ (timeVariation M) w v = fderiv ℝ f (0, w) (1, 0) (0, v) := by
    have hc : HasFDerivAt (fun w' ↦ f (0, w')) ((fderiv ℝ f (0, w)).comp
        (ContinuousLinearMap.inr ℝ ℝ Point)) w :=
      hfd.comp w (hasFDerivAt_prodMk_right (0 : ℝ) w)
    have ht := hc.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : Point)) w)
    have he : timeVariation M = fun w' ↦ f (0, w') (1, 0) := rfl
    rw [he, ht.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.inr_apply]
    exact hsym _ _
  rw [hval]
  exact h2.congr_of_eventuallyEq hev

/-- **The variation of the slice residual.** -/
theorem hasDerivAt_sliceResidual {Jt : ℝ × W → W →L[ℝ] W} {M : ℝ × Point → W} {w : Point}
    (hM : ContDiffAt ℝ 2 M (0, w)) (hJ : DifferentiableAt ℝ Jt (w.2, M (0, w))) :
    HasDerivAt (sliceResidual Jt M w) (ambientVariation Jt M w) 0 := by
  have hA₁ := hasDerivAt_sliceDerivative hM (1, 0)
  have hA₂ := hasDerivAt_sliceDerivative hM (0, 1)
  have hMt : HasDerivAt (fun t : ℝ ↦ M (t, w)) (timeVariation M w) 0 :=
    (hM.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
      (f := fun t : ℝ ↦ ((t, w) : ℝ × Point)) (hasDerivAt_path w)
  have hJt : HasDerivAt (fun t : ℝ ↦ Jt (w.2, M (t, w)))
      (fderiv ℝ Jt (w.2, M (0, w)) (0, timeVariation M w)) 0 :=
    hJ.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun t : ℝ ↦ (w.2, M (t, w)))
      ((hasDerivAt_const (0 : ℝ) w.2).prodMk hMt)
  exact hA₁.add (hJt.clm_apply hA₂)

/-- The slice residual at `t = 0` depends only on the centre slice near `w`. -/
theorem sliceResidual_zero_congr {Jt : ℝ × W → W →L[ℝ] W} {M₁ M₂ : ℝ × Point → W} {w : Point}
    (h0 : (fun w' ↦ M₁ (0, w')) =ᶠ[𝓝 w] fun w' ↦ M₂ (0, w')) :
    sliceResidual Jt M₁ w 0 = sliceResidual Jt M₂ w 0 := by
  have hw : M₁ (0, w) = M₂ (0, w) := h0.self_of_nhds
  simp only [sliceResidual, h0.fderiv_eq, hw]

/-- **Independence of the ambient variation**: it depends only on the centre slice and the variation
field near `w`. -/
theorem ambientVariation_congr {Jt : ℝ × W → W →L[ℝ] W} {M₁ M₂ : ℝ × Point → W} {w : Point}
    (h0 : (fun w' ↦ M₁ (0, w')) =ᶠ[𝓝 w] fun w' ↦ M₂ (0, w'))
    (hv : timeVariation M₁ =ᶠ[𝓝 w] timeVariation M₂) :
    ambientVariation Jt M₁ w = ambientVariation Jt M₂ w := by
  have hw : M₁ (0, w) = M₂ (0, w) := h0.self_of_nhds
  have hvw : timeVariation M₁ w = timeVariation M₂ w := hv.self_of_nhds
  simp only [ambientVariation, h0.fderiv_eq, hv.fderiv_eq, hw, hvw]

end Variation

section Tube

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Fibre derivative of a tube. -/
def vertical (τ : Point × E → W) (w : Point) (x : E) : E →L[ℝ] W :=
  fderiv ℝ (fun y ↦ τ (w, y)) x

/-- Strip derivative of a tube at a fixed fibre coordinate. -/
def horizontal (τ : Point × E → W) (w : Point) (x : E) : Point →L[ℝ] W :=
  fderiv ℝ (fun w' ↦ τ (w', x)) w

/-- The ambient residual of the map `w ↦ τ (w, x w)` written through the value and the two strip
derivatives `q = (x w, ∂ₛ x w, ∂ₜ x w)` of the fibre coordinate. -/
def tubeAmbientResidual (Jt : ℝ × W → W →L[ℝ] W) (τ : Point × E → W) (w : Point)
    (q : E × E × E) : W :=
  horizontal τ w q.1 (1, 0) + vertical τ w q.1 q.2.1 +
    Jt (w.2, τ (w, q.1)) (horizontal τ w q.1 (0, 1) + vertical τ w q.1 q.2.2)

/-- Its readout in the vertical frame (Gram left inverse of the fibre derivative). -/
def tubeResidual (Jt : ℝ × W → W →L[ℝ] W) (τ : Point × E → W) (w : Point) (q : E × E × E) : E :=
  cobordismFixedBoundary_smoothLeftInverse (vertical τ w q.1) (tubeAmbientResidual Jt τ w q)

/-- The pointwise jet (value and the two strip derivatives). -/
def pointJet (x : Point → E) (w : Point) : E × E × E :=
  (x w, fderiv ℝ x w (1, 0), fderiv ℝ x w (0, 1))

/-- The family of maps obtained by moving the fibre coordinate `x` along `η`. -/
def tubeFamily (τ : Point × E → W) (x η : Point → E) : ℝ × Point → W :=
  fun p ↦ τ (p.2, x p.2 + p.1 • η p.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- Chain rule for a section of a tube. -/
theorem fderiv_tube_section_apply {τ : Point × E → W} {y : Point → E} {w : Point}
    (hτ : DifferentiableAt ℝ τ (w, y w)) (hy : DifferentiableAt ℝ y w) (v : Point) :
    fderiv ℝ (fun w' ↦ τ (w', y w')) w v =
      horizontal τ w (y w) v + vertical τ w (y w) (fderiv ℝ y w v) := by
  have hg : HasFDerivAt (fun w' : Point ↦ (w', y w'))
      ((ContinuousLinearMap.id ℝ Point).prod (fderiv ℝ y w)) w :=
    (hasFDerivAt_id w).prodMk hy.hasFDerivAt
  have h := hτ.hasFDerivAt.comp w hg
  have hh : HasFDerivAt (fun w' : Point ↦ τ (w', y w))
      ((fderiv ℝ τ (w, y w)).comp (ContinuousLinearMap.inl ℝ Point E)) w :=
    hτ.hasFDerivAt.comp w (hasFDerivAt_prodMk_left w (y w))
  have hv : HasFDerivAt (fun z : E ↦ τ (w, z))
      ((fderiv ℝ τ (w, y w)).comp (ContinuousLinearMap.inr ℝ Point E)) (y w) :=
    hτ.hasFDerivAt.comp (y w) (hasFDerivAt_prodMk_right w (y w))
  rw [show (fun w' ↦ τ (w', y w')) = τ ∘ fun w' ↦ (w', y w') from rfl, h.fderiv, horizontal,
    vertical, hh.fderiv, hv.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem contDiffAt_tubeFamily {τ : Point × E → W} {x η : Point → E} {w : Point} {n : ℕ∞}
    (hτ : ContDiffAt ℝ n τ (w, x w)) (hx : ContDiffAt ℝ n x w) (hη : ContDiffAt ℝ n η w) :
    ContDiffAt ℝ n (tubeFamily τ x η) (0, w) := by
  have hg : ContDiffAt ℝ n (fun p : ℝ × Point ↦ (p.2, x p.2 + p.1 • η p.2)) (0, w) :=
    contDiffAt_snd.prodMk ((hx.comp _ contDiffAt_snd).add
      (contDiffAt_fst.smul (hη.comp _ contDiffAt_snd)))
  have hτ' : ContDiffAt ℝ n τ ((fun p : ℝ × Point ↦ (p.2, x p.2 + p.1 • η p.2)) (0, w)) := by
    simpa using hτ
  exact hτ'.comp (0, w) hg

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- The variation field of `tubeFamily` is the fibre derivative applied to `η`. -/
theorem timeVariation_tubeFamily {τ : Point × E → W} {x η : Point → E} {w : Point}
    (hτ : DifferentiableAt ℝ τ (w, x w)) (hM : DifferentiableAt ℝ (tubeFamily τ x η) (0, w)) :
    timeVariation (tubeFamily τ x η) w = vertical τ w (x w) (η w) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ tubeFamily τ x η (t, w))
      (fderiv ℝ (tubeFamily τ x η) (0, w) (1, 0)) 0 :=
    hM.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun t : ℝ ↦ ((t, w) : ℝ × Point))
      (hasDerivAt_path w)
  have hv : HasFDerivAt (fun z : E ↦ τ (w, z)) (vertical τ w (x w)) (x w) := by
    have h := hτ.hasFDerivAt.comp (x w) (hasFDerivAt_prodMk_right w (x w))
    exact h.differentiableAt.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ ↦ x w + t • η w) (η w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (η w)).const_add (x w)
  have h2 : HasDerivAt (fun t : ℝ ↦ tubeFamily τ x η (t, w)) (vertical τ w (x w) (η w)) 0 := by
    have h := hv.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hl (by simp)
    exact h
  exact h1.unique h2

/-- Openness of injective frames (local copy, in the generality used here). -/
theorem isOpen_injective_frames : IsOpen {L : E →L[ℝ] W | Injective L} := by
  apply isOpen_iff_mem_nhds.2
  intro L hL
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (show Injective L from hL)
  have he : P.comp L = (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap :=
    ContinuousLinearMap.ext hP
  have hi : (P.comp L).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ E, he.symm⟩
  have hc : Continuous (fun Q : E →L[ℝ] W ↦ P.comp Q) := continuous_const.clm_comp continuous_id
  have hn : ∀ᶠ B in 𝓝 L, (P.comp B).IsInvertible := hc.continuousAt.eventually hi.eventually_nhds
  filter_upwards [hn] with B hB
  exact fun a b hab ↦ hB.injective (congrArg P hab)

/-- **The derivative of the residual readout at an actual zero** is the readout of the ambient
variation. -/
theorem tubeResidual_hasFDerivAt_apply {Jt : ℝ × W → W →L[ℝ] W} {τ : Point × E → W}
    {x η : Point → E} {w : Point}
    (hτ : ContDiffAt ℝ 2 τ (w, x w)) (hx : ContDiffAt ℝ 2 x w) (hη : ContDiffAt ℝ 2 η w)
    (hJ : DifferentiableAt ℝ Jt (w.2, τ (w, x w)))
    (hinj : Injective (vertical τ w (x w)))
    (hzero : tubeAmbientResidual Jt τ w (pointJet x w) = 0)
    {D : E × E × E →L[ℝ] E} (hD : HasFDerivAt (tubeResidual Jt τ w) D (pointJet x w)) :
    D (pointJet η w) = cobordismFixedBoundary_smoothLeftInverse (vertical τ w (x w))
      (ambientVariation Jt (tubeFamily τ x η) w) := by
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
  have hR : HasDerivAt (fun t ↦ tubeResidual Jt τ w (q t)) (D (pointJet η w)) 0 :=
    hD.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hq (by simp [q])
  -- eventually the residual along the path is the readout of the slice residual
  have hτev : ∀ᶠ p in 𝓝 (w, x w), DifferentiableAt ℝ τ p :=
    (hτ.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hpath : Tendsto (fun t : ℝ ↦ ((w, x w + t • η w) : Point × E)) (𝓝 0) (𝓝 (w, x w)) := by
    have hc : Continuous (fun t : ℝ ↦ ((w, x w + t • η w) : Point × E)) :=
      continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
    simpa using hc.tendsto 0
  have hevA : ∀ᶠ t in 𝓝 (0 : ℝ), tubeAmbientResidual Jt τ w (q t) = sliceResidual Jt M w t := by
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
    simp only [sliceResidual, tubeAmbientResidual, q, pointJet, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hMdef, tubeFamily]
    rw [hs (1, 0), hs (0, 1)]
  have hev : (fun t ↦ tubeResidual Jt τ w (q t)) =ᶠ[𝓝 0] fun t ↦
      cobordismFixedBoundary_smoothLeftInverse (vertical τ w (x w + t • η w))
        (sliceResidual Jt M w t) := by
    filter_upwards [hevA] with t ht
    rw [tubeResidual, ht]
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
  have hS := hasDerivAt_sliceResidual (Jt := Jt) hM (by rw [hM0]; exact hJ)
  have hS0 : sliceResidual Jt M w 0 = 0 := by
    rw [← hevA.self_of_nhds]
    simpa [q] using hzero
  have hP := hA.clm_apply hS
  rw [hS0, map_zero, zero_add] at hP
  have h2 := hR.congr_of_eventuallyEq hev.symm
  rw [h2.unique hP]
  simp only [zero_smul, add_zero]

end Tube

section Readout

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Two Gram readouts of frames with the same range** differ exactly by the change of frame, on the
whole ambient space (both kill the Euclidean orthogonal complement of the common range). -/
theorem smoothLeftInverse_eq_of_range_eq (A B : E →L[ℝ] W) (hB : Injective B)
    (hAB : LinearMap.range (A : E →ₗ[ℝ] W) = LinearMap.range (B : E →ₗ[ℝ] W)) (y : W) :
    cobordismFixedBoundary_smoothLeftInverse A y =
      cobordismFixedBoundary_smoothLeftInverse A (B (cobordismFixedBoundary_smoothLeftInverse B y)) := by
  let e := cobordismFixedBoundary_euclideanSource (E := E)
  let wE := cobordismFixedBoundary_euclideanSource (E := W)
  let A₂ := cobordismFixedBoundary_euclideanMatrix A
  let B₂ := cobordismFixedBoundary_euclideanMatrix B
  have hB₂ : Injective B₂ := wE.injective.comp (hB.comp e.symm.injective)
  have hGB := cobordismFixedBoundary_gramInvertible B₂ hB₂
  -- the residual of the `B`-projection
  let c := cobordismFixedBoundary_hilbertLeftInverse B₂ (wE y)
  have hc : c = ((cobordismFixedBoundary_realAdjoint B₂).comp B₂).inverse
      (cobordismFixedBoundary_realAdjoint B₂ (wE y)) := rfl
  have hBc : ContinuousLinearMap.adjoint B₂ (B₂ c) = ContinuousLinearMap.adjoint B₂ (wE y) := by
    have h := (hGB.inverse_apply_eq (x := c)).1 hc.symm
    exact h.symm
  set z := wE y - B₂ c with hz
  have hzB : ContinuousLinearMap.adjoint B₂ z = 0 := by
    rw [hz, map_sub, hBc, sub_self]
  have hzA : ContinuousLinearMap.adjoint A₂ z = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).1
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hmem : ∃ b, B₂ b = A₂ (ContinuousLinearMap.adjoint A₂ z) := by
      have h1 : A (e.symm (ContinuousLinearMap.adjoint A₂ z)) ∈ LinearMap.range (B : E →ₗ[ℝ] W) := by
        rw [← hAB]; exact LinearMap.mem_range_self _ _
      obtain ⟨b, hb⟩ := h1
      exact ⟨e b, by
        change wE (B (e.symm (e b))) = wE (A (e.symm _))
        rw [e.symm_apply_apply]
        exact congrArg wE hb⟩
    obtain ⟨b, hb⟩ := hmem
    rw [← hb, ← ContinuousLinearMap.adjoint_inner_left, hzB, inner_zero_left]
  have hsplit : wE y = B₂ c + z := by rw [hz]; abel
  change e.symm (cobordismFixedBoundary_hilbertLeftInverse A₂ (wE y)) =
    e.symm (cobordismFixedBoundary_hilbertLeftInverse A₂ (wE (B (e.symm c))))
  congr 1
  have hBc' : wE (B (e.symm c)) = B₂ c := rfl
  rw [hBc', hsplit, map_add]
  have h0 : cobordismFixedBoundary_hilbertLeftInverse A₂ z = 0 := by
    change ((cobordismFixedBoundary_realAdjoint A₂).comp A₂).inverse
      (ContinuousLinearMap.adjoint A₂ z) = 0
    rw [hzA, map_zero]
  rw [h0, add_zero]

/-- **Conjugacy of the two residual derivatives.** Two tubes describing the same map and the same
variation field near `w`, at an actual zero, with injective fibre derivatives of the same range at the
centre: the derivative of the first readout in the jet of `η₁` is the change of frame
`readout₁ ∘ vertical₂` applied to the derivative of the second readout in the jet of `η₂`. -/
theorem tubeResidual_derivative_conjugate {Jt : ℝ × W → W →L[ℝ] W}
    {τ₁ τ₂ : Point × E → W} {x₁ x₂ η₁ η₂ : Point → E} {w : Point}
    (hτ₁ : ContDiffAt ℝ 2 τ₁ (w, x₁ w)) (hτ₂ : ContDiffAt ℝ 2 τ₂ (w, x₂ w))
    (hx₁ : ContDiffAt ℝ 2 x₁ w) (hx₂ : ContDiffAt ℝ 2 x₂ w)
    (hη₁ : ContDiffAt ℝ 2 η₁ w) (hη₂ : ContDiffAt ℝ 2 η₂ w)
    (hJ : DifferentiableAt ℝ Jt (w.2, τ₁ (w, x₁ w)))
    (hinj₁ : Injective (vertical τ₁ w (x₁ w))) (hinj₂ : Injective (vertical τ₂ w (x₂ w)))
    (hrange : LinearMap.range (vertical τ₁ w (x₁ w) : E →ₗ[ℝ] W) =
      LinearMap.range (vertical τ₂ w (x₂ w) : E →ₗ[ℝ] W))
    (hmap : (fun w' ↦ τ₁ (w', x₁ w')) =ᶠ[𝓝 w] fun w' ↦ τ₂ (w', x₂ w'))
    (hvar : (fun w' ↦ vertical τ₁ w' (x₁ w') (η₁ w')) =ᶠ[𝓝 w]
      fun w' ↦ vertical τ₂ w' (x₂ w') (η₂ w'))
    (hzero : tubeAmbientResidual Jt τ₁ w (pointJet x₁ w) = 0)
    {D₁ D₂ : E × E × E →L[ℝ] E}
    (hD₁ : HasFDerivAt (tubeResidual Jt τ₁ w) D₁ (pointJet x₁ w))
    (hD₂ : HasFDerivAt (tubeResidual Jt τ₂ w) D₂ (pointJet x₂ w)) :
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
  have hρ := ambientVariation_congr (Jt := Jt) h0 hv
  have hzero₂ : tubeAmbientResidual Jt τ₂ w (pointJet x₂ w) = 0 := by
    have hx₁d : DifferentiableAt ℝ x₁ w := hx₁.differentiableAt (by norm_num)
    have hx₂d : DifferentiableAt ℝ x₂ w := hx₂.differentiableAt (by norm_num)
    have e₁ (v : Point) := fderiv_tube_section_apply (τ := τ₁) (y := x₁)
      (hτ₁.differentiableAt two_ne_zero) hx₁d v
    have e₂ (v : Point) := fderiv_tube_section_apply (τ := τ₂) (y := x₂)
      (hτ₂.differentiableAt two_ne_zero) hx₂d v
    have hf := hmap.fderiv_eq (𝕜 := ℝ)
    have hw : τ₁ (w, x₁ w) = τ₂ (w, x₂ w) := hmap.self_of_nhds
    have h₁ : tubeAmbientResidual Jt τ₁ w (pointJet x₁ w) =
        fderiv ℝ (fun w' ↦ τ₁ (w', x₁ w')) w (1, 0) +
          Jt (w.2, τ₁ (w, x₁ w)) (fderiv ℝ (fun w' ↦ τ₁ (w', x₁ w')) w (0, 1)) := by
      rw [e₁, e₁]; simp only [tubeAmbientResidual, pointJet]
    have h₂ : tubeAmbientResidual Jt τ₂ w (pointJet x₂ w) =
        fderiv ℝ (fun w' ↦ τ₂ (w', x₂ w')) w (1, 0) +
          Jt (w.2, τ₂ (w, x₂ w)) (fderiv ℝ (fun w' ↦ τ₂ (w', x₂ w')) w (0, 1)) := by
      rw [e₂, e₂]; simp only [tubeAmbientResidual, pointJet]
    rw [h₂, ← hf, ← hw, ← h₁, hzero]
  have hJ₂ : DifferentiableAt ℝ Jt (w.2, τ₂ (w, x₂ w)) := by
    have hw : τ₁ (w, x₁ w) = τ₂ (w, x₂ w) := hmap.self_of_nhds
    rw [← hw]; exact hJ
  rw [tubeResidual_hasFDerivAt_apply hτ₁ hx₁ hη₁ hJ hinj₁ hzero hD₁,
    tubeResidual_hasFDerivAt_apply hτ₂ hx₂ hη₂ hJ₂ hinj₂ hzero₂ hD₂, hρ]
  exact smoothLeftInverse_eq_of_range_eq _ _ hinj₂ hrange _

end Readout

end JainFirst.Unconditional.CylindricalRegularity.Conjugacy
