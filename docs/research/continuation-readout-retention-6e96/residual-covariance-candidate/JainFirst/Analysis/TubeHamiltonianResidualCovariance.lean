module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.Residual

/-!
# The full Hamiltonian tube derivative and its residual correction

UNCOMPILED RESEARCH SOURCE. The actual nonzero residual is retained.
This extends the production tube-family product-rule proof to arbitrary
centres. Both Gram readers use the same fixed Euclidean identifications;
this does not identify a different ambient extension of a native reader.
-/

@[expose] public noncomputable section

open Filter Function Set Topology
open scoped ContDiff

namespace JainFirst.Analysis

open JainFirst.Pairwise
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy
open JainFirst.Unconditional.StageGluing.BaseCorrection.Onto

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

local notation "Point" => (ℝ × ℝ)

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The fibre derivative of the original common-metric Gram reader,
applied to the actual ambient residual at the displayed full state jet. -/
def tubeReaderResidualCoefficient
    (Jt : ℝ × W → W →L[ℝ] W) (X : ℝ × W → W)
    (τ : Point × E → W) (w : Point) (q : E × E × E) : E →L[ℝ] E :=
  (fderiv ℝ (fun x : E ↦ cobordismFixedBoundary_smoothLeftInverse (vertical τ w x)) q.1).flip
    (tubeAmbientResidualH Jt X τ w q)

/-- The full product rule in the same smooth tube, without a zero
equation. The derivative certificate is the ordinary finite-dimensional
derivative of the literal tube residual. -/
theorem tubeResidualH_hasFDerivAt_apply_with_residual {Jt : ℝ × W → W →L[ℝ] W} {X : ℝ × W → W}
    {τ : Point × E → W} {x η : Point → E} {w : Point}
    (hτ : ContDiffAt ℝ 2 τ (w, x w)) (hx : ContDiffAt ℝ 2 x w) (hη : ContDiffAt ℝ 2 η w)
    (hJ : DifferentiableAt ℝ Jt (w.2, τ (w, x w)))
    (hX : DifferentiableAt ℝ X (w.2, τ (w, x w)))
    (hinj : Injective (vertical τ w (x w)))
    {D : E × E × E →L[ℝ] E} (hD : HasFDerivAt (tubeResidualH Jt X τ w) D (pointJet x w)) :
    D (pointJet η w) = cobordismFixedBoundary_smoothLeftInverse (vertical τ w (x w))
      (ambientVariationH Jt X (tubeFamily τ x η) w) +
        tubeReaderResidualCoefficient Jt X τ w (pointJet x w) (η w) := by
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
  have hRead : DifferentiableAt ℝ
      (fun q : E ↦ cobordismFixedBoundary_smoothLeftInverse (vertical τ w q)) (x w) :=
    hL.comp (x w) (hvert.differentiableAt one_ne_zero)
  have hA : HasDerivAt (fun t : ℝ ↦ cobordismFixedBoundary_smoothLeftInverse
      (vertical τ w (x w + t • η w)))
      (fderiv ℝ (fun q : E ↦ cobordismFixedBoundary_smoothLeftInverse (vertical τ w q))
        (x w) (η w)) 0 :=
    hRead.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hpathE (by simp)
  have hS := hasDerivAt_sliceResidualH (Jt := Jt) (X := X) hM (by rw [hM0]; exact hJ)
    (by rw [hM0]; exact hX)
  have hS0 : sliceResidualH Jt X M w 0 =
      tubeAmbientResidualH Jt X τ w (pointJet x w) := by
    rw [← hevA.self_of_nhds]
    simp only [q, zero_smul, add_zero]
  have hP := hA.clm_apply hS
  have h2 := hR.congr_of_eventuallyEq hev.symm
  have h := h2.unique hP
  rw [hS0] at h
  simpa only [zero_smul, add_zero, tubeReaderResidualCoefficient,
    ContinuousLinearMap.flip_apply, pointJet, add_comm] using h

/-- Full derivative covariance for the same physical source germ and
variation germ. The two reader terms are retained explicitly. The range
and germ hypotheses are geometric inputs, not a coefficient comparison
or a zero equation; concrete applications must derive them. -/
theorem tubeResidualH_derivative_conjugate_with_residual {Jt : ℝ × W → W →L[ℝ] W} {X : ℝ × W → W}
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
    {D₁ D₂ : E × E × E →L[ℝ] E}
    (hD₁ : HasFDerivAt (tubeResidualH Jt X τ₁ w) D₁ (pointJet x₁ w))
    (hD₂ : HasFDerivAt (tubeResidualH Jt X τ₂ w) D₂ (pointJet x₂ w)) :
    D₁ (pointJet η₁ w) = cobordismFixedBoundary_smoothLeftInverse (vertical τ₁ w (x₁ w))
      (vertical τ₂ w (x₂ w) (D₂ (pointJet η₂ w))) +
        tubeReaderResidualCoefficient Jt X τ₁ w (pointJet x₁ w) (η₁ w) -
        cobordismFixedBoundary_smoothLeftInverse (vertical τ₁ w (x₁ w))
          (vertical τ₂ w (x₂ w)
            (tubeReaderResidualCoefficient Jt X τ₂ w (pointJet x₂ w) (η₂ w))) := by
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
  have hJ₂ : DifferentiableAt ℝ Jt (w.2, τ₂ (w, x₂ w)) := by
    rw [← hw]; exact hJ
  have hX₂ : DifferentiableAt ℝ X (w.2, τ₂ (w, x₂ w)) := by
    rw [← hw]; exact hX
  rw [tubeResidualH_hasFDerivAt_apply_with_residual hτ₁ hx₁ hη₁ hJ hX hinj₁ hD₁,
    tubeResidualH_hasFDerivAt_apply_with_residual hτ₂ hx₂ hη₂ hJ₂ hX₂ hinj₂ hD₂, hρ]
  simp only [map_add]
  rw [← smoothLeftInverse_eq_of_range_eq _ _ hinj₂ hrange]
  abel


end JainFirst.Analysis
