module

public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.TubeResidual

/-!
# Physical first variations with a Hamiltonian forcing term

The native height residual is not the zero-Hamiltonian residual: after
an ambient readout it has an additional smooth zeroth-order term. The
first variation of that term depends only on the common physical centre
and variation. Thus the existing physical Cauchy--Riemann comparison
remains valid when the same forcing is retained in both charts.

This is pointwise calculus, not a weighted-domain conjugacy or an onto
transfer theorem. In the native application the forcing is the ambient
readout of `-J X_H`, with the original height Hamiltonian unchanged.
-/

@[expose] public noncomputable section

open Filter Function Set Topology
open scoped ContDiff

namespace JainFirst.Pairwise.NativeBaseQuotientHamiltonianForcing

open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false

local notation "Point" => (ℝ × ℝ)

section Variation

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The extra zeroth-order physical forcing in a parameterized map. The
first component of its argument is the original transverse time. -/
def forcingVariation (B : ℝ × W → W) (M : ℝ × Point → W) (w : Point) : W :=
  fderiv ℝ B (w.2, M (0, w)) (0, timeVariation M w)

/-- The full physical residual retains the same forcing in every chart. -/
def forcedSliceResidual (Jt : ℝ × W → W →L[ℝ] W) (B : ℝ × W → W)
    (M : ℝ × Point → W) (w : Point) (t : ℝ) : W :=
  sliceResidual Jt M w t + B (w.2, M (t, w))

/-- Its physical first variation, including the derivative of the
zeroth-order forcing in the actual variation direction. -/
def forcedAmbientVariation (Jt : ℝ × W → W →L[ℝ] W) (B : ℝ × W → W)
    (M : ℝ × Point → W) (w : Point) : W :=
  ambientVariation Jt M w + forcingVariation B M w

/-- The chain rule for the zeroth-order forcing does not require the
forcing to vanish at the original strip. -/
theorem hasDerivAt_forcing {B : ℝ × W → W} {M : ℝ × Point → W} {w : Point}
    (hM : DifferentiableAt ℝ M (0, w))
    (hB : DifferentiableAt ℝ B (w.2, M (0, w))) :
    HasDerivAt (fun t : ℝ ↦ B (w.2, M (t, w))) (forcingVariation B M w) 0 := by
  have hMt : HasDerivAt (fun t : ℝ ↦ M (t, w)) (timeVariation M w) 0 :=
    hM.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
      (f := fun t : ℝ ↦ ((t, w) : ℝ × Point)) (hasDerivAt_path w)
  exact hB.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
    (f := fun t : ℝ ↦ (w.2, M (t, w)))
    ((hasDerivAt_const (0 : ℝ) w.2).prodMk hMt)

/-- Two chart readouts with the same physical centre and variation have
exactly the same first variation of the original forcing term. -/
theorem forcingVariation_congr {B : ℝ × W → W} {M₁ M₂ : ℝ × Point → W} {w : Point}
    (h0 : M₁ (0, w) = M₂ (0, w)) (hv : timeVariation M₁ w = timeVariation M₂ w) :
    forcingVariation B M₁ w = forcingVariation B M₂ w := by
  simp only [forcingVariation, h0, hv]

/-- Full physical linearization, without dropping the derivative of the
original Hamiltonian forcing. -/
theorem hasDerivAt_forcedSliceResidual
    {Jt : ℝ × W → W →L[ℝ] W} {B : ℝ × W → W}
    {M : ℝ × Point → W} {w : Point}
    (hM : ContDiffAt ℝ 2 M (0, w))
    (hJ : DifferentiableAt ℝ Jt (w.2, M (0, w)))
    (hB : DifferentiableAt ℝ B (w.2, M (0, w))) :
    HasDerivAt (forcedSliceResidual Jt B M w) (forcedAmbientVariation Jt B M w) 0 :=
  (hasDerivAt_sliceResidual hM hJ).add (hasDerivAt_forcing
    (hM.differentiableAt (by norm_num)) hB)

/-- The derivative of a moving readout cancels only because the FULL
Hamiltonian residual vanishes. The unforced part and the forcing are not
required to vanish separately. -/
theorem hasDerivAt_readoutForcedSliceResidual
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Jt : ℝ × W → W →L[ℝ] W} {B : ℝ × W → W}
    {M : ℝ × Point → W} {w : Point} {L : ℝ → W →L[ℝ] E} {L' : W →L[ℝ] E}
    (hM : ContDiffAt ℝ 2 M (0, w))
    (hJ : DifferentiableAt ℝ Jt (w.2, M (0, w)))
    (hB : DifferentiableAt ℝ B (w.2, M (0, w)))
    (hL : HasDerivAt L L' 0) (hZero : forcedSliceResidual Jt B M w 0 = 0) :
    HasDerivAt (fun t ↦ L t (forcedSliceResidual Jt B M w t))
      (L 0 (forcedAmbientVariation Jt B M w)) 0 := by
  have h := hL.clm_apply (hasDerivAt_forcedSliceResidual hM hJ hB)
  simpa only [hZero, map_zero, zero_add] using h

/-- The full residual at the centre agrees in two charts describing the
same physical strip. This does not assume the forcing is zero. -/
theorem forcedSliceResidual_zero_congr
    {Jt : ℝ × W → W →L[ℝ] W} {B : ℝ × W → W}
    {M₁ M₂ : ℝ × Point → W} {w : Point}
    (h0 : (fun w' ↦ M₁ (0, w')) =ᶠ[𝓝 w] fun w' ↦ M₂ (0, w')) :
    forcedSliceResidual Jt B M₁ w 0 = forcedSliceResidual Jt B M₂ w 0 := by
  exact congrArg₂ (· + ·) (sliceResidual_zero_congr h0)
    (congrArg (fun y ↦ B (w.2, y)) h0.self_of_nhds)

/-- The full first variation depends only on the common physical centre
and variation field, with the original forcing retained literally. -/
theorem forcedAmbientVariation_congr
    {Jt : ℝ × W → W →L[ℝ] W} {B : ℝ × W → W}
    {M₁ M₂ : ℝ × Point → W} {w : Point}
    (h0 : (fun w' ↦ M₁ (0, w')) =ᶠ[𝓝 w] fun w' ↦ M₂ (0, w'))
    (hv : timeVariation M₁ =ᶠ[𝓝 w] timeVariation M₂) :
    forcedAmbientVariation Jt B M₁ w = forcedAmbientVariation Jt B M₂ w :=
  congrArg₂ (· + ·) (ambientVariation_congr h0 hv)
    (forcingVariation_congr h0.self_of_nhds hv.self_of_nhds)

/-- In particular, the derivatives of the two full residual families
agree whenever their physical centres and variation fields agree. -/
theorem deriv_forcedSliceResidual_congr
    {Jt : ℝ × W → W →L[ℝ] W} {B : ℝ × W → W}
    {M₁ M₂ : ℝ × Point → W} {w : Point}
    (hM₁ : ContDiffAt ℝ 2 M₁ (0, w)) (hM₂ : ContDiffAt ℝ 2 M₂ (0, w))
    (hJ : DifferentiableAt ℝ Jt (w.2, M₁ (0, w)))
    (hB : DifferentiableAt ℝ B (w.2, M₁ (0, w)))
    (h0 : (fun w' ↦ M₁ (0, w')) =ᶠ[𝓝 w] fun w' ↦ M₂ (0, w'))
    (hv : timeVariation M₁ =ᶠ[𝓝 w] timeVariation M₂) :
    deriv (forcedSliceResidual Jt B M₁ w) 0 = deriv (forcedSliceResidual Jt B M₂ w) 0 := by
  have hw : M₁ (0, w) = M₂ (0, w) := h0.self_of_nhds
  rw [(hasDerivAt_forcedSliceResidual hM₁ hJ hB).deriv,
    (hasDerivAt_forcedSliceResidual hM₂ (hw ▸ hJ) (hw ▸ hB)).deriv]
  exact forcedAmbientVariation_congr h0 hv

/-- The forcing variation in a concrete tube is the derivative of the
same forcing applied to the physical fibre variation, not the raw source
coordinate variation. -/
theorem forcingVariation_tubeFamily
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ × W → W} {τ : Point × E → W} {x η : Point → E} {w : Point}
    (hτ : DifferentiableAt ℝ τ (w, x w))
    (hM : DifferentiableAt ℝ (tubeFamily τ x η) (0, w)) :
    forcingVariation B (tubeFamily τ x η) w =
      fderiv ℝ B (w.2, τ (w, x w)) (0, vertical τ w (x w) (η w)) := by
  rw [forcingVariation, timeVariation_tubeFamily hτ hM]
  simp only [tubeFamily, zero_smul, add_zero]

/-- The Hamiltonian forcing piece of two actual tube linearizations
agrees when the two tubes describe the same physical centre and tangent.
The two source fibre spaces may be different. -/
theorem forcingVariation_tube_congr
    {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {B : ℝ × W → W} {τ₁ : Point × E₁ → W} {τ₂ : Point × E₂ → W}
    {x₁ η₁ : Point → E₁} {x₂ η₂ : Point → E₂} {w : Point}
    (hτ₁ : DifferentiableAt ℝ τ₁ (w, x₁ w))
    (hτ₂ : DifferentiableAt ℝ τ₂ (w, x₂ w))
    (hM₁ : DifferentiableAt ℝ (tubeFamily τ₁ x₁ η₁) (0, w))
    (hM₂ : DifferentiableAt ℝ (tubeFamily τ₂ x₂ η₂) (0, w))
    (h0 : τ₁ (w, x₁ w) = τ₂ (w, x₂ w))
    (hv : vertical τ₁ w (x₁ w) (η₁ w) = vertical τ₂ w (x₂ w) (η₂ w)) :
    forcingVariation B (tubeFamily τ₁ x₁ η₁) w =
      forcingVariation B (tubeFamily τ₂ x₂ η₂) w := by
  rw [forcingVariation_tubeFamily hτ₁ hM₁, forcingVariation_tubeFamily hτ₂ hM₂, h0, hv]

end Variation

end JainFirst.Pairwise.NativeBaseQuotientHamiltonianForcing

/-- info: 'JainFirst.Pairwise.NativeBaseQuotientHamiltonianForcing.hasDerivAt_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseQuotientHamiltonianForcing.hasDerivAt_forcing

/-- info: 'JainFirst.Pairwise.NativeBaseQuotientHamiltonianForcing.hasDerivAt_forcedSliceResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseQuotientHamiltonianForcing.hasDerivAt_forcedSliceResidual

/-- info: 'JainFirst.Pairwise.NativeBaseQuotientHamiltonianForcing.forcedAmbientVariation_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseQuotientHamiltonianForcing.forcedAmbientVariation_congr

/-- info: 'JainFirst.Pairwise.NativeBaseQuotientHamiltonianForcing.deriv_forcedSliceResidual_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseQuotientHamiltonianForcing.deriv_forcedSliceResidual_congr


/-- info: 'JainFirst.Pairwise.NativeBaseQuotientHamiltonianForcing.forcingVariation_tube_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseQuotientHamiltonianForcing.forcingVariation_tube_congr


/-- info: 'JainFirst.Pairwise.NativeBaseQuotientHamiltonianForcing.hasDerivAt_readoutForcedSliceResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseQuotientHamiltonianForcing.hasDerivAt_readoutForcedSliceResidual
