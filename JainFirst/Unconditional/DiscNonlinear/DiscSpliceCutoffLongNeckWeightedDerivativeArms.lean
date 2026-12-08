module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedDerivativeCore
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedStripArmHardy
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedLocalTrace
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedDiscArmHardy
import all JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedDiscArmHardy

/-! Actual signed strip and Cayley first-jet bounds, with the two
checked marked Hardy estimates and exact original measured transport.
The supplied physical frame and derivatives are not reselected. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "Point" => (ℝ × ℝ)

private theorem markedPuncture_referenceDerivative_fourth
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℂ → V} (hf : ContDiff ℝ 1 f) (S : Set ℂ) :
    (∫⁻ z in S, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 4)) =
      eLpNorm (fun z ↦ ‖fderiv ℝ f z‖) 4 ((volume : Measure ℂ).restrict S) ^ (4 : ℕ) := by
  have hD : AEStronglyMeasurable (fderiv ℝ f) ((volume : Measure ℂ).restrict S) :=
    (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable
  rw [eLpNorm_norm _ hD]
  exact markedPuncture_fourth_lintegral_eq_eLpNorm hD

private theorem markedPuncture_discCoordinate_measurable
    (upper : Bool) (node ε : ℝ) : Measurable (discCoordinate upper node ε) := by
  let ζ := sideCoordinate upper node
  have hζ : Measurable ζ := (sideCoordinate_contDiff upper node).continuous.measurable
  have hCut : Measurable insertionCutoff := insertionCutoff_contDiff.continuous.measurable
  have hHeight : Measurable (fun p : Point ↦ ε * insertionCutoff (ζ p)) :=
    measurable_const.mul (hCut.comp hζ)
  have hY : Measurable (fun p : Point ↦ I * ((ε * insertionCutoff (ζ p) : ℝ) : ℂ)) :=
    measurable_const.mul (Complex.ofRealCLM.continuous.measurable.comp hHeight)
  change Measurable (fun p : Point ↦ cutoffCayley insertionCutoff ε (ζ p))
  exact (hζ.sub hY).div (hζ.add hY)

/-- The supported native subtraction satisfies the derivative estimate's
exact local germ hypothesis wherever the given cutoff is locally one and
the original section has the actual arm readback. The unchanged physical
`-1` core is not required to belong to that region. -/
theorem markedPuncture_cutNodalSub_eventuallyEq_framedTail
    {V : Type*} {E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (κ : Point → ℝ) (u : Point → E) (A : Point → V →L[ℝ] E) (n : V)
    (f : ℂ → V) (ψ : Point → ℂ) {p : Point}
    (hκ : ∀ᶠ z in 𝓝[Floer.closedStrip] p, κ z = 1)
    (hu : ∀ᶠ z in 𝓝[Floer.closedStrip] p, u z = A z (f (ψ z))) :
    markedPunctureCutNodalSub κ u A n =ᶠ[𝓝[Floer.closedStrip] p]
      markedPunctureFramedTail A f ψ n := by
  filter_upwards [hκ,hu] with z hz hRead
  exact markedPuncture_cutNodalSub_eq_framedTail_at κ u A n f ψ hz hRead

/-- For each of the two actual Cartesian derivative slots, the held
strip-arm jet is bounded by the reference derivative on the genuine
marked half-ball. `K₀+K₁` comes from the actual scale bound a≤1,
not an assumed rescaled frame. -/
theorem markedPuncture_stripArm_weightedDerivative_fourth
    {V : Type*} {E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (upper : Bool) (node : ℝ) {ε δ M K₀ K₁ : ℝ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    {U : Set Point} (hU : MeasurableSet U) (hStrip : U ⊆ Floer.openStrip)
    (hCore : ∀ p ∈ U, ‖sideCoordinate upper node p‖ < 1 / 8)
    (hArm : ∀ p ∈ U, ε ≤ radialRadius ε (sideCoordinate upper node p) ^ 2)
    (hRadius : ∀ p ∈ U, radialRadius ε (sideCoordinate upper node p) ≤ 1)
    (dir : Point) (hDir : dir = (1,0) ∨ dir = (0,1))
    {f : ℂ → V} (hf : ContDiff ℝ 1 f)
    (A : Point → V →L[ℝ] E) (DA : Point → Point →L[ℝ] (V →L[ℝ] E))
    (hA : ∀ p ∈ U, HasFDerivWithinAt A (DA p) Floer.closedStrip p)
    (hFrame : ∀ p ∈ U, ‖A p‖ ≤ M)
    (hFrameDeriv : ∀ p ∈ U, ‖DA p dir‖ ≤ K₀+K₁)
    (ξ : Point → E)
    (hRead : ∀ p ∈ U, ξ =ᶠ[𝓝[Floer.closedStrip] p]
      markedPunctureFramedTail A f (sideCoordinate upper node) (f 0)) :
    let C := Real.exp (δ * (|node| + 1/8))
    let L := eLpNorm (fun z ↦ ‖fderiv ℝ f z‖) 4 ((volume : Measure ℂ).restrict markedPunctureStripReference)
    (∫⁻ p in U, ENNReal.ofReal
      (‖(markedPunctureNeckWeight ε (sideCoordinate upper node p) *
        (faceSourceFactor upper node ε p * Real.exp (δ * |p.1|))) •
        fderivWithin ℝ ξ Floer.closedStrip p dir‖^4) ∂faceConformalMeasure upper node ε) ≤
      8 * (ENNReal.ofReal (M*C) ^ (4 : ℕ) * L ^ (4 : ℕ) +
        ENNReal.ofReal (K₀+K₁) ^ (4 : ℕ) * (ENNReal.ofReal (2*C) ^ (4 : ℕ) * (2*L) ^ (4 : ℕ))) := by
  let ζ := sideCoordinate upper node
  let w (p : Point) := markedPunctureNeckWeight ε (ζ p)
  let a := faceSourceFactor upper node ε
  let e (p : Point) := Real.exp (δ * |p.1|)
  let C := Real.exp (δ * (|node| + 1/8))
  let μ := faceConformalMeasure upper node ε
  let S := markedPunctureStripReference
  let L := eLpNorm (fun z ↦ ‖fderiv ℝ f z‖) 4 ((volume : Measure ℂ).restrict S)
  let g (z : ℂ) := ENNReal.ofReal (‖fderiv ℝ f z‖^4)
  have hz : Measurable ζ := (sideCoordinate_contDiff upper node).continuous.measurable
  have hD (p : Point) : DifferentiableAt ℝ ζ p :=
    (hasFDerivAt_sideCoordinate upper node p).differentiableAt
  have hDil (p : Point) : ‖fderiv ℝ ζ p dir‖ ≤ (1 : ℝ) := by
    change ‖fderiv ℝ (sideCoordinate upper node) p dir‖ ≤ 1
    rw [(hasFDerivAt_sideCoordinate upper node p).fderiv]
    rcases hDir with rfl | rfl
    · rw [sideLinear_one_zero,norm_sideSign]
    · rw [sideLinear_zero_one,norm_mul,Complex.norm_I,sideLinear_one_zero,norm_sideSign,one_mul]
  have hFrm (p : Point) (hp : p ∈ U) : a p * ‖DA p dir‖ ≤ K₀+K₁ := by
    calc
      _ ≤ a p*(K₀+K₁) := mul_le_mul_of_nonneg_left (hFrameDeriv p hp)
        (faceSourceFactor_pos upper node hε p).le
      _ ≤ 1*(K₀+K₁) := mul_le_mul_of_nonneg_right
        (faceSourceFactor_bounds upper node hε p).2 (add_nonneg hK₀ hK₁)
      _ = _ := one_mul _
  have hImg : ζ '' U ⊆ S := by
    rintro z ⟨p,hp,rfl⟩
    exact ⟨mem_closedBall_zero_iff.mpr (hCore p hp).le,
      sideCoordinate_mem_halfPlane upper node (openStrip_subset_closedStrip (hStrip hp))⟩
  have hImgInt : (∫⁻ z in ζ '' U, g z) ≤ L ^ (4 : ℕ) := by
    exact (lintegral_mono_set hImg).trans_eq (markedPuncture_referenceDerivative_fourth hf S)
  have hMeasure : (∫⁻ p in U, ENNReal.ofReal ((w p*a p*1)^4) *
      g (ζ p) ∂μ) ≤ L ^ (4 : ℕ) := by
    simp only [mul_one]
    have hBase := (markedPuncture_stripArm_measuredLp_fourth upper node hε hU hStrip hCore hArm hRadius g).2
    exact hBase.trans hImgInt
  have hHardy : (∫⁻ p in U, ENNReal.ofReal (‖(w p*e p) • (f (ζ p) - f 0)‖^4) ∂μ) ≤
      ENNReal.ofReal (2*C) ^ (4 : ℕ) * (2*L) ^ (4 : ℕ) := by
    let A₀ : Point → V →L[ℝ] V := fun _ ↦ ContinuousLinearMap.id ℝ V
    have hA₀ (p : Point) (_ : p ∈ U) : ‖A₀ p‖ ≤ (1 : ℝ) := ContinuousLinearMap.norm_id_le
    simpa only [mul_one] using
      markedPuncture_stripArm_weightedValue_Hardy_fourth upper node hε hδ zero_le_one
        hU hStrip hCore hArm hRadius hf A₀ hA₀ (fun p ↦ f (ζ p)-f 0)
        (fun _ _ ↦ rfl)
  exact markedPuncture_weightedDir_fourth_of_signed_transport upper node hε hδ hM
    (add_nonneg hK₀ hK₁) hU hStrip hCore dir ζ (fun _ ↦ 1) hz (fun p _ ↦ hD p)
    (fun p _ ↦ hDil p) hf (f 0) A DA hA hFrame hFrm ξ hRead hMeasure hHardy

/-- For each actual Cartesian derivative slot on the held-scale
disc arm, the exact signed Cayley main term and Hardy frame term
are measured on the original core. The derivative bound
`K₀+K₁ λ` for the genuine frame reads as `K₀+2 K₁` in the
physical scale, using both a≤1 and aλ≤2. -/
theorem markedPuncture_discArm_weightedDerivative_fourth
    {V : Type*} {E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (upper : Bool) (node : ℝ) {ε δ M K₀ K₁ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    {U : Set Point} (hU : MeasurableSet U) (hStrip : U ⊆ Floer.openStrip)
    (hCore : ∀ p ∈ U, ‖sideCoordinate upper node p‖ < 1 / 8)
    (hArm : ∀ p ∈ U, radialRadius ε (sideCoordinate upper node p) ^ 2 ≤ ε)
    (dir : Point) (hDir : dir = (1,0) ∨ dir = (0,1))
    {f : ℂ → V} (hf : ContDiff ℝ 1 f)
    (A : Point → V →L[ℝ] E) (DA : Point → Point →L[ℝ] (V →L[ℝ] E))
    (hA : ∀ p ∈ U, HasFDerivWithinAt A (DA p) Floer.closedStrip p)
    (hFrame : ∀ p ∈ U, ‖A p‖ ≤ M)
    (hFrameDeriv : ∀ p ∈ U, ‖DA p dir‖ ≤ K₀ +
      K₁*‖fderiv ℝ (discCoordinate upper node ε) p (1,0)‖)
    (ξ : Point → E)
    (hRead : ∀ p ∈ U, ξ =ᶠ[𝓝[Floer.closedStrip] p]
      markedPunctureFramedTail A f (discCoordinate upper node ε) (f 1)) :
    let C := Real.exp (δ * (|node| + 1/8))
    let L := eLpNorm (fun z ↦ ‖fderiv ℝ f z‖) 4
      ((volume : Measure ℂ).restrict (closedBall (0 : ℂ) 1))
    (∫⁻ p in U, ENNReal.ofReal
      (‖(markedPunctureNeckWeight ε (sideCoordinate upper node p) *
        (faceSourceFactor upper node ε p * Real.exp (δ * |p.1|))) •
        fderivWithin ℝ ξ Floer.closedStrip p dir‖^4) ∂faceConformalMeasure upper node ε) ≤
      8 * (ENNReal.ofReal (M*C) ^ (4 : ℕ) * (4 * L ^ (4 : ℕ)) +
        ENNReal.ofReal (K₀+2*K₁) ^ (4 : ℕ) *
          (ENNReal.ofReal (4*C) ^ (4 : ℕ) * (4 * (2*L) ^ (4 : ℕ)))) := by
  let ζ := sideCoordinate upper node
  let d := discCoordinate upper node ε
  let dil (p : Point) := ‖fderiv ℝ d p (1,0)‖
  let w (p : Point) := markedPunctureNeckWeight ε (ζ p)
  let a := faceSourceFactor upper node ε
  let e (p : Point) := Real.exp (δ * |p.1|)
  let C := Real.exp (δ * (|node| + 1/8))
  let μ := faceConformalMeasure upper node ε
  let S := closedBall (0 : ℂ) 1
  let L := eLpNorm (fun z ↦ ‖fderiv ℝ f z‖) 4 ((volume : Measure ℂ).restrict S)
  let g (z : ℂ) := ENNReal.ofReal (‖fderiv ℝ f z‖^4)
  have hd : Measurable d := markedPuncture_discCoordinate_measurable upper node ε
  have hStrip' : U ⊆ Floer.closedStrip := hStrip.trans openStrip_subset_closedStrip
  have hD (p : Point) (hp : p ∈ U) : DifferentiableAt ℝ d p :=
    differentiableAt_discCoordinate upper node hε (hStrip' hp)
  have hDil (p : Point) (hp : p ∈ U) : ‖fderiv ℝ d p dir‖ ≤ dil p := by
    rcases hDir with rfl | rfl
    · exact le_rfl
    · change ‖fderiv ℝ (discCoordinate upper node ε) p (0,1)‖ ≤ dil p
      rw [fderiv_discCoordinate_core_cauchyRiemann upper node hε (hStrip' hp) (hCore p hp),
        norm_mul,Complex.norm_I,one_mul]
  have hFrm (p : Point) (hp : p ∈ U) : a p * ‖DA p dir‖ ≤ K₀+2*K₁ := by
    obtain ⟨ha,hScaledDil⟩ := markedPuncture_core_sourceFactor_and_scaledCayley_bound
      upper node hε (hStrip' hp) (hCore p hp)
    calc
      _ ≤ a p*(K₀+K₁*dil p) := mul_le_mul_of_nonneg_left (hFrameDeriv p hp)
        (faceSourceFactor_pos upper node hε p).le
      _ = a p*K₀ + (a p*dil p)*K₁ := by ring
      _ ≤ 1*K₀ + 2*K₁ := add_le_add (mul_le_mul_of_nonneg_right ha hK₀)
        (mul_le_mul_of_nonneg_right hScaledDil hK₁)
      _ = _ := by rw [one_mul]
  have hImg : d '' U ⊆ S := by
    rintro z ⟨p,hp,rfl⟩
    exact mem_closedBall_zero_iff.mpr (discCoordinate_norm_le_one upper node hε (hStrip' hp))
  have hImgInt : (∫⁻ z in d '' U, g z) ≤ L ^ (4 : ℕ) := by
    exact (lintegral_mono_set hImg).trans_eq (markedPuncture_referenceDerivative_fourth hf S)
  have hMeasure : (∫⁻ p in U, ENNReal.ofReal ((w p*a p*dil p)^4) *
      g (d p) ∂μ) ≤ 4 * L ^ (4 : ℕ) := by
    have hBase := (markedPuncture_discArm_measuredLp_fourth upper node hε hε₁ hU hStrip hCore hArm g).2
    exact hBase.trans (mul_le_mul_right hImgInt 4)
  have hHardy : (∫⁻ p in U, ENNReal.ofReal (‖(w p*e p) • (f (d p) - f 1)‖^4) ∂μ) ≤
      ENNReal.ofReal (4*C) ^ (4 : ℕ) * (4 * (2*L) ^ (4 : ℕ)) := by
    let A₀ : Point → V →L[ℝ] V := fun _ ↦ ContinuousLinearMap.id ℝ V
    have hA₀ (p : Point) (_ : p ∈ U) : ‖A₀ p‖ ≤ (1 : ℝ) := ContinuousLinearMap.norm_id_le
    simpa only [mul_one] using
      markedPuncture_discArm_weightedValue_Hardy_fourth upper node hε hε₁ hδ zero_le_one
        hU hStrip hCore hArm hf A₀ hA₀ (fun p ↦ f (d p)-f 1)
        (fun _ _ ↦ rfl)
  exact markedPuncture_weightedDir_fourth_of_signed_transport upper node hε hδ hM
    (add_nonneg hK₀ (mul_nonneg (by norm_num) hK₁)) hU hStrip hCore dir d dil hd hD hDil
    hf (f 1) A DA hA hFrame hFrm ξ hRead hMeasure hHardy

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_cutNodalSub_eventuallyEq_framedTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_cutNodalSub_eventuallyEq_framedTail

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_stripArm_weightedDerivative_fourth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_stripArm_weightedDerivative_fourth

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_discArm_weightedDerivative_fourth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedPuncture_discArm_weightedDerivative_fourth
