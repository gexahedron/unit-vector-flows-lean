module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsEnergy
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsAnchoredLongitudinal
public import JainFirst.Pairwise.NativeSelectedContinuationSectionNativeZero
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTubeValueSmooth

/-! Reconstruction does not choose a different initial tube, derivative, weight,
or representative. A physically smooth completed zero has a smooth fibre
coordinate in the very same tube, hence satisfies the exact original equation.
Its finite energy is then proved from its actual ambient longitudinal derivative. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer Floer.V4 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval

variable {E H M A Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ planes)
  (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
  (feature : C(Square, Z)) (hFeature : ContDiffOn ℝ ∞ (stripMap feature) Floer.closedStrip)
  (readout : Z × E → A) (hReadout : ContDiff ℝ ∞ readout)
  (hPhysical : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : E) S.radius,
    readout (stripMap feature z, x) = i (S.tube (z, x)))

omit [ProperSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]
  [CompleteSpace Z] [I.Boundaryless] [IsManifold I ∞ M] in
include hReadout hPhysical in
/-- Vertical nondegeneracy is inherited from the true native tubular derivative
and the actual smooth ambient embedding, even on a closed edge. -/
theorem continuation_verticalReadout_injective {w : Point} (hw : w ∈ Floer.closedStrip)
    {x : E} (hx : x ∈ ball (0 : E) S.radius) :
    Injective ((fderiv ℝ readout (stripMap feature w, x)).comp
      (ContinuousLinearMap.inr ℝ Z E)) := by
  let f : E → M := fun y ↦ S.tube (w, y)
  let r : E → A := fun y ↦ readout (stripMap feature w, y)
  have hf : MDifferentiableAt 𝓘(ℝ, E) I f x := by
    have hs : ContMDiffOn 𝓘(ℝ, E) I ∞ f (ball 0 S.radius) :=
      S.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn.contMDiffOn
        (fun _ hy ↦ ⟨hw, hy⟩)
    exact ((hs x hx).contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt I 𝓘(ℝ, A) i (f x) :=
    i.contMDiff.mdifferentiableAt (by simp)
  have hr : r =ᶠ[𝓝 x] (i ∘ f) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact hPhysical w hw y hy
  let L : E →L[ℝ] A := (fderiv ℝ readout (stripMap feature w, x)).comp
    (ContinuousLinearMap.inr ℝ Z E)
  have hd : HasFDerivAt r L x :=
    (hReadout.differentiable (by simp) _).hasFDerivAt.comp x
      ((hasFDerivAt_const (stripMap feature w) x).prodMk (hasFDerivAt_id x))
  have hm : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, A) (i ∘ f) x
      ((mfderiv I 𝓘(ℝ, A) i (f x)).comp (mfderiv 𝓘(ℝ, E) I f x)) :=
    hi.hasMFDerivAt.comp x hf.hasMFDerivAt
  have he : fderiv ℝ (i ∘ f) x = (mfderiv I 𝓘(ℝ, A) i (f x)).comp
      (mfderiv 𝓘(ℝ, E) I f x) := by
    have hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A) (i ∘ f) x = fderiv ℝ (i ∘ f) x :=
      mfderiv_eq_fderiv
    exact hc.symm.trans hm.mfderiv
  have hL : L = (mfderiv I 𝓘(ℝ, A) i (f x)).comp ((S.tube_frame w x hx).symm : E →L[ℝ] _) := by
    rw [← hd.fderiv, hr.fderiv_eq, he]
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (mfderiv I 𝓘(ℝ, A) i (f x)) (S.tube_frame_symm w x hx v).symm
  rw [show (fderiv ℝ readout (stripMap feature w, x)).comp
      (ContinuousLinearMap.inr ℝ Z E) = L from rfl, hL]
  exact (i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (f x)).comp
    (S.tube_frame w x hx).symm.injective

omit [FiniteDimensional ℝ A] [I.Boundaryless] [IsManifold I ∞ M] in
include hFeature hReadout hPhysical in
/-- Smoothness of the literal physical map implies closed-strip smoothness of
the original coordinate; no independently chosen coordinate inverse is used. -/
theorem continuation_value_smooth_of_physicalSmooth {b : StripW1p δ planes 4}
    (hb : b ∈ S.region) (hSmooth : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) Floer.closedStrip) :
    ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) Floer.closedStrip := by
  let ξ : Point → E := S.fullBoundedValue b
  let y : Point → A := i ∘ stripMap (S.map b)
  have hy : ContDiffOn ℝ ∞ y Floer.closedStrip := (i.contMDiff.comp_contMDiffOn hSmooth).contDiffOn
  have heq : EqOn y (fun w : Point ↦ readout (stripMap feature w, ξ w)) Floer.closedStrip := by
    intro w hw
    have hwVal : S.fullBoundedValue b w ∈ ball 0 S.radius :=
      S.value_ball hb (closedStripValuePoint w)
    exact (congrArg i (S.stripMap_eq_tube_fullBoundedValue hb hw)).trans
      (hPhysical w hw _ hwVal).symm
  intro w hw
  have hx : ξ w ∈ ball (0 : E) S.radius := S.value_ball hb (closedStripValuePoint w)
  have hI := S.continuation_verticalReadout_injective i feature readout hReadout hPhysical hw hx
  obtain ⟨R, hR⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional_domain hI
  refine contDiffWithinAt_of_parametricImage hReadout hw (hFeature w hw)
    (S.fullBoundedValue b).continuous.continuousWithinAt (hy w hw) heq R ?_
  intro v
  exact hR v

variable {form : SmoothTwoForm I M}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}
  (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  (Ψ : StripW1p δ planes 4 × HilbertParameters → Lp E 4 (volume.restrict Floer.openStrip))
  (hCoreZero : ∀ b ∈ S.core, ∀ a, Ψ (b, a) = 0 ↔
    ∀ z ∈ Floer.openStrip, continuationNativeResidual (family.data a) (S.map b) z = 0)
  (hEnds : ∀ b t, S.map b (chordStart, t) = output t ∧ S.map b (chordFinish, t) = input t)
  (hSides : ∀ b ∈ S.region, ∀ t,
    S.map b (t, chordStart) ∈ lower t ∧ S.map b (t, chordFinish) ∈ upper t)
  (normalize : A → M) {Oa : Set A} (hOa : IsOpen Oa)
  (hNormalize : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize Oa)
  (hImage : range i ⊆ Oa) (hLeft : LeftInverse normalize i)

include hFeature hReadout hPhysical hCoreZero hEnds hSides hOa hNormalize hImage hLeft in
/-- Weight-completed zero to genuine native solution, at the same parameter
and with precisely the literal physical map and original asymptotic chords.
The analytic input is closed-strip physical smoothness and bounded first
jet of the original feature. The centre already has L² velocity by its full
end jets, so no energy of the desired map or feature decay is assumed. -/
theorem continuation_native_of_completed_zero
    (hδ : 0 < δ) {b : StripW1p δ planes 4} (hb : b ∈ S.region) (a : HilbertParameters)
    (hz : Ψ (b, a) = 0)
    (hSmooth : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) Floer.closedStrip)
    (B : ℝ) (hB : 0 ≤ B)
    (hBχ : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap feature) Floer.closedStrip z‖ ≤ B)
    (a₀ : HilbertParameters) (u : ContinuationStrip (family.data a₀) lower upper input output)
    (hMap : S.map 0 = u.map)
    (hEnd : ContinuationStripFullEndJets u δ)
    (hInput : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) (Icc 0 1))
    (hOutput : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) (Icc 0 1)) :
    ∃ v : ContinuationStrip (family.data a) lower upper input output, v.map = S.map b := by
  have hξ := S.continuation_value_smooth_of_physicalSmooth i feature hFeature
    readout hReadout hPhysical hb hSmooth
  have hc := S.mem_core_of_fullBoundedValue_contDiffOn hδ.le hb hξ
  have hEq : ∀ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ, Point) I (stripMap (S.map b)) z (1, 0) +
        (family.data a).complexStructure.tangentEndomorphism (z, stripMap (S.map b) z)
          (continuationTimeDerivative (family.data a) (S.map b) z) = 0 :=
    (hCoreZero b hc a).mp hz
  have hCentre := continuation_centre_memLp_longitudinal_two u hδ.le hEnd i i.contMDiff hInput hOutput
  rw [← hMap] at hCentre
  have hds := S.continuation_memLp_physicalLongitudinal_anchored_two hδ b hb hξ feature hFeature
    readout hReadout i hPhysical B hB hBχ hCentre
  have hE := ConfinedContinuationEnergy.continuationFiniteEnergy_of_longitudinal_memLp
    (family.data a) i normalize hOa hNormalize hImage hLeft
    (family.exact_negative a) (family.exact_positive a) (S.map b) hSmooth hEq hds
  exact ⟨⟨S.map b, fun t ↦ (hEnds b t).1, fun t ↦ (hEnds b t).2,
    fun t ↦ (hSides b hb t).1, fun t ↦ (hSides b hb t).2, hSmooth, hEq, hE⟩, rfl⟩

end JainFirst.NativeInterface.V2.SpatialStripTube
