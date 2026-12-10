module

public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesBackground
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesProjection
public import JainFirst.Native.StripAnalysis.StripPlaneProjectionTails
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyContinuous

/-!
# Actual projector values and derivatives from the original feature jets

A single smooth projector readout, such as the one constructed on the actual
compact boundary carriers in `FramesProjection`, is applied to the original
closed-strip feature map. Its value and longitudinal derivative are bounded
profiles, and both vary in norm whenever the true full first feature jet
varies uniformly. The derivative formula is proved by the chain rule on the
physical boundary line. The final constructor preserves the supplied planes
and gives all six continuous coefficient fields of the existing source gauge.

The outstanding geometric hypothesis is stated explicitly as uniform
convergence of the actual first jets; no projector continuity is postulated.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Native.StripAnalysis (hasDerivAt_closedStrip_horizontal)
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

section BoundedReadout

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The literal edge jet lies in the same compact carrier for every neck. -/
theorem edgeFeatureJet_mem (f : C(Square, X)) {K : Set X}
    (hVal : ∀ q, f q ∈ K) {B : ℝ}
    (hB : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap f) Floer.closedStrip z‖ ≤ B)
    (t : ChordInterval) (s : ℝ) :
    featureJet f (s, (t : ℝ)) ∈ K ×ˢ closedBall (0 : Point →L[ℝ] X) B := by
  refine ⟨hVal (stripParameter s, chordParameter (t : ℝ)), ?_⟩
  simpa only [featureJet, mem_closedBall, dist_zero_right] using hB (s, (t : ℝ)) t.property

/-- Bounded readout of the actual first jet on an entire physical boundary line. -/
def boundedEdgeJetReadout (f : C(Square, X))
    (hf : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip)
    {K : Set X} (hK : IsCompact K) (hVal : ∀ q, f q ∈ K) {B : ℝ}
    (hB : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap f) Floer.closedStrip z‖ ≤ B)
    (t : ChordInterval) (H : X × (Point →L[ℝ] X) → Y) (hH : Continuous H) : ℝ →ᵇ Y := by
  let J (s : ℝ) := featureJet f (s, (t : ℝ))
  have hJ : Continuous J :=
    (hf.prodMk (hf.fderivWithin (m := ∞) uniqueDiffOn_closedStrip_sections (by simp))).continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ ↦ t.property)
  have hCompact : IsCompact (K ×ˢ closedBall (0 : Point →L[ℝ] X) B) :=
    hK.prod (isCompact_closedBall _ _)
  have hBound := hCompact.exists_bound_of_continuousOn (f := H) hH.continuousOn
  exact BoundedContinuousFunction.ofNormedAddCommGroup (H ∘ J) (hH.comp hJ) hBound.choose
    (fun s ↦ hBound.choose_spec (J s) (edgeFeatureJet_mem f hVal hB t s))

@[simp] theorem boundedEdgeJetReadout_apply (f : C(Square, X))
    (hf : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip)
    {K : Set X} (hK : IsCompact K) (hVal : ∀ q, f q ∈ K) {B : ℝ}
    (hB : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap f) Floer.closedStrip z‖ ≤ B)
    (t : ChordInterval) (H : X × (Point →L[ℝ] X) → Y) (hH : Continuous H) (s : ℝ) :
    boundedEdgeJetReadout f hf hK hVal hB t H hH s = H (featureJet f (s, (t : ℝ))) := rfl

/-- Heine--Cantor on the common compact actual jet carrier gives the full
bounded-function norm continuity of any continuous finite-jet readout. -/
theorem continuous_boundedEdgeJetReadout {A : Type} [TopologicalSpace A]
    (f : A → C(Square, X))
    (hf : ∀ a, ContDiffOn ℝ ∞ (stripMap (f a)) Floer.closedStrip)
    {K : Set X} (hK : IsCompact K) (hVal : ∀ a q, f a q ∈ K) {B : ℝ}
    (hB : ∀ a z, z ∈ Floer.closedStrip →
      ‖fderivWithin ℝ (stripMap (f a)) Floer.closedStrip z‖ ≤ B)
    (hj : ∀ a, TendstoUniformlyOn (fun a' ↦ featureJet (f a')) (featureJet (f a))
      (𝓝 a) Floer.closedStrip)
    (t : ChordInterval) (H : X × (Point →L[ℝ] X) → Y) (hH : Continuous H) :
    Continuous (fun a ↦ boundedEdgeJetReadout (f a) (hf a) hK (hVal a) (hB a) t H hH) := by
  rw [continuous_iff_continuousAt]
  intro a
  apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.2
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  have hCompact : IsCompact (K ×ˢ closedBall (0 : Point →L[ℝ] X) B) :=
    hK.prod (isCompact_closedBall _ _)
  obtain ⟨η, hη, hsmall⟩ := Metric.uniformContinuousOn_iff.1
    (hCompact.uniformContinuousOn_of_continuous hH.continuousOn) ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hj a) η hη] with a' ha' s
  simpa only [boundedEdgeJetReadout_apply] using hsmall
    _ (edgeFeatureJet_mem (f a) (hVal a) (hB a) t s)
    _ (edgeFeatureJet_mem (f a') (hVal a') (hB a') t s)
    (ha' (s, (t : ℝ)) t.property)

end BoundedReadout

section SmoothReadout

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The exact derivative of the finite-feature readout in the physical
longitudinal direction, using the original full first derivative slot. -/
def longitudinalJetReadout (projector : X → Y) (j : X × (Point →L[ℝ] X)) : Y :=
  fderiv ℝ projector j.1 (j.2 (1, 0))

theorem continuous_longitudinalJetReadout (projector : X → Y) (hProjector : ContDiff ℝ ∞ projector) :
    Continuous (longitudinalJetReadout projector) :=
  ((hProjector.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
    (continuous_snd.clm_apply continuous_const)

variable (f : C(Square, X)) (hf : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip)
  {K : Set X} (hK : IsCompact K) (hVal : ∀ q, f q ∈ K) {B : ℝ}
  (hB : ∀ z ∈ Floer.closedStrip,
    ‖fderivWithin ℝ (stripMap f) Floer.closedStrip z‖ ≤ B)
  (t : ChordInterval) (projector : X → Y) (hProjector : ContDiff ℝ ∞ projector)

/-- Value profile of the same single smooth projector readout. -/
def edgeReadoutProfile : ℝ →ᵇ Y :=
  boundedEdgeJetReadout f hf hK hVal hB t (fun j ↦ projector j.1) (hProjector.continuous.comp continuous_fst)

/-- Actual longitudinal derivative profile of that readout. -/
def edgeReadoutDerivativeProfile : ℝ →ᵇ Y :=
  boundedEdgeJetReadout f hf hK hVal hB t (longitudinalJetReadout projector)
    (continuous_longitudinalJetReadout projector hProjector)

@[simp] theorem edgeReadoutProfile_apply (s : ℝ) :
    edgeReadoutProfile f hf hK hVal hB t projector hProjector s = projector (stripMap f (s, (t : ℝ))) := rfl

theorem edgeReadoutProfile_eq_function :
    ⇑(edgeReadoutProfile f hf hK hVal hB t projector hProjector) =
      fun s : ℝ ↦ projector (stripMap f (s, (t : ℝ))) := rfl

theorem contDiff_edgeReadoutProfile :
    ContDiff ℝ ∞ (edgeReadoutProfile f hf hK hVal hB t projector hProjector) := by
  rw [edgeReadoutProfile_eq_function]
  have hLine : ContDiff ℝ ∞ (fun s : ℝ ↦ (s, (t : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  have hEdge : ContDiff ℝ ∞ (fun s : ℝ ↦ stripMap f (s, (t : ℝ))) :=
    contDiffOn_univ.mp (hf.comp hLine.contDiffOn (fun _ _ ↦ t.property))
  exact hProjector.comp hEdge

/-- The bounded derivative profile is the derivative of the actual value
profile, including at the physical boundary of the closed strip. -/
theorem edgeReadoutDerivativeProfile_apply (s : ℝ) :
    edgeReadoutDerivativeProfile f hf hK hVal hB t projector hProjector s =
      deriv (edgeReadoutProfile f hf hK hVal hB t projector hProjector) s := by
  rw [edgeReadoutDerivativeProfile, boundedEdgeJetReadout_apply,
    edgeReadoutProfile_eq_function]
  have hd := hasDerivAt_closedStrip_horizontal (s := s) t.property
    ((hf (s, (t : ℝ)) t.property).differentiableWithinAt (by simp))
  have hD := ((hProjector.differentiable (by simp)) (stripMap f (s, (t : ℝ)))).hasFDerivAt.comp_hasDerivAt s hd
  exact hD.deriv.symm

end SmoothReadout

section SourceGauge

variable {A X E : Type} [TopologicalSpace A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The literal two transverse boundary values. -/
def projectorWidth (b : Bool) : ChordInterval := if b then chordFinish else chordStart

/-- Construction of the local source gauge from the actual feature jets and
the exact smooth side projector. The supplied original planes and original
parameter type are retained by the existing weighted gauge certificate. -/
def sourceGaugeFromFeatureJets
    (f : A → C(Square, X))
    (hf : ∀ a, ContDiffOn ℝ ∞ (stripMap (f a)) Floer.closedStrip)
    {K : Set X} (hK : IsCompact K) (hVal : ∀ a q, f a q ∈ K) {B : ℝ}
    (hB : ∀ a z, z ∈ Floer.closedStrip →
      ‖fderivWithin ℝ (stripMap (f a)) Floer.closedStrip z‖ ≤ B)
    (hj : ∀ a, TendstoUniformlyOn (fun a' ↦ featureJet (f a')) (featureJet (f a))
      (𝓝 a) Floer.closedStrip)
    (P : A → Bool → ℝ → Submodule ℝ E)
    (projector : Bool → X → (E →L[ℝ] E)) (hProjector : ∀ b, ContDiff ℝ ∞ (projector b))
    (hIdem : ∀ a b s,
      let p := projector b (stripMap (f a) (s, (projectorWidth b : ℝ)))
      p * p = p)
    (hPlane : ∀ a b s v,
      projector b (stripMap (f a) (s, (projectorWidth b : ℝ))) v = v ↔ v ∈ P a b s)
    (a₀ : A) : ContinuousWeightedSourceGaugeFamily P a₀ :=
  projectionContinuousWeightedSourceGaugeFamily P
    (fun a b ↦ edgeReadoutProfile (f a) (hf a) hK (hVal a) (hB a)
      (projectorWidth b) (projector b) (hProjector b))
    (fun a b ↦ edgeReadoutDerivativeProfile (f a) (hf a) hK (hVal a) (hB a)
      (projectorWidth b) (projector b) (hProjector b))
    (fun b ↦ continuous_boundedEdgeJetReadout f hf hK hVal hB hj
      (projectorWidth b) _ ((hProjector b).continuous.comp continuous_fst))
    (fun b ↦ continuous_boundedEdgeJetReadout f hf hK hVal hB hj
      (projectorWidth b) _ (continuous_longitudinalJetReadout (projector b) (hProjector b)))
    (fun a b ↦ contDiff_edgeReadoutProfile (f a) (hf a) hK (hVal a) (hB a)
      (projectorWidth b) (projector b) (hProjector b))
    (fun a b s ↦ edgeReadoutDerivativeProfile_apply (f a) (hf a) hK (hVal a) (hB a)
      (projectorWidth b) (projector b) (hProjector b) s)
    (fun a b s ↦ hIdem a b s)
    (fun a b s v ↦ hPlane a b s v) a₀

end SourceGauge

end JainFirst.Unconditional.ContinuationEquationContinuity
