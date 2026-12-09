module
public import JainFirst.Unconditional.ContinuationActualIndex.StateExactFrameClock
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients

/-! The zeroth coefficient belongs to the same original completed state.
The native readout has injective vertical derivative on the whole
original displacement ball, not only at its centre. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {E A X Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

local notation "Point" => ℝ × ℝ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [IsManifold I ∞ M] in
/-- Injectivity follows on the original tube radius: the physical
embedding's derivative is injective and the actual completed tube
frame is a linear equivalence at that very displaced point. -/
theorem originalTube_verticalReadout_injective
    (S : SpatialStripTube I (M := M) δ planes)
    (i : SmoothEmbedding I 𝓘(ℝ,A) ∞ M A)
    (q : X × E → A) (hq : ContDiff ℝ ∞ q)
    (χ : Point → X)
    (hRead : ∀ z ∈ closedStrip, ∀ x ∈ ball (0 : E) S.radius,
      q (χ z, x) = i (S.tube (z,x)))
    {z : Point} (hz : z ∈ closedStrip) {x : E} (hx : x ∈ ball (0 : E) S.radius) :
    Injective (vertical q (χ z,x)) := by
  intro v w h
  have hV (u : E) : vertical q (χ z,x) u =
      mfderiv I 𝓘(ℝ,A) i (S.tube (z,x)) ((S.tube_frame z x hx).symm u) :=
    vertical_matches_frame q S i i.contMDiff χ hq hRead hz hx u
  apply (S.tube_frame z x hx).symm.injective
  apply i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (S.tube (z,x))
  exact (hV v).symm.trans (h.trans (hV w))

/-- On the same actual chart, the potential is the derivative of the
physical readout of the held Hamiltonian and ACS. No field is replaced
by a constant and no new chart background is chosen. -/
theorem ContinuationSectionCoefficients.statePotential_eq_selectedHeldNativeReadout
    {S : SpatialStripTube I (M := M) δ planes}
    {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {a₀ : HilbertParameters}
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)
    (i : SmoothEmbedding I 𝓘(ℝ,A) ∞ M A)
    (normalize : A → M) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ,A) I ∞ normalize U) (hiU : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (q : X × E → A) (hq : ContDiff ℝ ∞ q) (clock : X → Point)
    (χ : Point → X) (hχ : ContDiffOn ℝ ∞ χ closedStrip)
    (hClock : ∀ z ∈ closedStrip, clock (χ z) = (continuationBoundedLength 1 z.1,z.2))
    (hRead : ∀ z ∈ closedStrip, ∀ x ∈ ball (0 : E) S.radius,
      q (χ z, x) = i (S.tube (z,x))) :
    let F (z : Point) (x : E) :=
      NativeSelectedContinuationSection.zeroth q clock (continuationSpatialAmbientStructure i normalize D₀.complexStructure)
        (selectedContinuationAmbientHamiltonian i normalize family)
        (a₀,(χ z, fderivWithin ℝ χ closedStrip z),x)
    EqOn C.statePotential (fun z ↦ fderiv ℝ (F z) 0) openStrip := by
  dsimp only
  intro z hz
  change fderiv ℝ (fun x ↦ C.zeroth (a₀,C.background z,x)) 0 = _
  apply Filter.EventuallyEq.fderiv_eq
  have h₀ : (0 : E) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
  filter_upwards [isOpen_ball.mem_nhds h₀] with x hx
  have hI := originalTube_verticalReadout_injective S i q hq χ hRead (Ioo_subset_Icc_self hz) hx
  have hZ := (coefficients_match_native q clock S i normalize hU i.contMDiff hN hiU hleft
    family χ hχ hq hClock hRead a₀ hz hx hI).2
  exact (C.zeroth_native a₀ z hz x hx).trans hZ.symm

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.originalTube_verticalReadout_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms originalTube_verticalReadout_injective

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.ContinuationSectionCoefficients.statePotential_eq_selectedHeldNativeReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuationSectionCoefficients.statePotential_eq_selectedHeldNativeReadout

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
