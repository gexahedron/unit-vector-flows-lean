module
public import JainFirst.Unconditional.ContinuationActualIndex.ActualHeldNativePairClosed
public import JainFirst.Unconditional.ContinuationActualIndex.ActualTransverseFeatureJet

/-! Closed-width original held coefficient rates from the actual full compact
feature and its literal transverse frozen derivative. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationActualIndex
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

/-- Actual original held coefficients approach the same frozen native
coefficient pair on the whole width at precisely the feature rate. -/
theorem ContinuationSectionCoefficients.statePair_actualHeldFullWidthTail
    {S : SpatialStripTube I (M := M) δ planes}
    {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {a₀ : HilbertParameters}
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)
    (hω : form.IsNondegenerate)
    (i : SmoothEmbedding I 𝓘(ℝ,A) ∞ M A)
    (normalize : A → M) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ,A) I ∞ normalize U) (hiU : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (q : X × E → A) (hq : ContDiff ℝ ∞ q) (clock : X → Point) (hCl : ContDiff ℝ ∞ clock)
    (χ : Point → X) (hχ : ContDiffOn ℝ ∞ χ closedStrip)
    (hClock : ∀ z ∈ closedStrip, clock (χ z) = (continuationBoundedLength 1 z.1,z.2))
    (hRead : ∀ z ∈ closedStrip, ∀ x ∈ ball (0 : E) S.radius,
      q (χ z, x) = i (S.tube (z,x)))
    (b : ℝ → X) (hb : ContDiffOn ℝ ∞ (b ∘ Prod.snd) closedStrip)
    (hbDomain : ∀ t ∈ Icc (0 : ℝ) 1,
      Injective (NativeSelectedContinuationSection.vertical q (b t,0)) ∧ q (b t,(0 : E)) ∈ U)
    {l : Filter ℝ} {ρ : ℝ → ℝ} (hρ : Tendsto ρ l (𝓝 0))
    (hTail : RelativeWidthJetBound l ρ χ (b ∘ Prod.snd)) :
    let β (t : ℝ) := (b t, fderivWithin ℝ (b ∘ Prod.snd) closedStrip (0,t))
    let P (t : ℝ) := nativeContinuationJetCoefficientPair q clock
      (continuationSpatialAmbientStructure i normalize D₀.complexStructure)
      (selectedContinuationAmbientHamiltonian i normalize family) (a₀,β t,(0 : E))
    ∃ B ≥ (0 : ℝ), ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖C.statePrincipal (s,t)-(P t).1‖ + ‖C.statePotential (s,t)-(P t).2‖ ≤ B*ρ s := by
  let β (t : ℝ) := (b t,fderivWithin ℝ (b ∘ Prod.snd) closedStrip (0,t))
  let J := continuationSpatialAmbientStructure i normalize D₀.complexStructure
  let V := selectedContinuationAmbientHamiltonian i normalize family
  have hJ := contDiffOn_continuationSpatialAmbientStructure i normalize D₀.complexStructure hU i.contMDiff hN
  have hV := contDiffOn_selectedContinuationAmbientHamiltonian i normalize family hω i.contMDiff hN
  obtain ⟨hβ,C₀,hC₀,hCtail⟩ := relativeWidthJetBound_to_transverseFeatureJet χ b hb hTail
  have hβD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (β t,(0 : E)) ∈ NativeSelectedContinuationSection.domain q U := hbDomain t ht
  obtain ⟨B,hB,hBound⟩ := nativeContinuationJetCoefficientPair_actualTailRate q clock hq hCl
    hU J V hJ hV a₀ χ β hβ hβD hρ hC₀ hCtail
  have hReadPair := C.statePair_eq_selectedHeldNativeReadout_closed
    hω i normalize hU hN hiU hleft q hq clock hCl χ hχ hClock hRead
  refine ⟨B,hB,hBound.mono ?_⟩
  intro s hs t ht
  have he := hReadPair (show (s,t) ∈ closedStrip from ht)
  have hP := congrArg Prod.fst he
  have hZ := congrArg Prod.snd he
  dsimp only at hP hZ
  rw [hP,hZ]
  exact hs t ht

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.ContinuationSectionCoefficients.statePair_actualHeldFullWidthTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuationSectionCoefficients.statePair_actualHeldFullWidthTail

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
